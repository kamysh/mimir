#!/usr/bin/env bash
# Build static binaries; optionally register the selected agent client.
set -euo pipefail
CLIENT=none
while (($#)); do
  case "$1" in
    --client) [[ $# -ge 2 ]] || { echo "--client needs codex, claude, or none" >&2; exit 2; }; CLIENT=$2; shift 2 ;;
    -h|--help) echo "Usage: ./install.sh [--client codex|claude|none] (default: none)"; exit 0 ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done
case "$CLIENT" in codex|claude|none) ;; *) echo "Unknown client: $CLIENT" >&2; exit 2 ;; esac
command -v nix >/dev/null || { echo "Nix is required for this source-build helper; use release downloads otherwise." >&2; exit 1; }
if [[ "$CLIENT" != none ]]; then
  command -v "$CLIENT" >/dev/null || { echo "Install $CLIENT before running --client $CLIENT." >&2; exit 1; }
fi
PROJECT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BIN_DIR="$HOME/.local/bin"
echo "Building static mimir binaries..."
OUT="$(nix build "${PROJECT_DIR}#mimir-static" --no-link --print-out-paths)"
mkdir -p "$BIN_DIR"
stage="$BIN_DIR/.mimir-install"
if ! mkdir -m 700 "$stage"; then
  echo "Check for a running installer or interrupted replacement at $stage." >&2
  exit 1
fi
publishing=false
cleanup() {
  local status=$? name failed=false
  trap - EXIT
  trap '' HUP INT TERM
  if [[ "$publishing" == true ]]; then
    for name in mimir-mcp mimir; do
      # The staged file disappears on rename, even if a signal arrives
      # before the next shell instruction.
      [[ -e "$stage/$name" ]] && continue
      if [[ -L "$stage/old-$name" || -f "$stage/old-$name" ]]; then
        mv -f "$stage/old-$name" "$BIN_DIR/$name" || failed=true
      else
        rm -f "$BIN_DIR/$name" || failed=true
      fi
    done
  fi
  if [[ "$failed" == true ]]; then
    echo "Rollback failed. Inspect the saved binaries in $stage before retrying." >&2
    exit 1
  fi
  rm -f "$stage"/{mimir,mimir-mcp,old-mimir,old-mimir-mcp}
  rmdir "$stage"
  exit "$status"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
for name in mimir mimir-mcp; do
  install -m 755 "$OUT/bin/$name" "$stage/$name"
  target="$BIN_DIR/$name"
  if [[ -d "$target" || ( -e "$target" && ! -f "$target" && ! -L "$target" ) ]]; then
    echo "Cannot replace $target safely." >&2
    exit 1
  fi
  if [[ -L "$target" || -f "$target" ]]; then
    cp -pP "$target" "$stage/old-$name"
  fi
done

CONFIG_PATH="${MIMIR_CONFIG:-${XDG_CONFIG_HOME:-$HOME/.config}/mimir/config.toml}"
if [[ -f "$CONFIG_PATH" ]]; then
  if ! "$stage/mimir" config check --config "$CONFIG_PATH"; then
    echo "Installation stopped. Configuration needs attention before use." >&2
    echo "For missing operational settings: mimir config upgrade --config \"$CONFIG_PATH\" --log-directory /absolute/path/to/logs" >&2
    echo "Then run mimir config check. Existing settings have not been changed." >&2
    exit 2
  fi
else
  echo "No existing configuration: run mimir init, then mimir config check."
fi

publishing=true
mv -f "$stage/mimir" "$BIN_DIR/mimir"
mv -f "$stage/mimir-mcp" "$BIN_DIR/mimir-mcp"
publishing=false

if [[ "$CLIENT" != none ]]; then
  if lookup=$("$CLIENT" mcp get mimir 2>&1); then
    echo "Existing mimir registration preserved. Check its executable path with: $CLIENT mcp get mimir"
  else
    case "$?:$CLIENT:$lookup" in
      "1:codex:Error: No MCP server named 'mimir' found."|"1:codex:No MCP server named 'mimir' found.")
        codex mcp add mimir -- "$BIN_DIR/mimir-mcp" ;;
      '1:claude:No MCP server named "mimir". Run `claude mcp add` to add one.'|"1:claude:No MCP server found with name: mimir")
        claude mcp add --transport stdio --scope user mimir -- "$BIN_DIR/mimir-mcp" ;;
      *)
        echo "Binaries installed. Cannot confirm registration status. Check $CLIENT mcp get mimir." >&2
        exit 1 ;;
    esac
  fi
fi

echo "Binaries installed in $BIN_DIR."
echo "Complete database setup and client guidance using: $PROJECT_DIR/README.md"
echo "Install the skill and reminder using docs/claude-code-setup/INSTALL.md."
