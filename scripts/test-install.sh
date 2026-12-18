#!/usr/bin/env bash
# Exercise install.sh without a build, a real client, or a user configuration.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(mktemp -d)
trap 'rm -rf -- "$root"' EXIT
export REAL_MV
REAL_MV=$(command -v mv)
mkdir "$root/bin"
export PATH="$root/bin:$PATH"
cat >"$root/bin/nix" <<'EOF'
#!/usr/bin/env bash
echo "$HOME/out"
EOF
cat >"$root/bin/mv" <<'EOF'
#!/usr/bin/env bash
case "$CASE:$2" in
  rollback:*/old-mimir|rollback:*/mimir-mcp|second:*/mimir-mcp|fresh:*/mimir-mcp) exit 3 ;;
esac
exec "$REAL_MV" "$@"
EOF
cat >"$root/bin/codex" <<'EOF'
#!/usr/bin/env bash
if [[ "$2" == add ]]; then
  touch "$HOME/added"
  [[ "$CASE" != add-error ]]
  exit
fi
case "$CASE" in
  present) exit 0 ;;
  uncertain) echo "Cannot read config" ;;
  claude) echo 'No MCP server named "mimir". Run `claude mcp add` to add one.' ;;
  *) echo "Error: No MCP server named 'mimir' found." ;;
esac
exit 1
EOF
cp "$root/bin/codex" "$root/bin/claude"
chmod +x "$root"/bin/*
for CASE in missing config second fresh rollback busy present absent uncertain add-error claude; do
  export CASE HOME="$root/$CASE"
  export MIMIR_CONFIG="$HOME/config.toml"
  dest="$HOME/.local/bin"
  stage="$dest/.mimir-install"
  mkdir -p "$dest" "$HOME/out/bin"
  touch "$MIMIR_CONFIG"
  printf '%s\n' '#!/usr/bin/env bash' '[[ "$CASE" != config ]]' >"$HOME/out/bin/mimir"
  if [[ "$CASE" != missing ]]; then echo new >"$HOME/out/bin/mimir-mcp"; fi
  if [[ "$CASE" != fresh ]]; then
    ln -s old "$dest/mimir"
    echo old >"$dest/mimir-mcp"
  fi
  if [[ "$CASE" == busy ]]; then mkdir "$stage"; fi
  client=codex
  if [[ "$CASE" == claude ]]; then client=claude; fi
  status=0
  bash install.sh --client "$client" || status=$?
  case "$CASE" in
    present|absent|claude) [[ $status == 0 ]] ;;
    config) [[ $status == 2 ]] ;;
    *) [[ $status != 0 ]] ;;
  esac
  case "$CASE" in
    fresh) [[ ! -e "$dest/mimir" && ! -L "$dest/mimir" && ! -e "$dest/mimir-mcp" ]] ;;
    rollback) [[ -L "$stage/old-mimir" && $(cat "$dest/mimir-mcp") == old ]] ;;
    missing|config|second|busy) [[ $(readlink "$dest/mimir") == old && $(cat "$dest/mimir-mcp") == old ]] ;;
    *) cmp "$dest/mimir" "$HOME/out/bin/mimir"; cmp "$dest/mimir-mcp" "$HOME/out/bin/mimir-mcp" ;;
  esac
  case "$CASE" in
    absent|claude|add-error) [[ -f "$HOME/added" ]] ;;
    *) [[ ! -e "$HOME/added" ]] ;;
  esac
  case "$CASE" in
    rollback|busy) [[ -d "$stage" ]] ;;
    *) [[ ! -e "$stage" ]] ;;
  esac
  echo "PASS $CASE"
done
