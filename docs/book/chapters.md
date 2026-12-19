# What counts as learning? | A 2 4 purpose writes
On Monday morning, two tests fail when they run together. Ada gives each test a private directory and runs the pair again. Both pass. By lunchtime a colleague wants to add a rule to the team handbook. “Always give tests private directories.”

How far does Monday’s result get them? They know what Ada changed and what happened next. They have a procedure worth trying. They still have an open question about the cause. A slower run, a different order, or a change in the files might explain the difference. Turning the observation straight into a rule would hide all three possibilities.

Mimir gives these ideas different lives. An **experience** records an action and its outcome. A **procedure** tells someone what to try. A **belief** makes a claim about the world. A review connects them and can leave any unsupported proposal out. The distinction matters the next time someone asks for advice.

> Follow the authority. Who saw the run? Who can interpret it? Who can make the interpretation visible to the next reader?

The [application contract](#ApplicationBehavior) answers these questions before any interface enters the story. To read a formal rule, first find the subject of the action, then the conditions for taking it, then the effects it permits. Try this on a draft review. Showing it to Ada permits inspection. Saving it takes a further decision. That difference holds even if the screen puts both actions a keystroke apart.

# Before the next run | 13 33 12
Start a little earlier. Ada has a failing pair and ten minutes before the next build. She searches for “parallel tests overwrite a fixture” in her project. Another project has a near-perfect match about a different runner. If the search takes one result and only then checks the project, Ada may see an empty page. The [ranking rules](#RetrievalRanking) put eligibility first.

Even a list of good matches leaves a question. Which searches actually ran? Suppose a provider returns a vector of zeros. Matching words and following links can still turn up the right note. The [search report](#RetrievalProtocol) must tell Ada that semantic matching was unavailable. If there were no eligible beliefs, semantic work could instead be unnecessary. If the database read failed, she has no reliable list at all.

A search vector represents particular text. Imagine sending two passages out for vectors and getting just one back without enough information to identify it. Assigning that answer to the first passage could make a perfectly good note appear in unrelated searches. [Restoring missing vectors](#Reembedding) requires the association to survive the round trip.

> Ada reads two suggestions and tries only one. At this point neither has earned a success. Later, only the one she tried belongs in her account of what helped.

# A source and a reason | 11 9 10 8 recovery search
The team handbook says that the runner uses a common working directory. Ada finds the passage and links it to a claim about the runner. This makes the claim easier to check. Should the link also make the claim more credible?

A citation can serve either purpose. The [evidence rules](#GroundingPublication) give a precise way to record provenance alone. A weight of zero keeps the passage attached and leaves the belief values unchanged. A positive weight contributes evidence. When adding evidence through the command line or a tool, omitting the weight selects one. A caller who only wants a citation must make that choice explicit.

Now a teammate replaces the handbook. A reader should be able to tell which material a search covered. The [document publisher](#DocumentPublication) treats the replacement as a unit. The [graph rules](#Graph) explain how to follow relationships among stored items. Following a path can explain why two notes came up together. The reader still needs to examine what each source actually says.

> The handbook describes a shared directory. It says nothing about which file either test wrote on Monday. That fact has to come from the run.

# One incident, two accounts | 16 17 22
Ada records the failure, the directory change, and the passing run. She includes the suggestion she used and the log that shows the result. Mimir gives the observation an identity and a source revision. Keep both. The identity answers “which incident?” and the revision answers “which account of it?”

Consider three messages that arrive on Tuesday.

1. Ada’s client resends Monday’s request after losing the reply. Compare the [meaning of the request](#LearningKeys) before treating it as fresh work.
2. Ada discovers that she also changed the order of the tests. She corrects Monday’s experience under its existing identity. A reviewer holding the earlier revision has yet to see this fact.
3. A colleague repeats the experiment with the order fixed. This is a new run. Give it a separate observation so the two outcomes can be weighed independently.

A history made entirely of new entries would make a correction look like corroboration. Editing the first entry in place would erase what the reviewer originally saw. [Versioned observations](#ExperienceRecord) let a later reader reconstruct both the old decision and the reason to reconsider it.

> For the next few chapters, follow the first account through review. We will return to Ada’s correction once the first judgment has been saved.

# The evaluator’s job | 27 0 28 H
Mimir selects Monday’s account and fixes the project, experience, source revision and prior review revision for this attempt. The evaluator can inspect permitted evidence. It can explain what the evidence supports. If a specific missing fact blocks a decision, it can say what is missing and why that matters.

Compare two replies. “Please submit the review for me” supplies no finding. Mimir already owns the save. “Did the two tests write to the same file? I need that fact to distinguish a collision from a timing problem” identifies something a person might know. Even then, if only an optional claim depends on the answer, the evaluator can drop that claim and finish.

The [turn rules](#ReviewDecision) apply to the whole reply. Suppose it contains a valid request to read a log followed by an operation outside the permitted set. Dispatching the read first would let half a rejected turn run. Mimir checks both before doing either. It gives the evaluator the precise problem and one chance to correct it. A different mistake on the correction uses up that chance too.

> After two invalid replies the attempt ends locally. The observation remains pending. The malformed replies earn no database entry, repair question or notification.

For Monday, a narrow finding is defensible. The isolated run passed. Keep isolation as a procedure to try under these conditions and leave the cause open. A reasoned conclusion that nothing should change would also complete the evaluator’s task.

# When a finding becomes shared | 18 19 3
Suppose the review proposes a procedure and refers to it from another part of the same finding. There is no permanent identifier for the new procedure yet. A local key lets the proposal refer to it while Mimir checks the whole change. A [replay](#CandidateReplay) of an accepted proposal must recover the same identities. Reusing a key for a different declaration would make those references ambiguous.

There are two clocks to check before saving. Monday’s source is at revision 1. With no previous review, the expected review revision is 0. If another reviewer saves first, the source may still be 1, but the expectation of 0 is stale. If Ada corrects the source first, the original reviewer has a different problem. Their reasoning concerns an older account.

The [review record](#ReviewRecord) keeps these conflicts distinct. The [commit protocol](#CommitProtocol) brings the prepared changes into view together. Otherwise a search might recommend a procedure while its evidence was still missing.

> The database commits. The connection drops before the reply arrives. From the client’s chair, this looks exactly like a failed save.

At that point, read the authoritative state. A second write based solely on silence could duplicate the very work the client is trying to recover. The next chapter follows the worker that has to make this distinction.

# After an interrupted review | 24 25 23 26 O 29
A worker starts again. The old conversation may be gone. It still has a question it can answer from durable state. Did the intended review take effect?

[Confirmation](#JudgeConfirmationLedger) checks the subject, project and source revision, the reviewed state and whether the review revision advanced. Seeing the same confirmation twice earns one completion. A changed source belongs in a different category. If the read fails, restore the ability to read before deciding to write again.

Suppose instead that the worker finds a genuine question. Ada can inspect it, supply the missing fact, and request a draft. In the operator workflow the [displayed draft](#JudgeStatusProtocol) is the object of approval. Answering a question supplies evidence. Requesting another draft asks for more work. Closing the screen leaves the draft unsaved. Only deliberate approval of the displayed draft authorizes a save, and the subject must still be current.

> If Ada corrects the account while the draft is open, an approval for the old account cannot travel to the new one.

The [recovery rules](#OperatorRecovery) put each problem in the hands of someone who can act. A provider refusal, an inaccessible database and a missing fact demand different next steps. Putting all three into a queue of questions for Ada would make her responsible for guessing which component failed.

# Who needs to know? | 1 30 31 32
Imagine a morning with three pending observations. One needs a fact only Ada can supply. Another has a complete review waiting for confirmation. The third is ready for its first turn. Waiting for Ada before even looking at the other two would make unrelated work depend on her calendar.

The [watcher](#WatchDecisions) separates those obligations. A real question belongs to the affected revision. A failed read calls for another read. An invalid evaluator reply follows the local correction rule from chapter five. Counting each failed attempt as a new human problem would turn the queue into an inbox full of work no person could finish.

Even when a notice is warranted, sending it is another operation with its own failure modes. The mail server may time out. [Delivery](#NotificationDelivery) has a retry allowance and cleanup of its own. Starting the send proves only that someone tried. A record of progress through a report cannot guarantee that a message arrived exactly once.

> Ask two separate questions when investigating a reminder. Is the underlying obligation still open? What evidence is there that the notice reached its destination?

# Changing a conclusion | 20 14 21 15
On Tuesday Ada adds the detail about test order. Yesterday’s review now has a perfectly good historical explanation and a poor claim to represent everything the team knows today. The corrected source needs a fresh judgment.

The team repeats the test with the order held fixed. Isolation works again, but creating a directory for each test makes the suite much slower. Would you call that a success? An [assessment](#Assessment) can distinguish agreement with the claim from practical benefit. The next team may care deeply about both.

When an active contribution changes, related conclusions may need [recomputation](#LearningRecompute). A reader consulting [history](#LearningHistory) should be able to see why a recommendation changed. A past judgment can explain Monday’s advice without casting a second vote today.

Years later the team deletes the project. [Project deletion](#ProjectDeletion) removes its history along with owned knowledge and dependent links. A neighboring project keeps its records, though a link to a deleted endpoint disappears. The reported count includes beliefs and document passages. A project containing only learning records can therefore disappear with a reported count of zero.

> Read a count by naming its unit. Three runs, two confirmations of the same save and one helpful suggestion are three different ways of counting work.

# Across the tool boundary | 34 35 36 effects
Return to Monday’s lost reply. A client may have several requests in flight. The Model Context Protocol (MCP) uses a request identifier so the client can associate a response with the right request. The integer `7` and the string `"7"` are distinct. A tool call needs an identifier. A notification has no reply to match.

Suppose Ada’s client sends the same operation again under a new request identifier. That identifier tells the client which exchange finished. The incident identity and revision still tell Mimir which observation the operation concerns. Confusing them would let a reconnect manufacture a second incident.

The [envelope](#McpEnvelope) is only the beginning. A message has to reach the reader, decode into the intended fields, describe an allowed operation and yield a reply the caller can interpret. An error that identifies the offending field lets a caller repair a request. An error after a possible write sends the caller back to confirmation.

> Trace one failure backwards. Did the caller receive a complete reply? Could the operation have committed? Was the request admitted at all? Each answer changes what is safe to do next.

# Starting with yesterday’s data | 5 6 7
On Wednesday the team starts a new version of Mimir. The first question comes before any review. Which configuration did the process read, and which database did it reach? An empty search in the wrong database could look just like a new project.

Follow [configuration](#ConfigurationProtocol) from the chosen path to the effective values. Then follow the [connection](#ConnectionProtocol) to the point where the service can use it. Keeping those questions separate helps explain why a valid configuration file by itself says little about a running session.

An existing database has its own history. The [migration ledger](#MigrationLedger) lets startup compare recorded progress with the changes the program expects. If startup stops halfway through, the next process needs durable evidence of which work completed. This is the same question the reviewer faced after the connection dropped.

> Before trusting Wednesday’s results, establish continuity of the database, the stored history and the text behind each search vector. A successful process launch settles only one part of that inquiry.

# Reading the guarantees | 37 38 39 40 41 C evaluation
The smallest distinctions in this book often decide the outcome. Is the answer blank? Can the next revision be represented? Does this path select the intended file? What happens to a confidence value at the boundary of the accepted range? The final modules give these questions precise meanings.

Try reading a proof from the outside in. Start with the claim above the code. Open the Agda block and find a declaration with a colon. Read the type to its right as a statement of the inputs and the promised result. An arrow carries assumptions to a conclusion. A universal quantifier, `∀`, ranges over the values admitted by that type. Look for the cases beneath the declaration to see how the result is constructed.

Then ask where the inputs came from. A rule about a decoded integer assumes the decoder supplied that integer. A transition about a successful commit assumes the database behaved as modeled. The [coverage inventory](#Coverage) helps locate the obligations. Demonstrating that a running program fulfills them takes separate evidence.

> Return to Monday’s proposed handbook rule. The team can now say what it tried, which run supported the advice, what changed on Tuesday and which uncertainty remains.

That is the useful end of a review. The next person can make a better decision and, when the evidence changes again, explain why.
