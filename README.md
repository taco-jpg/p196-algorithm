# One-shot retirement of the superseded native run

This control is bound to replacement native run 51874664191, attempt 1, at
33144a968913f7000505cae5d498e979ebd9acea, for candidate
0103aef8bfa7f5d153a4650076caad8e4dd0421c. It uses the genuine original source seal
7492bb626ddc490f448af9d70c56d85767bc9108 and independent source-custody and
native-controller review 20b1512f7ba4937c7d045e49deb0f7cfa4cc5fef.
The complete bound control must receive its own independent review before branch
activation. These bindings do not establish cancellation or native success.
P196 remains unresolved.

## Required preparation

Root first creates the concrete integrated candidate, obtains its genuine source
seal, reviews the exact new native controller and observes its actual first-attempt
replacement run. Both native workflows retain the existing
p196-physical-subject-migration group with cancel-in-progress: false.

Root then fills the exact binding and independently reviews this complete control
source and actual sparse controller tree. That final control review remains
external to its own binding, avoiding a circular identity. The two pinned
source-seal/native-controller review bodies must already establish the substantive
candidate/source relationships. This control verifies their complete identities;
it does not replace that review or trust a review-shaped JSON object as proof.

The sole proposed retirement branch is
maintenance/subject-migration-native-retirement-20261225.
The intended controller tree has exactly four ordinary 100644 files:

- .github/workflows/retire-native-run.yml
- scripts/retire_native_run.py
- retirement-binding.json
- README.md

Installation and branch activation are separate Root-owned actions. No native
workflow, original transport producer or native execution belongs in this tree.

## Exact cancellation boundary

The immutable old tuple is run 51860044015, attempt 1, job 160332652114,
head f4bbf419965e21a99824e560a666ff0ad15d328e,
branch maintenance/subject-migration-final-continuation-20261225.

The job uses only its own GITHUB_TOKEN, with contents: read and actions: write.
Checkout credentials are not persisted. No personal token, additional secret or
broader credential is requested.

The script validates the authenticated repository, exact control branch/workflow,
first attempt and checkout head. The designated branch must have exactly one push
run for this retirement workflow across all heads. A second push or rerun is
rejected. An exclusive fsynced intent file also guards the sole POST.

Attempt-specific job metadata binds the old job to attempt 1. The replacement is
bound by exact run/head/branch/attempt, candidate commit/tree, controller tree,
ordinary workflow/seal Git objects, complete workflow bytes, candidate/seal
environment literals, the unchanged native concurrency block, and two exact
review bodies. The large source-seal body is not downloaded.

Immediately before action, both run identities are refreshed. The replacement
must be queued or pending with a null conclusion; the old run must remain
in_progress. A completed old run records a no-op. Only this URL can receive a POST:

https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51860044015/cancel

There is one POST call site, with no retry. HTTP 202 means only that the normal
cancellation request was accepted. It does not establish termination, cleanup,
saved cache, a complete artifact or native acceptance. Denial, conflict, redirect,
timeout, identity drift or failed source guards retain failure. Ambiguous delivery
after an attempt remains unknown; there is no forced-cancellation fallback.

The cancellation-only control serializes through
p196-native-retirement-51860044015. This lets it run while the old native job holds
the unchanged native group; it runs no proof work and does not bypass the
replacement's native concurrency gate.

## Evidence and limits

The evidence directory retains exact request routes, bounded response bytes,
response metadata/hashes, binding/script identities, review copies, stdout,
stderr, result and command exit. The POST intent is fsynced before sending.
Authorization headers and the token are excluded. The always-run uploader saves
this control's ordinary evidence artifact.

Configured limits are twenty API requests, ten seconds per request, a four-MiB
response cap plus one detection byte, a 150-second script wall deadline,
170 seconds before outer TERM plus five seconds before KILL, three minutes for
the control step and seven minutes for the job. Upload has a one-minute limit.
These are source-configured bounds, not observed runtime measurements.

GitHub's cancellation request is not atomically conditional on the preceding GET.
A terminal transition can race the POST; a conflict is retained without retry.
Root244/physical234 retain sole responsibility for the designated original
terminal evidence acquisition. This control never calls original log, artifact,
ZIP or cache endpoints, deletes records, changes refs or claims an evidence outcome.

## Primary documentation

- https://docs.github.com/en/rest/actions/workflow-runs#cancel-a-workflow-run
- https://docs.github.com/en/rest/actions/workflow-jobs#list-jobs-for-a-workflow-run-attempt
- https://docs.github.com/en/rest/actions/workflow-runs#list-workflow-runs-for-a-workflow
- https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#permissions
- https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#concurrency

Checkout and artifact upload actions are pinned by commit. The unbound predecessor
remains in immutable proposal aa0e6f77072a8ef7e1eef538a7a91e00b88d14a5.
The final independent review of this complete bound control must remain external
to its own binding. This README describes the permitted operation; actual outcomes
belong to the original control evidence.
