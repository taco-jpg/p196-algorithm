# Guarded serial archive continuation

This controller is isolated from the organization publication and from main. Its
canonical proof contract remains f0226331937874c910faa84d6bf48c4f426e94a3:
the original ZIP, dependency closure, Lean toolchain, verifier, kernel replay,
and allowed-axiom policy. No archived Lean source or original canonical
configuration is edited.

## One scheduler and exact prior acceptance

The maintained execution workflow is
[continue-uncovered-archive-verification.yml](../../.github/workflows/continue-uncovered-archive-verification.yml)
on maintenance/archive-parallel-20261223, the branch that owns the original
partial build caches. It consolidates the guarded scheduler introduced at
1e3032a0a1b4884cc0f2137c4360f3a2dc36491a with the existing full diagnostic and
source-bound progress transport. The former parallel workflow is a read-only
retirement notice. The standalone launcher in archive_serial_continuation.py is
retired; its original canonical receipt selector remains in use.

The immutable 17-package receipt intake is Git blob
d85034ab12fdfd6d0ff5a655c82158ed72a90d27. It accounts for K7C000 through K7C014,
K7C016, and K7C018: 5,053 archived modules and 34 final endpoints. The collector
reuses those exact receipt/report/log/preparation bytes, through their pinned
aggregate artifact or exact retained Git blobs after artifact expiration. Every
claimed pass is checked again by the original canonical aggregate. Failed,
invalid, and duplicate historical attempts remain retained; they cannot mask a
later valid receipt or add duplicate source coverage.

The initial requested recovery scope is K8C004 only. Execution stays disabled
until a reviewed activation or an explicit dispatch. A request never guarantees
execution: freshly accepted scopes, successful jobs awaiting receipts, and scopes
owned by other running or queued workflows are excluded. At most two retry jobs
run concurrently; this first target has one job.

## Live ownership and incomplete observations

The controller inventories canonical artifacts repository-wide, including the
later default-branch K8C010 pilot and completed continuations. It reads all pages
of every nonterminal archive run and its jobs. Only the exact original 30-package
matrix excludes K8C010 from its future scope. Later generic matrices and unknown
archive controllers reserve the complete future package universe unless their
scope is already known through completed jobs. This avoids repeating the earlier
mistake of treating every parallel workflow as if it omitted the pilot.

The same guarded planning policy runs before preparation and again immediately
before the first compiler process. Canonical receipts are refreshed in both
checks. New artifact arrivals or incomplete pagination require a fresh read and
cannot authorize execution. The existing read-only queue observer and preservation
jobs do not claim compiler ownership.

These checks are scheduling evidence, not an atomic cross-workflow lock. GitHub
can change between the last API observation and process launch. No cancellation
is performed by this continuation workflow. The earlier reviewed queue
reconciliation and all its interrupted or failed outcomes remain separate
historical evidence.

The original 1e303 observation excluded nine accepted packages and the then-live
K8C010 pilot. That observation is historical. The current accepted set comes
from freshly validated receipts; a completed failed pilot becomes eligible only
when no accepted receipt or other live owner exists.


## Use the maintained workflow

Open **Continue only uncovered original archive packages** in GitHub Actions and
select branch maintenance/archive-parallel-20261223. Set packages to a
comma-separated list of original package names. With execute set to false,
the workflow performs software checks and a fresh receipt/ownership inventory.
With execute set to true, it can run only requested scopes that remain eligible
after both live guards. The default package is the current targeted K8C004 recovery.

The same operation is available through the GitHub CLI:

```sh
gh workflow run organization-archive-serial-continuation.yml \
  --repo taco-jpg/p196-algorithm \
  --ref maintenance/archive-parallel-20261223 \
  -f execute=false -f packages=K8C004
```

The selection artifact records accepted packages, genuine unfinished candidates,
deferred live scopes, and any successful jobs awaiting canonical receipts. A
reviewed execution uses execute=true with the same requested scope; it does not
bypass those exclusions.

A completed successful job whose exact canonical verify step was skipped is a
no-build scheduling observation, not a compiler success awaiting a nonexistent
receipt. Missing or ambiguous step metadata remains conservative. This distinction
was covered by the 100-test scheduling/transport suite in run51593800957,
job159466329601. Its complete archive aggregate remained failed because fourteen
packages were still unaccepted; software-test success did not change that result.

Run51593449319 performed no Lean execution: a queued software review conservatively
reserved future scope, so planning selected no compiler work. After that review
finished, the same sole K8C004 request continued in run51594602635. Its final
precompiler observation rejected incomplete pagination before any Lean process.
The collector now discards and retries incomplete or duplicate collection reads
from page one, with a finite bound and retained retry observations. Exhaustion
remains an error; malformed metadata is never treated as empty coverage. Four
additional regressions exercise those cases alongside the existing tests. Finish software
review before activating a compiler attempt and avoid pushing watched controller
files during its planning stages; a pending controller can correctly defer another
run. The standalone sibling branch was retired at
927b83e1c385024e712102d60ddefb2145c33274, preserving its original source history.

## Original sources with the reviewed serial profile

The unchanged helper archive_serial_profile.py supplies only
weakLeanArgs = ["-DElab.async=false"] in a separate staged Lake profile.
It intercepts lake build only in the selected package's staged project; other
Lake commands, dependency builds, kernel replay, and axiom checks keep their
original invocation and acceptance criteria.

The original 16 GiB per-process address-space limit, one requested Lean pool
worker, one replay worker, and 19,200-second canonical timeout remain. The
requested pool setting is not a hard observed operating-system thread count.
The observer retains full child streams, command lines, and measured process
samples. The active workflow records the profile hash and actual delegated
invocation; a profile alone never establishes a theorem.

K7C003 serial success and the additional validated width-seven package receipts
establish prior execution evidence. K8C004's original build failed at its Branch
module, whose original source contains 4,095 separate finite kernel decisions.
Its original truncated log does not establish the underlying error. The targeted
serial run must supply the actual width-eight result and diagnostics; the
controller does not infer a cause or increase the resource cap.

## Reuse compiled progress before a cold start

The original exact K8C004 cache was observed absent by preservation run
51588382337 after the original workflow had saved it. That run also captured
source-bound partial caches for K8C001 and K8C002. Their pinned artifacts,
manifest hashes, exact source fingerprints, and capture identities are retained
by archive_continuation.py. These are progress bundles, not accepted proofs.

Transport distinguishes two existing formats. A cache-restoration bundle has
three bound files: progress-manifest.json, archive-preparation.json, and
lake-progress.tar.gz. A current-attempt bundle additionally includes
origin-attempt-receipt.json. The collector verifies the outer artifact digest,
size, producer identity, exact member set, manifest, source binding, and payload
before the existing progress restorer checks every cache file against the
unchanged canonical preparation. It never combines unrelated caches.

If no retained bundle exists, the workflow observes the exact selected cache key
and restores only a confirmed exact match at the original
RUNNER_TEMP/p196-archive-PACKAGE/lean/.lake path. A listed cache that fails exact
restoration stops execution. A cold attempt requires both explicit cold-start
permission and a successful same-attempt metadata observation that the exact
key is absent. API errors and ambiguous cache states are not absence.

After an executed attempt, the workflow preserves source-bound progress as an
independent artifact and saves an immutable same-input cache key. If interruption
prevents a canonical attempt receipt or a stable snapshot, preservation remains
metadata-only and records that limitation; it does not claim a recovered bundle.

## Complete acceptance remains the original gate

The collector passes one independently validated receipt per package to the
unchanged original aggregate. Missing packages keep its status failed and its
exit code nonzero. A successful package, software test, transport, or collection
step is not complete archive acceptance.

Only the original full union check can establish that all 31 packages, all
34,867 archived Lean modules, 16 shared active dependencies, and all 62 final
endpoints passed. Main's active proof gate remains a separate scope.
