# Bounded literal certificate gate: two pending modules

Status: PREPARED, NOT NATIVELY VERIFIED. P196 remains unresolved.
This is the current packet description; REVIEW.md and RETRY.md retain the
historical six-module preparation and repair records.

The source and canonical --changed base is
8de146372a0bdedcb4528087f7d92e80eec42ac0. The next gate selects only:

- P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate
- P196.NeutralNineBoundaryClock.NineteenLiteral.Exclusion

The single new registry fragment owns exactly five endpoints: survivors_eq_nil,
follows_228_eq_false, no_literal_row, tail_at_most_eighteen and predecessor_ne_none.
The already accepted six modules and twelve endpoints are not selected again.
Their source bytes and all other previously pinned sources remain unchanged.

Certificate has SHA256
12824a27e02b89bd22e965f54530c138549c217e3c4fe29bbc313ff863ad307a.
Exclusion has SHA256
7ffee9ad6049624ee925d6cad80b20e027a4c2ec1572c2bed1e9a51f8487e926.
The reviewed source snapshots and registry are in certificate-source-review/.
The separate source-only checkpoint remains an additional ancestry record;
its exploratory raw JSON is not duplicated in this packet.

## Exact obligation and physical consumers

The only finite proof obligation is survivors=[] by decide +kernel. The
unchanged accepted Domain enumerates all19*76 literal starts x::replicate19 9
and applies the exact original follows predicate for228 edges. No arithmetic
mirror, native_decide, external search output or guessed survivor filter is
used as its certificate. No emptiness or successful finite computation is
claimed before the real compiler and kernel replay finish.

Exclusion supplies that pending certificate to the three accepted conditional
physical consumers. It retains the same P,t,s,p and original LeftCaps228
hypotheses, with rows modulo228. It introduces no odd carry-clock premise,
shorter physical period, replacement boundary/predecessor, cap-existence claim
or general P196 verdict. Its intended conclusions are literal-row exclusion,
tail length at most18 and exclusion of none for the same supplied predecessor.

## Dependencies and immutable verification

The actual import closure contains122 P196 modules: the two targets and120
accepted imports. Independently, all125 sources pinned by the accepted run
are retained in the input hash guard and match the exact accepted base. Only
the two new source paths may appear in the Lean source delta against8de146372.

All six protected policy files, check_inputs.py, run_verification.py and the
official checker path are unchanged. The original canonical build, same-object
kernel replay and imported-axiom audit remain mandatory. The resource limits
remain one CPU,8GiB address space,1200-second CPU and native-process wall limits,
3600-second whole-gate limit, one replay job, batch size1 and20-minute replay
budget. No local native Lean process is run during packet preparation.

The workflow restores only the authentic same-PR cache:

lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-347bcc96c0435915ca40a10c0b43d8bbb8acc052-51648398273-1

There is no fallback; fail-on-cache-miss remains true. The normal unique save
key and PR-only exact-head checkout remain unchanged. No Lake trace or replay
ledger is manufactured. A miss, timeout, failed decision or compiler error
must preserve the actual partial result without acceptance.

The accepted run's complete permanent evidence and original binary object
archive are in accepted-run-51648398273/. The unrequested old-head run's actual
metadata and log are in old-head-run-51648395958/; it is not silently omitted.
The historical missing-checkpoint-script maintenance failure remains explicit
and is not repaired or bypassed by this proof packet.

Root coordinates one post-integration trigger on the existing PR491 with the
organizer. Preparation does not move any remote ref, open another PR, trigger
a workflow or merge into the r9 baseline or main.
