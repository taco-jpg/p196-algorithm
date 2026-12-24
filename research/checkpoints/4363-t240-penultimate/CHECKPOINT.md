# Coupled penultimate T240 projection — incomplete checkpoint

Status at this commit: the full physical Penult module compiles successfully with permitted foundational axioms and independent source-bound semantic review. Official kernel replay is pending. The finite graph certificates checked successfully in an earlier module attempt; two Boolean-proof API errors were fixed and the complete graph recompilation is active. No cap witness, exclusion, solver result, or P196 decision is claimed. The verified base is a351479a348b329da35aec31b55f87ca101a9594, including unchanged T240Spec.lean and Tail.lean. Source drafts contain no sorry, admit, or added axiom. They remain outside the verified source tree.

## Actual mathematical mechanism

For every complete accepted capsB cycle of width at least2, the existing Tail theorem fixes the final coefficient s_t=[8,16,14,10,2,4][t mod6]. Let x be the penultimate coefficient, a its actual lower incoming carry, c=scalarCarry(t), l=(x+a)/10, and h=(x+c)/10. The proposed necessary transition to successor penultimate y is:

- Odd t: l=c and y=(x+a)%10+(x+c)%10.
- t mod4=0: y=(s_t+l)%10+(x+c)%10.
- t mod4=2: (s_t+l)%10+(x+c)%10=s_(t+1), with an actual preceding coefficient z and its actual lower inlet b satisfying a=(z+b)/10 and y=(x+a)%10+(z+h)%10.

The final case retains the predecessor carry/digit coupling. Width2 uses the real preceding W20 cell; width1 has no penultimate column and is outside this statement. Both physical exits remain in the checker premise. In particular the width2 proof requires the high-exit guard.

The phase clock has period12, but the actual cap trace has240 independently indexed rows. Four incoming/outgoing pruning rounds on the necessary relation give the proposed domains:

0:[4,8,13,17]; 1:[12,16]; 2:[5,14]; 3:[10,12,15];
4:[2,6,11]; 5:[4,8]; 6:[8,17]; 7:[12,16];
8:[5,14]; 9:[10]; 10:[2]; 11:[2,4,6,8].

The cyclic proof uses the actual predecessor (t+239)%240 and actual successor (t+1)%240. It never identifies rows twelve phases apart. The proposed phase9/10 pins are useful extra construction restrictions; the existing tail-substituted GAC diagnostic is weaker at several phases.

The projected relation also admits the nonscalar relaxed12-cycle [4,12,5,10,2,4,8,12,5,10,2,2]. This is not a physical cap. It prevents interpreting the restriction as unconditional scalar-tail peeling.

## Sources and remaining proof obligations

Penult.lean reuses the exact private normalization/helper proof terms from the pinned verified Tail module through aliases; Tail source bytes are unchanged by agreement with its owner. It proves list decompositions, the exact physical predecessor boundary, the proposed full-edge projection, and the complete-cycle binding. Compilation is active; earlier local errors were a Nat index subtraction, a finite check requiring binder reversion, and an over-specific simplification.

PenultGraph.lean contains the exact five-stage domain lists, Boolean arithmetic relation, finite pruning certificate, actual240 closed-walk induction, checker endpoints, and relaxed countermodel. Its compilation follows the physical module.

Next required gates: finish both compilations, resolve every error, replay both modules with the official pinned Lean4.19 checker, audit endpoint axioms, independently review physical scope and cyclic indexing, then mark checked status. Nothing in this draft may be used as an established solver cut before those gates pass.

Coordination: issue481 comment8022417583. route_audit owns this projection; constructive_research owns the distinct reduced W23 representation and its solver invocation. No new solver is launched here. Tail.lean remains owned by constructive_research; stable public helper aliases can be added at integration after the current pinned query.

The separate retained T72 recovery audit is checkpoint1d8b451ae0e169674a20ce22ad2cbd2ee9fffeaf and issue481 comment8022591554. It supplies no authorization to duplicate an owner process whose liveness remains unconfirmed.

## Current preserved verification state

Physical source SHA256 eac39be6519bbb4e83d1564a363f8b302eaca5fabed38315176e321dd0394781, compilation exit0 in123.69954765299917seconds. The exact compile axiom output is penult-build.log. Independent review is PENULT_SEMANTIC_REVIEW.json. Tail source/object identities remain unchanged. The source now includes the corrected List.cons_append normalization; no helper proof was copied.

The full graph now also derives all-phase exclusion of coefficient9 and binary-inlet carry reset at the penultimate cell. Its finite four-round certificate and nonscalar relaxed-cycle certificate reduced with zero axioms; two uses of a Boolean equality as an iff were repaired before the active complete-module rebuild. These graph endpoints must not yet be used as checked construction cuts. replay_penult.py is the saved exact-identity official replay runner to execute after graph compilation succeeds. It checks all original dependency source/object hashes and rejects errors/sorryAx in both build logs.
