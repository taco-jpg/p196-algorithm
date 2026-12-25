# Even ancestry: six final state-closure repairs

Status: complete source-only repair; independent peer review requested; native acceptance pending.

- Baseline source:1d7af4544f863b73769311300b3ebb2abed9f694.
- Repaired source:25fafd5194feab2ba6af379010c430c5c16188fd (39,966 UTF-8 bytes;1,198 split lines).
- Exact reversible six-stage delta:0a1dad3391b7480dd74ad2e9d29f7077fd1c530b.
- Original candidate:043ab3386581c6c0f6b0f88c86d4e15ef559c732.
- Original failed run:51780479045.
- Collected original raw log:6ff98976fcdf85186871f01dd13e802af04c6550.

## Observed failure 和 bounded repair

The retained stdout tail reports Omega failures at590:27 six times,805:25 twice 和960:53 twice, each reporting no usable constraints. Earlier diagnostics are truncated in that tail. This report does not infer an exhaustive original error list or a runtime hotspot.

The source's final state closures unfolded the state predicates with simp only, then asked Omega to prove the entire logical goal, including already-fixed numeral equalities. The authorized repair makes those fixed constructors explicit while preserving every branch split 和 arithmetic hypothesis.

| Private declaration | Explicit final constructor | Residual goals for Omega |
| --- | --- | --- |
| ng_r1 | refine ⟨rfl,rfl,?_⟩ | R2 coefficient alternatives in C,D |
| ng_r2 | refine Or.inl ⟨rfl,rfl,?_⟩ | R3 nongrowth alternatives in C,D |
| g_r2 | refine Or.inr ⟨rfl,?_,?_,?_⟩ | B8/17,C1/10,D3/12 |
| ng_r3 | refine ⟨rfl,?_⟩ | R4 B/C/D alternatives |
| ng_r4 | refine ⟨rfl,rfl,?_,?_⟩ | C1 和 D15/18 |
| ng_r5 | refine ⟨rfl,rfl,rfl,?_⟩ | D17/18 |

Each replacement changes only the terminal simp-only/Omega phrase to the corresponding refine/Omega phrase. Earlier subst steps already make the supplied rfl fields literal. The private R2..R6 definitions reduce definitionally during constructor elaboration. In particular, g_r2 still retains all eight Cartesian alternatives; the constructor selects only the already-established growth side of R3.

## Exact preservation checks

- Exactly six positional substitutions; every forward stage 和 the complete inverse are exact.
- Only ng_r1,ng_r2,g_r2,ng_r3,ng_r4,ng_r5 bodies change.
- All declaration headers remain byte-exact.
- All other30 declaration blocks remain byte-exact under the static declaration splitter.
- All existing bit splits, scoped clear operations, arithmetic hypotheses 和 earlier proof steps are unchanged.
- Complete suffix beginning private theorem lift_transfer remains byte-exact.
- The Foundation import, namespace, all options 和 sole audit remain exact.
- maxHeartbeats remains2,000,000; no native limits or verifier code changed.
- Source line count remains1,198.
- Complete source 和 final delta receive exact remote readbacks.

This repair neither changes the public seven-supplied-edge theorem nor adds a premise or mathematical case. It does not claim that a new native run succeeds. Original failure evidence remains preserved.

Native invocations0; ref mutations0; artifact payload acquisitions0.
