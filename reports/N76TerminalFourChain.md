# An actual terminal-four entry into the forward phase17 family

**LEAN-VERIFIED:** 7 new modules /15 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Connected paths

This result supplies actual original phase5/6 predecessors for a previously established forward family. The two entry steps reach one complete attained core; that same core is used in every later checker statement.

| Free word | Original accepted phases | Width18 condition | Complete width18 words |
|---|---|---|---:|
|Any bounded `W`|5–16|`W.length=5`|13|
|`W=U++[0,10]`, any bounded `U`|5–17|`U.length=3`|14|

The bounds mean every free coefficient is at most18. No independent normalization carry, accepted predecessor, or later supply is assumed by these final statements. Width conditions are needed only for the width18 corollaries.

## The phase5/6 connector

The explicit reset word and two source constructors are

```lean
resetCore W := [9,3,10] ++ W ++ [0,0,11]
fourPredecessor q R := [3,4,10+q] ++ R ++ [3,6,5,2]
fourSource r T := [7,9,r] ++ T ++ [7,12,10,4]
```

`mixed10 R` is the zip of actual low inlet1 digits with reversed actual high inlet0 digits. It differs from the earlier `mixedOne` map, whose reverse inlet is1. Both the digit bound and complete length of `mixed10` follow directly from normalization.

For bounded `W`, `resetCore W` has actual low inlet1 exit1 and reverse inlet0 exit0. Its complete mixed word is

```lean
[9,8,e] ++ mixed10 W ++ [c,1,2]
```

where `e=(norm 10 W.reverse 0).2` and `c=(norm 10 W 1).2`. Both are actual bounded exits.

The general phase5 supply uses `q≤3`, bounded `R`, and the actual premise `(norm 10 R 1).2=1`. Both full-word exits at original5 are0. Its entire physical window is

```lean
fourSource (2*q + (norm 10 R.reverse 0).2) (mixed10 R) ++ [10]
```

The final10 is the original discarded right coefficient, formed by the actual5+5 ports. Substituting `q=1` and the reset word gives the attained phase6 parameter `r=2` without a carry premise.

At original6 the terminal-four source has actual whole low exit0, unlike the earlier terminal13 variant. Its complete low and reversed high streams are computed with original inlets0 and1. Both whole exits are0, and the full middle window is

```lean
[8,16,r+9] ++ innerWith r T ++ [10,4,5,5]
```

The last5 is the original discarded right coefficient. The accepted complete target is `incomingTail 16 5 (((r+9)::innerWith r T)++[10,4])`. The unchanged `innerWith` map and normalization method are imported from `N76PhaseFourEntry`; the changed terminal boundary and its actual exit are checked explicitly.

## One simultaneously attained middle

Define `attainedWord W = innerWith 2 (mixed10 (resetCore W))`. Its exact mixed prefix `[9,8,e]` forces the leading coefficients `[11,17]`. Its exact mixed suffix `[1,2]` invokes the previously proved `inner_with_one_two_tail`, forcing the ending `[3,9]`.

Both equations concern this same whole `attainedWord`. Direct list equality, with its full length `W.length+7`, gives a single bounded `B` such that

```lean
attainedWord W = [11,17] ++ B ++ [3,9]
B.length = W.length + 3
```

The phase6 target inner core is consequently `[11,11,17]++B++[3,9,10,4]`. The imported compatible11 construction accepts original7–16 on exactly that core. This yields twelve consecutive original checks5–16, retaining every full intermediate word.

The phase5 source expands to `[3,4,11,9,3,10]++W++[0,0,11,3,6,5,2]`. It is a different source from the separately excluded planned entry ending `[13,11,0,2]`. This package does not assert any earlier phase4 predecessor for either source.

## Refinement supplying phase17

For bounded `D`, the new inner suffix lemma computes

```lean
innerWith 2 (D ++ [0,1,1,2]) = C0 ++ [1,2,3,9]
```

with bounded `C0`. The complete normalization streams and all four retained suffix coefficients remain in the proof.

The general `attained_phase17_ports` theorem considers `W=V++[10]` under the actual premise `(norm 10 V 1).2=0`. The complete normalizations give `mixed10 W = mixedOne V ++ [0]`; the reset's mixed word therefore ends `[0,1,1,2]`. Equating the resulting full attained word with its already proved leading `[11,17]` form gives

```lean
attainedWord (V ++ [10]) = [11,17] ++ C ++ [1,2,3,9]
C.length = V.length + 2
```

The final construction sets `V=U++[0]`. A bounded source's actual carry is at most1, so the appended0 discharges the required zero-exit premise. Thus `W=U++[0,10]` attains exactly the refined core `[11,11,17]++C++[1,2,3,9,10,4]`, with `C.length=U.length+3`.

The imported original7–17 theorem applies to this same `C`. The resulting `thirteen_original_edges` theorem lists the complete original checks5–17. At `U.length=3`, `C.length=6`, so original accepted-width equalities and the imported forward width result give all fourteen words width18.

## Lean registration and reuse

The package contains seven modules and15 endpoints, with the single registry root `TerminalFourSeventeenAssembly`. The base contributes five modules/ten endpoints; the phase17 entry refinement contributes two/five. Existing `N76PhaseFourEntry.FlexibleLeftEntry` and `.FlexiblePorts` remain external dependencies. The already reviewed forward construction is imported through `N76ForwardSeventeen.CompatibleElevenAssembly` and `.CompatibleElevenSeventeen`; its sources are not duplicated here.

This result credits the earlier full-window normalization method, `innerWith`, the terminal1,2 suffix lemma, accepted-width transport, and all original7–16/7–17 forward arithmetic. New claims are the terminal-four actual boundary, its phase5 supply/reset, simultaneous attainment of the compatible11 core, and the extra `[1,2]` refinement realized by `U++[0,10]`.

Neither family claims earlier original4 entry, original18 acceptance, a closed76/228 seam, ordinary196 membership or exclusion, or a decision of P196. In particular, an arbitrary attained `B` from the base theorem is not assumed to satisfy the refined suffix required by phase17.

## Retained verification

All seven final sources have matching successful Lean builds and official kernel replays:14 successful checks. One failed preliminary `TerminalFourPorts` elaboration is retained with its distinct source, receipt, and log. A separate failed mechanical review assertion is also retained: a broad short-name search found older `phase5_reset_entry` and `two_original_entries` declarations in other namespaces; the final review records those credited parents and checks the new namespace separately. It was not a failed Lean proof check.

Thirteen endpoints use only `propext` and `Quot.sound`. The two final phase17 composition/width endpoints additionally use standard `Classical.choice` through the imported forward proof. Independent semantic review receipts are SHA256 `3c9d9070f3dea3cacde175944caf0849bbf57228b3f0be5b91dc0f500425b942` and `6653eecbfda704274dc1e8537d95c26167b97dd086c36500af63293eb4aa2a9a`, with716 and785 enumerated pins respectively.

The publication candidate changes imports only. Every other source byte, namespace, theorem body, and original attempt remains unchanged. Its exact seven-module closure,15 endpoints, axiom lists, source hashes, receipts, and parent candidate are bound in the manifest and verification bundle. `N76ForwardSeventeen` was published unchanged at `4a63c0a26f590bd758ae3723c6c93d9f44184cb1` before this dependent public gate. Independent candidate review and the unchanged gate have now passed; packaging performs no new proof build, replay, numerical query, or public repository mutation.

## Original repository gate

`python3 tools/verify.py --changed 4a63c0a26f590bd758ae3723c6c93d9f44184cb1` passed: 7 builds/7 fresh official kernel replays/15 audits;51.887261seconds wall,51.302148seconds CPU,489688KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
