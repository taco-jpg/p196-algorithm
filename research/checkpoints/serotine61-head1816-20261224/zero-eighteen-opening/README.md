# Zero-eighteen opening certificate

Status: **source complete; Lean compilation 和 official replay pending**.

The endpoint is:

```lean
N228ZeroEighteenOpening.first228_zero_eighteen_fifth_zero_or_nine
  (Q : Nat → List Nat)
  (h : N228Construction.First228 Q)
  (k : Fin 3) (e : Nat) (T : List Nat)
  (hroot : Q (76*k.val) = [18,16,0,18,e] ++ T) : e=0 ∨ e=9
```

The actual fifth coefficient occurs in `hroot`. No additional width hypothesis
is imposed. All sixteen opening edges belong to the same shifted original `Q`.

## Actual work preserved

`extract_zero_eighteen_opening.py` selects the seventeen saved origins with
prefix `[18,16,0,18,e]` 和 `e` outside `{0,9}`. It reads only the existing
`refine5/result.json` 和 phase00 through phase15 packets. It performs no model
query or transition evaluation. The manifest pins those files, the generator,
the extracted rows, 和 every generated Lean source.

The frontier sizes are:

```text
17, 9, 18, 19, 37, 21, 42, 43, 83, 68, 129, 104, 204, 150, 296, 266, 0
```

The packet contains one literal `Data` module, 104 independent decision-check
modules with at most sixteen source prefixes each, sixteen symbolic phase
modules, 和 the original `First228` composition. There are 140 public theorem
endpoints in 122 modules. The phase modules combine the independent checks with
`N228Head1816.stepCheck_append_checked` from the corrected `SplitCore` source,
whose required SHA256 is recorded in the manifest. That helper must itself have
passed its gate before accepted-object reuse.

The five initial physical cells are retained through phase6. Phase7 crops the
prefix to four. The remaining modules use direct `stepCheck` statements only;
they introduce no extra cell 和 no refreshed-state hypothesis.

## Remaining precise proof obligation

The phase15 target is empty. Its seventeen chunk modules explicitly request
direct proofs of `stepCheck (tableFrame 15) chunk [] = true`; `check15` combines
those proofs. The saved graph used a refreshed transition model at that phase.
Its empty saved target is **not** being treated as a verified direct guard.
The actual Lean gate must establish every direct carry case in these chunk
statements. A failed check must remain a failed source obligation.

All other generated decision checks, elaboration, imported axiom audit, 和
official replay also remain pending. No new theorem is claimed established by
this extraction. The source-binding receipt verifies only saved-row identity,
chunk partitions, module hashes, 和 import order.

The inverse `ZeroEighteen` source derives `e=4 ∨ 16≤e` for the same root. A
future accepted composition with this opening endpoint can exclude the branch
once both sides 和 the actual-fifth existence adapter have passed their gates.
