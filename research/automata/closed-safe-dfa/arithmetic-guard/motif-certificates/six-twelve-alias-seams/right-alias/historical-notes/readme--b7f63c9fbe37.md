# Original scalar6/12 right-cap alias requirement

Status: SOURCE_ONLY_UNCOMPILED. Complete ordinary Lean source, one complete imported public type 和 one ordered axiom audit. Independent Root review 和 actual native qualification remain pending.

## Exact new statement

```lean
theorem returned_scalar_nonzero_right_alias
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ j, ∃ hj : j < p, (e j hj).overflow = 1 ∧
      (((f j).motif = [6] ∧ 15 ∈ (f j).right) ∨
       ((f j).motif = [12] ∧ 3 ∈ (f j).right))
```

The endpoint retains the supplied positive period, every original MotifEdge, literal full Frame return, both scalar phases, 和 the initial nonzero central-defect premise. It gives an actual growth phase with15 in the right cap on the six phase or3 on the twelve phase.

## Proof interfaces

The local suffix invariant retains overflow, low carry, bounded high carry, 和 the exact growth delay. Stock output can only come from stock input or the matching growth alias. The true-center terminal case uses evenness 和 the qualified zero-defect commutation theorem. Thus an alias-free nonzero suffix obeys rightAdded + target leading-stock count <= input leading-stock count.

The full returned path transports scalar motifs exactly. Qualified zero-defect propagation shows that every phase remains nonzero under the literal return. Qualified rigid-left transport removes left additions 和 fixes the original right layout. The stock inequality then telescopes to zero total added gain. Qualified original terminal budgeting 和 positive terminal frequency on the exact finite carrier contradict that zero.

Ten private scalar/carrier adapters are literal qualified c1c44 source reuse. A 1031-character phase-classification fragment is retained from the reviewed FlatDebt draft with source-only credit. No private declarations are imported.

## Scope limits

This does not assert an actual196 attachment, the existence of a returned scalar path, a full scalar exclusion, zero-sector exclusion, or sign preservation. A matching alias somewhere in the right cap is only a necessary condition. Its exact gain-producing position 和 any forced central-defect sign remain separate research.

## Exact verification scope

984 reproducible pure static comparisons 和21 complete API joins have zero findings. These checks verify whole source/type/contract/closure identities; they do not execute Lean. All35 imported providers are qualified under current173. The source itself remains uncompiled.

SOURCE adc8de67a078a124321c3095df77c30deb9b2f35
DRIVER abb5d88a897f4a4668dd9ca0a618b63a9ca0b653
API f4545f789db9e0a3b9d48594356398cb7da591b4
CLOSURE aefe83a277f0c824e53176e82628d9ee2e12f747
CHECKER ea58e9bf9a9744f9c6e7a23b7bbbf52d05363ba8
INPUTS f597495fea384a1c23adc3ef5a343be7887625b0
CHECKS bc230fcd9d4f086a47725af0bd436f45faefe1b8
