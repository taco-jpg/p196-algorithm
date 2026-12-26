# LowerTransport: explicit closed synthetic goals

Status: SOURCE_ONLY_NATIVE_PENDING. This is a source-inspection compatibility repair, not an observed native failure.

## Exact selection and public interface

Historical source: ccb2028d109b913f76340694bbf27f5821a6cc34, 2243 bytes, SHA256 5d8495acc14bea48d681e26a59d75b67727721294ae9d91aa5cb76a91b993c28.
Selected R1: 12c00d3cab8437e7a0ce33f36fc2085ebe0fdd6d, 2490 bytes, SHA256 cee410feca5c445cf7e106519f2a75523a646f7dc6b587238fc50c6961cb0665.
Unchanged full6 qualified audit: f944ddc68b8ed1b2aeb59e4e8c1a9cccd322cf50, 693 bytes, SHA256 be04d220ff2e85f7d9b432ff8e5fb1aa73e6f5c80ef9daf2ed1d595adc84314e.
Historical author contract: cf7f94d15894552fa26dd8b50df06579ac942d14.

```lean
theorem zero_f_lower_next_rows
    (s t : Nat → State) (a : Nat → Nat)
    (hprofile : ZeroFLowerProfile s)
    (ht : ∀ r, 6≤r → r<10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 6≤r → r<10 → emit (s r) (a r) (t r).high=a (r+1)) :
    ZeroFLowerProfile s ∧
    ((a 10=0 ∨ a 10=11) → PNineLowerRows s t a)
```

The arguments remain s, t, a, hprofile, ht, he. Transition and emission ranges remain 6 <= r < 10. The supplied lower profile remains first; binary terminal input is an implication in the conclusion. There is no new fit, width, time, upper-row transition, or terminal premise.

## Compatibility observation and exact change

The original hfill constructs five upper predicates of ZeroFZeroBinaryProfile (lowerCompletion s) with bare decide terms. lowerCompletion is an ordinary definition with nested conditionals; its first five values are fixed synthetic states. ZBalance and ZNG are also ordinary definitions. An unreduced goal can retain the supplied free variable s beneath lowerCompletion.

Official Lean v4.19.0 source https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Lean/Elab/Tactic/ElabTerm.lean runs preprocessPropToDecide before making the decision proof. That function instantiates metavariables, performs zeta reduction if free variables occur, then rejects remaining free variables. The complete official text is 26654 bytes, SHA256 2666434f7afc6ce686672a36f7c1068882d7f6a0978854a41d5e4c82d2a5d436. This is a source-level reason to close the goals explicitly; it is not a claimed compiler diagnostic.

R1 changes only the first five hfill proof terms:

```lean
  have hfill : ZeroFZeroBinaryProfile (lowerCompletion s) :=
    ⟨by change ZBalance ⟨1,0,0,9,true⟩ 9; unfold ZBalance; decide,by change ZNG ⟨0,1,0,-1,true⟩ 1 0; unfold ZNG; decide,by change ZNG ⟨0,0,1,-1,true⟩ 0 1; unfold ZNG; decide,by change ZNG ⟨0,0,1,-1,true⟩ 0 1; unfold ZNG; decide,by change ZNG ⟨0,0,1,-1,true⟩ 0 1; unfold ZNG; decide,
      hprofile.1,hprofile.2.1,hprofile.2.2.1,hprofile.2.2.2⟩

```

Each change command definitionally reduces the existing completion to its concrete state. The subsequent unfold exposes the ordinary predicate before decide. The first state has overflow 1, low 0, high 0, delay 9: the balance equation is 9+0=9+0 and both carry bounds hold. The second state has overflow 0, low 1, high 0. The third through fifth states have overflow 0, low 0, high 1. These are exactly the five pre-existing completion values. No supplied lower state is replaced.

## Preserved delegation and correlations

For every r >= 6, the equation lowerCompletion s r=s r is unchanged. The original proof transfers the supplied lower transitions and emissions by that equation, then calls p_nine_lower_next_rows once with the same t and a. Its three output predicates mention the current state only at row 8; the unchanged final simplification restores the supplied s8. All Zero, Eleven and Sixteen alternatives, current F.high constraints and successor cuts remain available.

The provider source is 946f87d8505cd552bb0efd38b6dd8ef0ce6f1b62. The existing independent combined lower/full-P9 review is 99fae4db0ebc058ed95e40dcb2c78d1936ef05ca. Provider native acceptance is not inferred. PI authored the inherited lower provider and this minimal repair; this packet records author preservation checks, not an independent review of either authored proof. Root assigned verification_route the new repair review.

## Evidence and limits

All 29 static preservation/API checks pass. Five ordered edits reproduce the selected source; reversing them recovers the historical full text literally. Both definitions, all three declaration headers, full6 audit, imports, namespace openings, options and every proof byte outside hfill remain unchanged. The entire proof tail beginning at htrans is literal.

No Lean/compiler/checker/original validator was executed. No accepted proof was replayed, no binary artifact was acquired, and no active controller, ref, current remaining11 selection, runtime cap or accepted-provider record was changed. The future13 historical DATA remains immutable; a later explicit selection may bind this R1 after independent review. P196 remains undecided.
