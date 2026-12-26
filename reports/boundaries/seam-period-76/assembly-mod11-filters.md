# Exact modulo-11 filters for the rec0/N76/V3 assembly

**LEAN-VERIFIED.** The exact accepted-edge hypotheses below imply 38 necessary alternating-sum residues for the length-18 seam. This application supplies explicit consequences of the existing full moving-wall checker for the proposed rec0/U20/N76/V3 construction. It does not supply an accepted edge or a cycle witness.

## Exact theorem and target

The endpoint `N76AssemblyMod11.seam_residue_filters` takes `Q : Nat → List Nat` with these hypotheses:

```lean
hQ : ∀ t, t < 76 → (Q t).length = 18
hE : ∀ t, t < 76 → MovingWall.mwedgeOK 10 (N76AssemblyMod11.edge Q t) = true
```

Its conclusion is:

```lean
∀ t r, (t, r) ∈ N76AssemblyMod11.seamTable →
  Agent2Exterior.alternatingSum (Q t) % 11 = r
```

The alternating sum starts with a positive sign at local seam index0. It is an integer sum, with Euclidean remainder modulo11. `hE` is the complete existing checker, including the canonical-number transition and nonpalindrome conditions. It is not a statement about an independently encoded SAT predicate.

`Data.lean` fixes the following geometry. The root head `B_t` and outer band `U_t` are the eight literal rows of the existing fixture `calculation/boundaries/moving-wall/carry-corridors/lat_b10_p8_0.txt`, indexed by `t%8`; their lengths are39 and 20. The center-side band `V_t` has the six literal rows

```text
[10,10,4], [5,2,5], [10,4,10], [2,5,5], [4,10,10], [5,5,2].
```

Write `s_t = floor(10*t/76)`. The left seam padding is the first `s_t%20` entries of `U_t`. The right padding has length `(3-s_t%3)%3`, with entries `V_t[(s_t+j)%3]`. The center `C_t` consists of the first `(2+floor((t+1)/2))%6` entries of the repeated `V_t` band. Thus

```text
J_t = leftPadding_t ++ Q(t%76) ++ rightPadding_t
H_t(a,k) = B_t ++ U_t^a ++ J_t ++ V_t^k
word_t(a,k) = H_t(a,k) ++ C_t ++ reverse(H_t(a,k)).
```

The code uses the existing `MovingWall.mwtm` word definition; `word_folded` proves the displayed regrouping. The root head and all padding contributions remain in the calculation.

The exact edge from time `t` to `t+1` carries the four adapter trim counts below. Division and subtraction are the natural-number operations used by the checker.

```text
pB  = 1
pJL = 1 + s_(t+1)/20 - s_t/20
pJR = 1 - ((s_(t+1)+2)/3 - (s_t+2)/3)
pC  = 1 + (length(C_t) + (1-t%2))/6
```

Consequently its stock update is `a' = a+pB+pJL-2`, `k' = k+pJR+pC-2`. These are the stocks in the actual `mwedge_step` conclusion. The theorem does not assume an independent carry model.

## Proof of each residue

For a target `t%4=1`, the table starts at `t-1` and uses one edge. For a target `t%4=2`, it starts at `t-2` and uses two edges. Source stocks are `a=k=4`. `CaseValid` checks the phase bounds, target relation, source-center palindrome and even length, intermediate stock lower bounds, odd target-center length, residue range, and final charge equation. The intermediate stock bounds justify the second use of `mwedge_step` when needed.

At the source, `PaperMod11.folded_even` gives alternating sum zero for the complete word because its center is even and palindromic. The half-word is arbitrary. In particular, there is no assumption that the root head has zero alternating charge.

The existing `RootedAllPhaseMod11.value_alternating_mod11` transfers this fact to the evaluated ordinary number. The existing `step_preserves_zero` preserves zero modulo11 under ordinary decimal reverse-and-add. `MovingWall.mwedge_step` identifies that ordinary next value with the exact target template at the updated stocks. Repeating this argument when necessary gives zero target charge after one or two actual checked edges.

For an odd target center, `PaperMod11.folded_odd` and the existing append identity express the complete charge as

```text
chargeOffset(p,a,k) + chargeSlope(p,a) * alternatingSum(Q),
chargeSlope(p,a) = 2 * paritySign(length(leftWord(p,a))).
```

Here `leftWord = B ++ U^a ++ leftPadding` and `rightWord = rightPadding ++ V^k`. The offset includes both words and the center; it retains the entire root contribution. The exact hypothesis `Q.length=18` fixes the signs of the right-word and center terms. The slope is either2 or-2, hence invertible modulo11. The finite checked charge equation for a residue `0≤r<11` therefore forces `alternatingSum(Q)%11=r`.

## Coverage and six-copy agreement

`seamTable` is the authoritative 38-pair table. Its target-index list equals `(List.range 76).filter (fun t => t%4==1 || t%4==2)`. `first_cases_table` binds it to the actual predecessor cases used by the filter theorem. The machine-readable copy is [seam_residues.json](../../../calculation/n76_assembly_mod11/seam_residues.json).

The full proposed assembly has456 phases: six copies of the local76-phase seam. `copy_0_checked` through `copy_5_checked` validate `CaseValid` against the actual absolute-phase geometry and trims in every copy. `observedTable` contains228 entries; its target indices are exactly the phases below456 congruent to1 or2 modulo4. `all_cases_table` binds those entries to the checked copy cases. `six_copy_consistency` proves that mapping every absolute phase to its remainder modulo76 produces exactly six copies of `seamTable`.

This agreement supplies no cross-copy contradiction. The number456 is the assembly phase count, not a verified numerical-orbit survival horizon. The main implication needs only edges0 through75; acceptance of all456 proposed edges would imply those hypotheses.

## Attribution and limitations

The general modulo11 facts are existing work. `P196.Bands.Complementary.AlternatingCharge.AlternatingCharge` supplies the alternating-sum algebra and normalization congruence. `P196.DigitCarry.Charges.FoldedWordsMod11.Words` supplies the folded-word parity identities. `P196.Boundaries.PeriodicCaps.RootedAllPhaseMod11.Core` supplies the value congruence and ordinary preservation of zero residue. The complete canonical-number transition is supplied by `P196.Bands.MovingWall.Cert` and its existing dependencies. This package specializes these established results to the exact N76 assembly; it introduces no new modular law or transition checker.

The residue table is a necessary condition for the stated accepted-edge family. An exact encoding of that family already entails these conditions. Explicit gates may assist propagation, but no solver speedup is claimed. No theorem here identifies a separate binary predicate with `mwedgeOK`; a filtered UNSAT computation would require its own soundness bridge before excluding a broader search predicate.

No accepted edge, closed456-phase cycle, growing all-width certificate, infinite nonpalindromic orbit, or decimal Lychrel number is proved.

## Verification and provenance

The three modules compile with Lean4.19.0 and pass independent `lean4checker` replay. The22 declared theorems were axiom-audited. The filter endpoints use only `propext`, `Classical.choice`, and `Quot.sound`; all14 finite table endpoints use no axioms. The repository gate is `LEAN_NUM_THREADS=1 KERNEL_REPLAY_JOBS=1 python3 tools/verify.py --changed HEAD` against an isolated baseline containing the existing dependencies.

The source fixture SHA256 is `255b35a3965180f0754e3604996ce65f40bd24707fcf4eff2f9ed4a6e2995ee3`. The canonical compact JSON of the ordered `[phase,residue]` pairs has SHA256 `0aa78bc936b91a6d45ab3d0dc61e76e38fae1403329479f120242604c541125f`. These hashes identify the copied input and table; the mathematical necessity and coverage are established by the Lean theorems.
