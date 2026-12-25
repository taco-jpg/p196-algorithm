## Accepted: typed compatible Head18 pairs

The unchanged module `P196.NeutralNineCap.CompatibleHead18Pairs` is accepted from the original official gate 和 complete original-byte binding.

For `LeftCaps228 P`, a returning RIGHT cap under the SAME actual `leftCarry (P t) t`, 和 nonempty RIGHT rows at every phase, a LEFT root `P (76*k)=[18,b]++T` forces `b=16 ∨ b=18`. This retains arbitrary finite `T`, all three independent roots, the full collars, 和 the true closing edge. It transports previously accepted original head18 restrictions to the typed compatible-pair interface. It supplies no isolated LEFT exclusion or cap construction.

### Original verification evidence

- Successful protected attempt: run [51764498091](https://github.com/taco-jpg/p196-algorithm/actions/runs/51764498091), job `160027154246`, head `33f97484a02a909ff9c4ce6183a0f4171f849d70`.
- Rules, build, kernel replay, 和 requested axiom audits: PASS in **203.551656869 s**.
- Exactly **207 selected source identities**, **31 fresh official replays**, 和 **2 new endpoint inventories**. The original report contains 6,759 repository source identities; that larger count is not the selected closure.
- The artifact exports **one target object**, 117,864 bytes, SHA-256 `84e17b9e05ea77d5d65ecfa01052fe00f18fb3a81a57e03ab40369ce7dfbe90c`. The 30 restored dependency replays do not imply their object bytes were exported.
- New target replay key: `185b8486dbdb79315bf855a2262f8d545795449a854ec08d31192efb77ffccda`.
- Both original inventories contain exactly `propext`, `Classical.choice`, 和 `Quot.sound`.
- The separately reviewed data-only collector completed once: run `51767337868`, job `160036296958`. It preserved **232 original members / 235 anchored original blobs**, with **one successful-artifact transfer 和 one member pass**. Final reviews reused those bytes.
- The first attempt remains recorded as installer HTTP 503 / missing `lake` before any Lean build or replay. The successful attempt later failed maintenance because `tools/audit_checkpoints.py` was absent in its historical tree; that maintenance failure is retained separately from the official verification PASS.

### Exact acceptance records

Final PROOF commit: `138e24e2fe3fbc8e3f83c1760962343591be654b`

- [PROOF.json](https://github.com/taco-jpg/p196-algorithm/blob/138e24e2fe3fbc8e3f83c1760962343591be654b/research/checkpoints/13b-compatible-head18-pairs-recovery/acceptance/PROOF.json): `3c51163d51fd646c8a3ccbe610045d8e1a39cfe3cd57ca84d92f0aa5e979fc9e`
- Final manifest: `64fae3ca134b7a65e692142be8521a3d689045920ab75af7e817c435cee849b7`
- Original-byte intake: `bf2d9be9deded3241d9b42af382798d38e6811f827600b80064149ed903a607e`
- Independent final source/semantic peer: `f1e9411ac302920c4337ddc0d6013dfec68ef1df230a23fba4bf42ec275ec352`
- Publisher final binding: `cb20c52b323a0c0865d77c45e1641c141bd708bbb023587405c05802b712e8cc`
- Accepted source: `dc49f9c72b9a4609fcb6e9eaddacaf7dad7ce4134b8ef37e7fb87d6a5665e14e`
- Complete original artifact: `29244f372a71116ac793e09097ef90427babcd26ced9601ad74828a7dee264d7`, 813,413 bytes.

The proof records are reachable through `p196-publication-anchor-20261223`. Canonical-main integration is being prepared against the current repository instructions; no main installation or runtime application is claimed here. Library delivery remains pending actual save while the workspace is offline; intended filename `P196_CompatibleHead18Pairs_Verified_2026-12-23.zip`. **P196 remains UNRESOLVED.**

### Exact accepted source

```lean
import P196.NeutralNineCap.CompatiblePair17413
import P196.N228ReturningRootPairs.SharpFirst228
import P196.N228ClosingPair1814.First228
import P196.N228RootPrefix1817.AllWidths

/-!
Reuse already verified ORIGINAL root-pair exclusions at the explicitly
compatible neutral-pair goal. The RIGHT stream keeps the SAME actual LEFT
carry and is nonempty at all228 rows. This supplies a necessary construction
filter; it does not exclude an isolated LEFT cap or construct a RIGHT cap.
No original exclusion or numerical search is repeated.
-/
namespace NeutralNineCompatiblePair
open NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- A compatible LEFT root beginning18 has second coefficient16 or18.
The displayed LEFT tail and all228 actual carry values remain arbitrary.
The existing full-collar bridge supplies a third original cell even when
the displayed LEFT tail is empty. -/
theorem compatible_caps_head18_second (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (hRn : ∀ t, t<228 → R t≠[])
    (k : Fin 3) (b : Nat) (T : List Nat)
    (hp : P (76*k.val)=[18,b]++T) : b=16 ∨ b=18 := by
  have hfull := first228_of_compatible_caps P R hL hR hRn
  let J : List Nat := (T++[9,9])++([9,9]++R (76*k.val))
  have hj : joined P R (76*k.val)=18::b::J := by
    simp only [joined,hp,J,List.append_assoc,List.cons_append,List.nil_append]
  have hJn : J≠[] := by simp [J]
  cases hJ : J with
  | nil => exact False.elim (hJn hJ)
  | cons c U =>
    have hroot : joined P R (76*k.val)=18::b::c::U := by
      simpa only [hJ] using hj
    have hpairs := N228ReturningRootPairs.first228_root_pairs
      (joined P R) hfull k 18 b c U hroot
    have hb : b=14 ∨ b=16 ∨ b=17 ∨ b=18 := by
      simpa [N228ReturningRootPairs.rootPairs] using hpairs
    rcases hb with hb|hb|hb|hb
    · subst b
      exact False.elim (N228ClosingPair1814.first228_no_pair1814
        (joined P R) hfull k (c::U) hroot)
    · exact Or.inl hb
    · subst b
      exact False.elim (N228RootPrefix1817.first228_no_prefix1817_all_widths
        (joined P R) hfull k (c::U) (by simpa using hroot))
    · exact Or.inr hb

/-- Every other second coefficient under head18 lacks a nonempty RIGHT
completion under this SAME actual LEFT carry. No LEFT-only exclusion. -/
theorem no_compatible_right_of_head18_second (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (b : Nat) (T : List Nat)
    (hb16 : b≠16) (hb18 : b≠18)
    (hp : P (76*k.val)=[18,b]++T) :
    ¬ ∃ R : Nat → List Nat,
      NeutralNineCap.ReturningNeutralRightCap (fun t => leftCarry (P t) t) R ∧
      (∀ t, t<228 → R t≠[]) := by
  rintro ⟨R,hR,hRn⟩
  rcases compatible_caps_head18_second P R hL hR hRn k b T hp with h16|h18
  · exact hb16 h16
  · exact hb18 h18

#print axioms compatible_caps_head18_second
#print axioms no_compatible_right_of_head18_second
end NeutralNineCompatiblePair
```
