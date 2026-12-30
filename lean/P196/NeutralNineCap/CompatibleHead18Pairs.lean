import P196.NeutralNineCap.CompatiblePair17413
import P196.ThreeLapSeamCycles.ReturningRootPairs.SharpFirst228
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Pair18_14.First228
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.AllWidths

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
