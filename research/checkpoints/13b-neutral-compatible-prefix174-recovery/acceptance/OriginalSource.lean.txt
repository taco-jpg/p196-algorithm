import P196.NeutralNineCap.CompatiblePair17413
import P196.N228ClosingPrefix174.First228

/-! Transport one already accepted ORIGINAL First228 restriction to a
compatible neutral pair. The RIGHT stream uses the SAME actual LEFT
carry and remains explicitly nonempty at every one of the228 phases.
No isolated LEFT exclusion is asserted. -/
namespace NeutralNineCompatiblePair

open NeutralNineLeftCharge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Each compatible LEFT root beginning17,4 has third coefficient at
least9. The tail, LEFT width and actual carry sequence remain arbitrary. -/
theorem compatible_caps_prefix174_third_ge_nine (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (hRn : ∀ t, t<228 → R t≠[])
    (k : Fin 3) (z : Nat) (T : List Nat)
    (hp : P (76*k.val)=[17,4,z]++T) : 9≤z := by
  have hj : joined P R (76*k.val) =
      [17,4,z]++((T++[9,9])++([9,9]++R (76*k.val))) := by
    simp only [joined,hp,List.append_assoc]
  exact N228ClosingPrefix174.first228_prefix174_third_ge_nine
    (joined P R) (first228_of_compatible_caps P R hL hR hRn)
    k z ((T++[9,9])++([9,9]++R (76*k.val))) hj

/-- A LEFT root17,4,z with z<9 has no explicitly nonempty compatible
RIGHT stream under that SAME actual carry sequence. -/
theorem no_compatible_right_of_prefix174_lt_nine (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (z : Nat) (T : List Nat)
    (hz : z<9) (hp : P (76*k.val)=[17,4,z]++T) :
    ¬ ∃ R : Nat → List Nat,
      NeutralNineCap.ReturningNeutralRightCap (fun t => leftCarry (P t) t) R ∧
      (∀ t, t<228 → R t≠[]) := by
  rintro ⟨R,hR,hRn⟩
  have hb := compatible_caps_prefix174_third_ge_nine P R hL hR hRn k z T hp
  omega

#print axioms compatible_caps_prefix174_third_ge_nine
#print axioms no_compatible_right_of_prefix174_lt_nine
end NeutralNineCompatiblePair
