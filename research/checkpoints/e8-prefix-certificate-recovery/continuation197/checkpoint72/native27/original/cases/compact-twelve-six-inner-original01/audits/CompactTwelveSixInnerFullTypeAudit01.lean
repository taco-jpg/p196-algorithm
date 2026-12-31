import CompactTwelveSixInner
open Rec0Rotation Rec0Rotation.CompactTwelveSixInner W20Spatial
set_option autoImplicit false

example :
    OddReturn.Closes innerProfile terminalRows ∧ OddReturn.Ends innerProfile :=
  @physical_terminal

example : Link innerProfile spatialColumn innerProfile :=
  @column_link

example : ∀ (n : Nat), n = 3 ∨ n = 7 → ∀ (t : Nat),
    compactOK t (innerPort t) (innerRow n t) = true ∧
    compactStep t (innerPort t) (innerRow n t) = innerRow n (t + 1) ∧
    (innerRow n t).reverse = innerRow n t ∧
    (innerRow n t).length =
      (if t % 4 = 0 ∨ t % 4 = 3 then 2*n+1 else 2*n) ∧
    (innerRow n t).head? = some (innerColumn t) ∧
    (innerRow n t).all (fun x => decide (x ≤ 18)) = true :=
  @three_seven_physical

example : ∀ (n t : Nat),
    innerRow n (t + 4) = innerRow n t ∧ innerPort (t + 4) = innerPort t :=
  @inner_period

#print physical_terminal
#print column_link
#print three_seven_physical
#print inner_period
#print axioms physical_terminal
#print axioms column_link
#print axioms three_seven_physical
#print axioms inner_period
