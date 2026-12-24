import P196.Foundations.LychrelDigitSums

/-!
Two ordinary two-step histories on one already saved incoming five-prefix path.
Both histories keep exactly the same three five-prefix words, yet the actual
inner high carry on the second edge differs. This is a finite control against
identifying carries from different times or independent existential witnesses.
It is not a 196-orbit witness or a realization of a local graph cycle.
Status: complete excluded source; native verification pending.
-/
namespace P196.Direct196Nongrowth.FivePrefixCarryCouplingControl

open Lychrel196 DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def digits (n i : Nat) : Nat := (n / 10 ^ i) % 10

private theorem digits_bounded (n i : Nat) : digits n i ≤ 9 := by
  have h := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  unfold digits
  omega

private theorem canonical_of_certificate (n L : Nat)
    (h : 0 < L ∧ 0 < digits n (L - 1) ∧ value (digits n) L = n) :
    Canonical n (digits n) L := by
  exact ⟨h.1, fun i _ => digits_bounded n i, h.2.1, h.2.2⟩

/-- The same incoming three-word prefix trace admits both actual high-inner
carry values on its second edge. Every carry belongs to its displayed orbit. -/
theorem same_prefix_history_distinct_high_carries :
  0 < 10013099434 ∧
  0 < 10013299434 ∧
  (List.range 3).map (orbit 10013099434) = [10013099434,53512130435,106915251970] ∧
  (List.range 3).map (orbit 10013299434) = [10013299434,53512530435,106916051970] ∧
  (Canonical (orbit 10013099434 0) (digits (orbit 10013099434 0)) 11 ∧
   Canonical (orbit 10013099434 1) (digits (orbit 10013099434 1)) 11 ∧
   Canonical (orbit 10013099434 2) (digits (orbit 10013099434 2)) 12 ∧
   Canonical (orbit 10013299434 0) (digits (orbit 10013299434 0)) 11 ∧
   Canonical (orbit 10013299434 1) (digits (orbit 10013299434 1)) 11 ∧
   Canonical (orbit 10013299434 2) (digits (orbit 10013299434 2)) 12) ∧
  (List.range 3).map (fun t =>
      (List.range 5).map (fun i =>
        columnSum (digits (orbit 10013099434 t)) (if t < 2 then 11 else 12) i)) =
    [[5,3,4,10,12],[10,6,9,1,5],[1,7,15,10,6]] ∧
  (List.range 3).map (fun t =>
      (List.range 5).map (fun i =>
        columnSum (digits (orbit 10013299434 t)) (if t < 2 then 11 else 12) i)) =
    [[5,3,4,10,12],[10,6,9,1,5],[1,7,15,10,6]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (digits (orbit 10013099434 t)) 11) (11-i))) = [[0,0,0,1,1,0],[1,0,0,0,0,0]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (digits (orbit 10013299434 t)) 11) (11-i))) = [[0,0,0,1,1,0],[1,0,0,0,0,1]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (digits (orbit 10013099434 t)) 11) i)) = [[0,0,0,0,1,1],[0,1,0,0,0,0]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (digits (orbit 10013299434 t)) 11) i)) = [[0,0,0,0,1,1],[0,1,0,0,0,0]] ∧
  [carry (columnSum (digits (orbit 10013099434 0)) 11) (11-5),
   carry (columnSum (digits (orbit 10013099434 1)) 11) (11-5)] = [0,0] ∧
  [carry (columnSum (digits (orbit 10013299434 0)) 11) (11-5),
   carry (columnSum (digits (orbit 10013299434 1)) 11) (11-5)] = [0,1] ∧
  carry (columnSum (digits (orbit 10013299434 0)) 11) (11-5) ≠
    carry (columnSum (digits (orbit 10013299434 1)) 11) (11-5) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply canonical_of_certificate
    decide

#print axioms same_prefix_history_distinct_high_carries

end P196.Direct196Nongrowth.FivePrefixCarryCouplingControl
