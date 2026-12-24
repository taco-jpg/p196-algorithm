import P196.N228RootPrefix173Combined.Basic
import P196.N228ClosingPrefix173.Quartets

namespace N228RootPrefix173Combined
set_option Elab.async false
set_option maxHeartbeats 8000000

def widthFivePairs : List (Nat × Nat) :=
  [(1,13),(1,14),(1,15),(1,16),(1,17),(6,0),(6,1),(6,2),(6,10),(6,11)]

theorem widthFive_count : widthFivePairs.length=10 := by decide +kernel

private theorem combination_checked : supportedPairs.all (fun p => decide
    ((p.1=1 → p.2=9 ∨ 11≤p.2) →
     (p.1=5 → p.2=9 ∨ p.2=15 ∨ p.2=16 ∨ p.2=17 ∨ p.2=18) →
     (p.1=7 → p.2=9 ∨ p.2=17 ∨ p.2=18) →
     (p.1=10 → p.2=0) → p∈widthFivePairs))=true := by
  decide +kernel

/--The opening and closing certificates use the same actual root word.-/
theorem first228_pair173_ten (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d]++T)
    (hwidth : 5≤(Q (76*k.val)).length) : (c,d)∈widthFivePairs := by
  have hp := first228_pair173_supported Q h k c d T hroot
  have hc := N228ClosingPrefix173.first228_prefix173_quartets_width_five
    Q h k c d T hroot hwidth
  have hf := List.all_eq_true.mp combination_checked (c,d) hp
  exact (of_decide_eq_true hf) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

private theorem third_binary_checked : widthFivePairs.all
    (fun p => decide (p.1=1 ∨ p.1=6))=true := by decide +kernel

theorem first228_pair173_third_binary (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d]++T)
    (hwidth : 5≤(Q (76*k.val)).length) : c=1 ∨ c=6 := by
  have hp := first228_pair173_ten Q h k c d T hroot hwidth
  exact of_decide_eq_true (List.all_eq_true.mp third_binary_checked (c,d) hp)

#print axioms first228_pair173_ten
#print axioms first228_pair173_third_binary
end N228RootPrefix173Combined
