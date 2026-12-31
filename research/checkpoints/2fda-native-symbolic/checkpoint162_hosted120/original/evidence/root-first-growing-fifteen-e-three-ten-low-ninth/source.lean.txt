import P196.Actual196FirstGrowingFifteenEThreeNinthActual
import P196.Actual196C2BOneLowSeventhTerminalActual

/-!
The I7=10 branch with I8<=10 forces the SAME original terminal S5=7.
The existing ninth-column correlation forces G's reverse port to zero.
The accepted seventh-column tail then gives C6=9 and C7 in {12,13}.
The separate LowSeventh theorem supplies R5=3, R6=0 on the same original
actual successor. The resulting R prefix is retained, not excluded.
Every previous incoming witness, full map and original record is kept.
-/
namespace Actual196FirstGrowingFifteenEThreeTenLowNinth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196C2BOneLowSeventhTerminalActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_low_ninth_terminal_columns
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hi8 : I 8≤10) :
    C 6=9 ∧ (C 7=12 ∨ C 7=13) := by
  have hp := history.previous_ports
  have base := hp.previous_remaining.previous.previous.1
  have hgBound := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1
    (L-8) (Nat.sub_le L 8)
  have hgZero : DecimalDigits.carry G (L-8)=0 := by
    by_cases hz : DecimalDigits.carry G (L-8)=0
    · exact hz
    · have hgOne : DecimalDigits.carry G (L-8)=1 := by omega
      have hi11 := ((history.ten_nongrowing hi7).2.2.2 hgOne).1
      omega
  have hfBound := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1
    (L-8) (Nat.sub_le L 8)
  have hc6 : C 6=9 := by
    simpa only [hp.original_three,Nat.reduceAdd] using hp.previous_remaining.c_six
  have hc7 := (hp.ten_tail hi7).2.2.2.2.2.2
  rw [hgZero] at hc7
  exact ⟨hc6,by omega⟩

theorem actual_ten_low_ninth_terminal
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hi8 : columnSum i L 8≤10) :
    columnSum s W0 5=7 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,3,0] := by
  have actual := history.1.1
  have original := history.1.2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth⟩ := history.2
  obtain ⟨hc6,hc7⟩ := ten_low_ninth_terminal_columns R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 hi8
  exact actual_original_low_seventh_terminal t L N M V K0 W0 v e a p c s
    actual original ports.previous_remaining.previous.sixth.original_v_zero hc6 hc7

def FifteenEThreeTenLowNinthActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  (columnSum i L 7=10 → columnSum i L 8≤10 →
    columnSum s W0 5=7 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,3,0])

theorem refine_ten_low_ninth_actual_history
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTenLowNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  refine ⟨history,?_⟩
  intro hi7 hi8
  exact actual_ten_low_ninth_terminal t tI L N M V K0 W0 v
    i h g f e a p c s history hi7 hi8

theorem ten_low_ninth_actual_history_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTenLowNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  history.1

#print axioms ten_low_ninth_terminal_columns
#print axioms actual_ten_low_ninth_terminal
#print axioms refine_ten_low_ninth_actual_history
#print axioms ten_low_ninth_actual_history_preserves

end Actual196FirstGrowingFifteenEThreeTenLowNinth
