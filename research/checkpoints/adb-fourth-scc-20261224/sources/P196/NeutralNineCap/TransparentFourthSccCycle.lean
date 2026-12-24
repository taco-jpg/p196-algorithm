import P196.NeutralNineCap.TransparentFourthSccRank3
import P196.NeutralNineCap.TransparentFourthSccRank4
import P196.NeutralNineCap.TransparentFourthSccRank5
import P196.NeutralNineCap.TransparentFourthSccRank6
import P196.NeutralNineCap.TransparentFourthSccRank7
import P196.NeutralNineCap.TransparentFourthSccRank10
import P196.NeutralNineCap.TransparentFourthSccRank11
import P196.NeutralNineCap.TransparentFourthSccRank12
import P196.NeutralNineCap.TransparentFourthSccRank13
import P196.NeutralNineCap.TransparentFourthSccRank14
import P196.NeutralNineCap.TransparentFourthSccRank15
import P196.NeutralNineCap.TransparentFourthSccRank16
import P196.NeutralNineCap.TransparentFourthCycle
import Lean.PrivateName
namespace NeutralNineCap.TransparentFourthScc
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
open NeutralNineCap.TransparentSecondSeventeenCycle NeutralNineCap.TransparentThirdLocal
open NeutralNineCap.TransparentThirdCycle NeutralNineCap.TransparentThirdCertificate
open NeutralNineCap.TransparentFourthLocal NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentFourthBinding NeutralNineCap.TransparentFourthCycle
set_option Elab.async false
set_option maxHeartbeats 4000000
macro "sccMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.bounded_monotone))
macro "sccAlphabet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentThirdCycle
    `NeutralNineCap.TransparentThirdCycle.rank_to_alphabet))

theorem checked_scc_local (a x w R T : Nat) (ha : rankTwo a=true)
    (hx : keep1 a x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) :
    sccCheck a x w R T=true := by
  have ax : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by
    simp [rankTwo] at ha
    omega
  rcases ax with h|h|h|h|h|h|h|h|h|h|h|h <;> subst a
  · exact sccCheck3 x w R T hx hw hR hT
  · exact sccCheck4 x w R T hx hw hR hT
  · exact sccCheck5 x w R T hx hw hR hT
  · exact sccCheck6 x w R T hx hw hR hT
  · exact sccCheck7 x w R T hx hw hR hT
  · exact sccCheck10 x w R T hx hw hR hT
  · exact sccCheck11 x w R T hx hw hR hT
  · exact sccCheck12 x w R T hx hw hR hT
  · exact sccCheck13 x w R T hx hw hR hT
  · exact sccCheck14 x w R T hx hw hR hT
  · exact sccCheck15 x w R T hx hw hR hT
  · exact sccCheck16 x w R T hx hw hR hT

theorem scc_rank_edge (a x w d z u R T : Nat) (ha : rankTwo a=true)
    (hx : fourthSupport a x w=true) (hd : fourthSupport d z u=true)
    (hw : w≤18) (hu : u≤18) (hR : R≤1) (hT : T≤1)
    (ht : fourthTransition a x w d z u R T) :
    cycleRank a x w ≤ cycleRank d z u ∧
    (cycleRank d z u = cycleRank a x w → recurrent a x w=true) := by
  have hkeep : keep1 a x=true := by
    have H := hx
    simp only [fourthSupport,Bool.and_eq_true] at H
    exact H.1.1
  have H := checked_scc_local a x w R T ha hkeep hw hR hT
  unfold fourthTransition at ht
  dsimp only at ht
  obtain ⟨hg,hd',hz',hu'⟩ := ht
  unfold sccCheck at H
  dsimp only at H
  rw [←hd',←hz',←hu'] at H
  simp only [hx,hd,hg,hu,decide_true,Bool.true_and,if_true,Bool.and_eq_true,
    decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at H
  exact ⟨H.1,fun e => H.2.resolve_left (by simpa [e])⟩

private theorem bounded_head (W : List Nat) (hb : ∀ x∈W, x≤18) : W.headD 0≤18 := by
  cases W with
  | nil => decide
  | cons x xs => exact hb x (by simp)
private theorem bounded_tail (W : List Nat) (hb : ∀ x∈W, x≤18) : ∀ x∈W.tail, x≤18 := by
  cases W with
  | nil => simp
  | cons a A => intro x hx; exact hb x (by simp_all)

/-- The same complete physical return has constant condensation rank and avoids
all seven extra triples. No physical realization of a graph cycle is asserted. -/
theorem cycle_fourth_rank_and_recurrent (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 4≤(Q 0).length)
    (hr : (Q 0).headD 0=0) (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) :
    cycleRank (second (Q (2*i))) (third (Q (2*i))) (fourth (Q (2*i))) =
      cycleRank (second (Q 0)) (third (Q 0)) (fourth (Q 0)) ∧
    recurrent (second (Q (2*i))) (third (Q (2*i))) (fourth (Q (2*i)))=true := by
  let F : Nat → List Nat := fun j => Q ((2*j)%(4*m))
  have hc : F (2*m)=F 0 := by simp [F,show 2*(2*m)=4*m by omega]
  have hs (j : Nat) (hj : j<2*m) :
      fourthSupport (second (F j)) (third (F j)) (fourth (F j))=true := by
    have hthird := cycle_third_support m Q hm h (by omega) hr hb j hj
    have hfourth := cycle_fourth_support m Q hm h hw hr hb j hj
    simp [fourthSupport,F,Nat.mod_eq_of_lt (by omega : 2*j<4*m),
      hthird,hfourth.1,hfourth.2]
  have bb (j : Nat) : ∀ x∈F j, x≤18 := hb _ (Nat.mod_lt _ (by omega))
  have aBound (j : Nat) : second (F j)≤18 := bounded_head _ (bounded_tail _ (bb j))
  have wBound (j : Nat) : fourth (F j)≤18 := bounded_head _ (bounded_tail _ (bounded_tail _ (bounded_tail _ (bb j))))
  let G : Nat → Nat := fun j => cycleRank (second (F j)) (third (F j)) (fourth (F j))
  have edges (j : Nat) (hj : j<2*m) : G j≤G (j+1) ∧
      (G (j+1)=G j → recurrent (second (F j)) (third (F j)) (fourth (F j))=true) := by
    have rank : secondRank (second (F j))=2 := by
      simpa only [F,Nat.mod_eq_of_lt (by omega : 2*j<4*m)] using cycle_second_rank_two m Q hm h (by omega) hr hb j hj
    have hsnext : fourthSupport (second (F (j+1))) (third (F (j+1))) (fourth (F (j+1)))=true := by
      by_cases hnext : j+1<2*m
      · exact hs _ hnext
      · rw [show j+1=2*m by omega,hc]; exact hs 0 (by omega)
    have trans := cycle_fourth_transition m Q hm h hw hr hb j hj
    dsimp at trans
    obtain ⟨R,T,hR,hT,ht⟩ := trans
    have ht' : fourthTransition (second (F j)) (third (F j)) (fourth (F j))
        (second (F (j+1))) (third (F (j+1))) (fourth (F (j+1))) R T := by
      simpa only [F,Nat.mod_eq_of_lt (by omega : 2*j<4*m)] using ht
    exact scc_rank_edge _ _ _ _ _ _ _ _ (sccAlphabet _ (aBound j) rank)
      (hs j hj) hsnext (wBound j) (wBound (j+1)) hR hT ht'
  have hgC : G (2*m)=G 0 := by simp only [G,hc]
  have hmono := sccMono G (2*m) (fun j hj => (edges j hj).1)
  have gc (j : Nat) (hj : j≤2*m) : G j=G 0 := by
    have h0 := hmono 0 j (by omega) (by omega)
    have h1 := hmono j (2*m) (by omega) (by omega)
    omega
  have e := (edges i hi).2 ((gc (i+1) (by omega)).trans (gc i (by omega)).symm)
  constructor
  · simpa [G,F,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using gc i (by omega)
  · simpa only [F,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using e

#print axioms checked_scc_local
#print axioms scc_rank_edge
#print axioms cycle_fourth_rank_and_recurrent
end NeutralNineCap.TransparentFourthScc
