import P196.NeutralNineCap.TransparentFourthRank3
import P196.NeutralNineCap.TransparentFourthRank4
import P196.NeutralNineCap.TransparentFourthRank5
import P196.NeutralNineCap.TransparentFourthRank6
import P196.NeutralNineCap.TransparentFourthRank7
import P196.NeutralNineCap.TransparentFourthRank10
import P196.NeutralNineCap.TransparentFourthRank11
import P196.NeutralNineCap.TransparentFourthRank12
import P196.NeutralNineCap.TransparentFourthRank13
import P196.NeutralNineCap.TransparentFourthRank14
import P196.NeutralNineCap.TransparentFourthRank15
import P196.NeutralNineCap.TransparentFourthRank16
import P196.NeutralNineCap.TransparentFourthBinding
import Lean.PrivateName
namespace NeutralNineCap.TransparentFourthCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
open NeutralNineCap.TransparentSecondSeventeenCycle NeutralNineCap.TransparentThirdLocal NeutralNineCap.TransparentThirdCycle NeutralNineCap.TransparentThirdCertificate
open NeutralNineCap.TransparentFourthLocal NeutralNineCap.TransparentFourthRanks NeutralNineCap.TransparentFourthBinding
set_option Elab.async false
set_option maxHeartbeats 4000000
macro "fourthMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.bounded_monotone))
macro "fourthAlphabet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentThirdCycle
    `NeutralNineCap.TransparentThirdCycle.rank_to_alphabet))

theorem checked_fourth_local (a x w R T : Nat) (ha : rankTwo a=true)
    (hx : keep1 a x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) :
    fourthCheck a x w R T=true := by
  have ax : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by
    simp [rankTwo] at ha
    omega
  rcases ax with h|h|h|h|h|h|h|h|h|h|h|h <;> subst a
  · exact check3 x w R T hx hw hR hT
  · exact check4 x w R T hx hw hR hT
  · exact check5 x w R T hx hw hR hT
  · exact check6 x w R T hx hw hR hT
  · exact check7 x w R T hx hw hR hT
  · exact check10 x w R T hx hw hR hT
  · exact check11 x w R T hx hw hR hT
  · exact check12 x w R T hx hw hR hT
  · exact check13 x w R T hx hw hR hT
  · exact check14 x w R T hx hw hR hT
  · exact check15 x w R T hx hw hR hT
  · exact check16 x w R T hx hw hR hT

theorem fourth_rank_edge (a x w d z u R T : Nat) (ha : rankTwo a=true)
    (hx : keep1 a x=true) (hd : keep1 d z=true) (hw : w≤18) (hu : u≤18)
    (hR : R≤1) (hT : T≤1) (ht : fourthTransition a x w d z u R T) :
    outScore d z u ≤ outScore a x w ∧ inScore a x w ≤ inScore d z u ∧
    (outScore d z u = outScore a x w → outScore a x w = 5) ∧
    (inScore d z u = inScore a x w → inScore a x w = 5) := by
  have H := checked_fourth_local a x w R T ha hx hw hR hT
  unfold fourthTransition at ht
  dsimp only at ht
  obtain ⟨hg,hd',hz',hu'⟩ := ht
  unfold fourthCheck at H
  dsimp only at H
  rw [←hd',←hz',←hu'] at H
  simp only [hx,hd,hg,hu,decide_true,Bool.true_and,if_true,Bool.and_eq_true,
    decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at H
  exact ⟨H.1.1.1,H.1.1.2,fun e => H.1.2.resolve_left (by simpa [e]),fun e => H.2.resolve_left (by simpa [e])⟩

private theorem bounded_head (W : List Nat) (hb : ∀ x∈W, x≤18) : W.headD 0≤18 := by
  cases W with
  | nil => decide
  | cons x xs => exact hb x (by simp)
private theorem bounded_tail (W : List Nat) (hb : ∀ x∈W, x≤18) : ∀ x∈W.tail, x≤18 := by
  cases W with
  | nil => simp
  | cons a A => intro x hx; exact hb x (by simp_all)

/-- All even vertices on an actual closing return have both maximal ranks. -/
theorem cycle_fourth_support (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 4≤(Q 0).length)
    (hr : (Q 0).headD 0=0) (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) :
    outScore (second (Q (2*i))) (third (Q (2*i))) (fourth (Q (2*i)))=5 ∧
    inScore (second (Q (2*i))) (third (Q (2*i))) (fourth (Q (2*i)))=5 := by
  let F : Nat → List Nat := fun j => Q ((2*j)%(4*m))
  have hc : F (2*m)=F 0 := by simp [F,show 2*(2*m)=4*m by omega]
  have hs (j : Nat) (hj : j<2*m) : keep1 (second (F j)) (third (F j))=true := by
    simpa only [F,Nat.mod_eq_of_lt (by omega : 2*j<4*m)] using cycle_third_support m Q hm h (by omega) hr hb j hj
  have bb (j : Nat) : ∀ x∈F j, x≤18 := hb _ (Nat.mod_lt _ (by omega))
  have aBound (j : Nat) : second (F j)≤18 := bounded_head _ (bounded_tail _ (bb j))
  have wBound (j : Nat) : fourth (F j)≤18 := bounded_head _ (bounded_tail _ (bounded_tail _ (bounded_tail _ (bb j))))
  let O : Nat → Nat := fun j => outScore (second (F j)) (third (F j)) (fourth (F j))
  let I : Nat → Nat := fun j => inScore (second (F j)) (third (F j)) (fourth (F j))
  have edges (j : Nat) (hj : j<2*m) : O (j+1)≤O j ∧ I j≤I (j+1) ∧
      (O (j+1)=O j → O j=5) ∧ (I (j+1)=I j → I j=5) := by
    have rank : secondRank (second (F j))=2 := by
      simpa only [F,Nat.mod_eq_of_lt (by omega : 2*j<4*m)] using cycle_second_rank_two m Q hm h (by omega) hr hb j hj
    have hsnext : keep1 (second (F (j+1))) (third (F (j+1)))=true := by
      by_cases hnext : j+1<2*m
      · exact hs _ hnext
      · rw [show j+1=2*m by omega,hc]; exact hs 0 (by omega)
    have trans := cycle_fourth_transition m Q hm h hw hr hb j hj
    dsimp at trans
    obtain ⟨R,T,hR,hT,ht⟩ := trans
    have ht' : fourthTransition (second (F j)) (third (F j)) (fourth (F j))
        (second (F (j+1))) (third (F (j+1))) (fourth (F (j+1))) R T := by
      simpa only [F,Nat.mod_eq_of_lt (by omega : 2*j<4*m)] using ht
    exact fourth_rank_edge _ _ _ _ _ _ _ _ (fourthAlphabet _ (aBound j) rank)
      (hs j hj) hsnext (wBound j) (wBound (j+1)) hR hT ht'
  have hoC : O (2*m)=O 0 := by simp only [O,hc]
  have hiC : I (2*m)=I 0 := by simp only [I,hc]
  have hmonoI := fourthMono I (2*m) (fun j hj => (edges j hj).2.1)
  let revO : Nat → Nat := fun j => O (2*m-j)
  have hrev (j : Nat) (hj : j<2*m) : revO j≤revO (j+1) := by
    have H := (edges (2*m-(j+1)) (by omega)).1
    have he : 2*m-(j+1)+1=2*m-j := by omega
    simpa only [revO,he] using H
  have hmonoO := fourthMono revO (2*m) hrev
  have oc (j : Nat) (hj : j≤2*m) : O j=O 0 := by
    have h0 := hmonoO 0 (2*m-j) (by omega) (by omega)
    have h1 := hmonoO (2*m-j) (2*m) (by omega) (by omega)
    simp only [revO,Nat.sub_zero,Nat.sub_self,hoC,show 2*m-(2*m-j)=j by omega] at h0 h1
    omega
  have ic (j : Nat) (hj : j≤2*m) : I j=I 0 := by
    have h0 := hmonoI 0 j (by omega) (by omega)
    have h1 := hmonoI j (2*m) (by omega) (by omega)
    omega
  have e := edges i hi
  have o := e.2.2.1 ((oc (i+1) (by omega)).trans (oc i (by omega)).symm)
  have z := e.2.2.2 ((ic (i+1) (by omega)).trans (ic i (by omega)).symm)
  simpa only [O,I,F,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using And.intro o z
#print axioms checked_fourth_local
#print axioms fourth_rank_edge
#print axioms cycle_fourth_support
end NeutralNineCap.TransparentFourthCycle
