import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteen

/-! Complete phase46/phase48 boundary for the surviving o10/t9 arm.
The existing onePhase46Tail, eighteenPhase46Tail and onePhase48Tail are reused.
Every complete map and terminal4 is retained.
SOURCE ONLY: original Lean compilation and kernel verification are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenZeroLower
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineFifteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNineTenBoundarySources

private theorem one_ten_boundary_scalar
    (b c : Nat) (hb : b≤18) (hc : c≤1)
    (h : b%10+1+(b+c)/10=10) :
    (b=9 ∧ c=0) ∨ b=18 := by
  by_cases hb9 : b=9
  · exact Or.inl ⟨hb9,by omega⟩
  · exact Or.inr (by omega)

/-- Source9 leaves low inlet0; the full last4 is retained. -/
theorem phase46_one_nine_complete_factor
    (C : List Nat) (hCr : exitCarry C.reverse 1=0) :
    onePhase46Tail (9::C)=10::
      List.zipWith (·+·) (digits C 0++[4+exitCarry C 0])
        (9::(digits C.reverse 1).reverse) := by
  have hr : exitCarry (9::C).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hCr,
      Nat.reduceAdd,Nat.reduceDiv]
  unfold onePhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 9 C 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hCr,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- Source18 uses the existing complete eighteen-tail residual. -/
theorem phase46_one_eighteen_complete_factor
    (C : List Nat) (hC : bounded C) :
    onePhase46Tail (18::C)=10::eighteenPhase46Tail C := by
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hq : (18+exitCarry C.reverse 1)/10=1 := by omega
  have hm : (18+exitCarry C.reverse 1)%10=8+exitCarry C.reverse 1 := by omega
  have hr : exitCarry (18::C).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  unfold onePhase46Tail eighteenPhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 18 C 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hm,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- Empty B gives[6]. The head10 selects source9/port0 or source18. -/
theorem one_phase46_head_ten_preimages
    (B L : List Nat) (hB : bounded B)
    (hmap : L=onePhase46Tail B) (hhead : L.headD 0=10) :
    ∃ C : List Nat, bounded C ∧
      ((B=9::C ∧ exitCarry C.reverse 1=0) ∨ B=18::C) := by
  cases B with
  | nil =>
    have hL : L=[6] := by
      simpa only [onePhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    have hbad : (6:Nat)=10 := by simpa only [hL,List.headD_cons] using hhead
    exact False.elim ((by decide : (6:Nat)≠10) hbad)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hfirst : L.headD 0=b%10+1+(b+exitCarry C.reverse 1)/10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [onePhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry,
        Nat.add_zero,Nat.add_assoc] using hh
    have hrow := one_ten_boundary_scalar b (exitCarry C.reverse 1) hb hc
      (hfirst.symm.trans hhead)
    refine ⟨C,hC,?_⟩
    rcases hrow with ⟨hb9,hc0⟩ | hb18
    · exact Or.inl ⟨by rw [hb9],hc0⟩
    · exact Or.inr (by rw [hb18])

abbrev NineTenBoundarySources (B L E R : List Nat) : Prop :=
  L=onePhase46Tail B ∧ E=aligned L 0 1 ∧
    eightElevenPhase48Tail 8 E=(9::R)++[4] ∧
    ∃ C J F : List Nat,
      L=10::J ∧ E=1::F ∧ bounded C ∧ bounded J ∧ bounded F ∧
      exitCarry J.reverse 1=1 ∧ exitCarry E.reverse 0=0 ∧
      F=aligned J 1 1 ∧ onePhase48Tail F=R++[4] ∧
      ((B=9::C ∧ exitCarry C.reverse 1=0 ∧
        J=List.zipWith (·+·) (digits C 0++[4+exitCarry C 0])
          (9::(digits C.reverse 1).reverse)) ∨
       (B=18::C ∧ J=eighteenPhase46Tail C))

/-- The identical L has upper11 and the complete target9 preimage.
The resulting full factors retain both maps and their terminal4. -/
theorem phase46_one_phase48_nine_boundary
    (B L E R : List Nat) (hB : bounded B) (hL : bounded L) (hE : bounded E)
    (hEne : E≠[]) (hLr : exitCarry L.reverse 1=1)
    (hLmap : L=onePhase46Tail B) (hEword : E=aligned L 0 1)
    (h48 : eightElevenPhase48Tail 8 E=(9::R)++[4]) :
    NineTenBoundarySources B L E R := by
  have hRows := (phase48_eight_nine_aligned_source_rows L E R hL hE hEne hLr hEword h48).2.2
  have hUpper := one_phase46_tail_head_upper B L hB hLmap
  have hTen : L.headD 0=10 ∧ exitCarry L.tail.reverse 1=1 ∧
      E.headD 0=1 ∧ exitCarry E.reverse 0=0 := by
    rcases hRows with h10 | h15
    · exact h10
    · have hbad : (15:Nat)≤11 := by simpa only [h15.1] using hUpper
      exact False.elim ((by decide : ¬((15:Nat)≤11)) hbad)
  obtain ⟨C,hC,hBcases⟩ := one_phase46_head_ten_preimages B L hB hLmap hTen.1
  have hLne : L≠[] := by
    intro hn
    have hbad : (0:Nat)=10 := by simpa only [hn,List.headD_nil] using hTen.1
    exact (by decide : (0:Nat)≠10) hbad
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl10 : l=10 := by simpa only [hLcons,List.headD_cons] using hTen.1
  have hL10 : L=10::J := by simpa only [hl10] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hL10]
    exact List.mem_cons_of_mem 10 hx
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [hL10,List.tail_cons] using hTen.2.1
  let F := aligned J 1 1
  have hE1 : E=1::F := by
    have hh : E=aligned (10::J) 0 1 := by simpa only [hL10] using hEword
    have hs := hh.trans (aligned_cons 10 J 0 1)
    simpa only [F,hJr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
  have hF : bounded F := by
    intro x hx
    apply hE x
    rw [hE1]
    exact List.mem_cons_of_mem 1 hx
  have hFmap : onePhase48Tail F=R++[4] := by
    have hh : eightElevenPhase48Tail 8 (1::F)=(9::R)++[4] := by
      simpa only [hE1] using h48
    rw [phase48_eight_one_complete_factor F hF] at hh
    have hcat : 9::onePhase48Tail F=9::(R++[4]) := by
      simpa only [List.cons_append] using hh
    exact (List.cons.inj hcat).2
  refine ⟨hLmap,hEword,h48,C,J,F,hL10,hE1,hC,hJ,hF,hJr,hTen.2.2.2,rfl,hFmap,?_⟩
  rcases hBcases with ⟨hB9,hCr⟩ | hB18
  · have hh : 10::J=onePhase46Tail (9::C) := by
      simpa only [hL10,hB9] using hLmap
    rw [phase46_one_nine_complete_factor C hCr] at hh
    exact Or.inl ⟨hB9,hCr,(List.cons.inj hh).2⟩
  · have hh : 10::J=onePhase46Tail (18::C) := by
      simpa only [hL10,hB18] using hLmap
    rw [phase46_one_eighteen_complete_factor C hC] at hh
    exact Or.inr ⟨hB18,(List.cons.inj hh).2⟩

#print axioms phase46_one_nine_complete_factor
#print axioms phase46_one_eighteen_complete_factor
#print axioms one_phase46_head_ten_preimages
#print axioms phase46_one_phase48_nine_boundary

end PhaseFortyThreeSevenEightElevenOneNineTenBoundarySources
end UniformCapLeftTailDynamics
