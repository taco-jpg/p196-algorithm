import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete phase50 preimage on the original surviving phase49 head8 row.
The same source word and literal terminal16 remain in every branch.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFiftyFourteenThirteenPreimage

private theorem scalar_preimages (r s q g : Nat)
    (hr : r≤18) (hs : s≤1) (hq : q≤1)
    (hPort : (r+s)/10=1)
    (hg : g=r%10+(r+s)%10)
    (hCell : (g+1)%10+(17+(g+q)/10)%10=13) :
    (r=12 ∧ s=1 ∧ g=5) ∨ (r=17 ∧ s=0 ∧ g=14) := by
  have hrCases : r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨
      r=15 ∨ r=16 ∨ r=17 ∨ r=18 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hrCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hg
  all_goals
    subst g
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hCell
  all_goals decide

theorem phase50_head_eight_fourteen_thirteen_preimage
    (R X : List Nat)
    (hR : bounded R)
    (hI : bounded (aligned (8::R) 0 0))
    (hReverse : exitCarry R.reverse 0=1)
    (hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::X)++[16]) :
    ∃ S, bounded S ∧ bounded (aligned S 1 0) ∧
      ((R=12::S ∧ exitCarry S.reverse 0=1 ∧
          paddedScan (aligned S 1 0) 0 0
            (5+exitCarry (aligned S 1 0).reverse 0) 8=X++[16]) ∨
       (R=17::S ∧ exitCarry S.reverse 0=0 ∧
          paddedScan (aligned S 1 0) 1 0
            (4+exitCarry (aligned S 1 0).reverse 0) 8=X++[16])) := by
  have hRne : R≠[] := by
    intro he
    have hh : (0:Nat)=1 := by
      simpa only [he,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨r,S,hWord⟩ := List.exists_cons_of_ne_nil hRne
  have hr : r≤18 := hR r (by rw [hWord]; exact List.mem_cons_self)
  have hS : bounded S := fun x hx => hR x
    (by rw [hWord]; exact List.mem_cons_of_mem r hx)
  let s := exitCarry S.reverse 0
  have hs : s≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hPort : (r+s)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s] using hReverse
  let g := r%10+(r+s)%10
  let H := aligned S (r/10) 0
  have hImage : aligned (8::R) 0 0=17::g::H := by
    rw [aligned_cons,hReverse]
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    rw [hWord,aligned_cons] <;> rfl
  have hH : bounded H := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem g hx))
  let q := exitCarry H.reverse 0
  have hq : q≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hRear : exitCarry (g::H).reverse 0=(g+q)/10 := by
    rw [List.reverse_cons,exit_append] <;> rfl
  have hCut := hMap
  rw [hImage,padded_scan_cons,padded_scan_cons] at hCut
  have hSecond := congrArg (fun L : List Nat => L.tail.headD 0) hCut
  have hCell : (g+1)%10+(17+(g+q)/10)%10=13 := by
    simpa only [List.cons_append,List.tail_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv,hRear] using hSecond
  have hScalar := scalar_preimages r s q g hr hs hq hPort rfl hCell
  have hTail := congrArg (fun L : List Nat => L.tail.tail) hCut
  have hRemaining : paddedScan H ((g+1)/10) 0 ((g+q)%10) 8=X++[16] := by
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,q] using hTail
  rcases hScalar with ⟨hr12,hs1,hg5⟩|⟨hr17,hs0,hg14⟩
  · have hHI : H=aligned S 1 0 := by simp only [H,hr12,Nat.reduceDiv]
    have hBound : bounded (aligned S 1 0) := by simpa only [hHI] using hH
    have hMod : (5+q)%10=5+q := by omega
    have hRest : paddedScan H 0 0 (5+q) 8=X++[16] := by
      simpa only [hg5,Nat.reduceAdd,Nat.reduceDiv,hMod] using hRemaining
    refine ⟨S,hS,hBound,Or.inl ⟨?_,hs1,?_⟩⟩
    · simpa only [hr12] using hWord
    · simpa only [q,hHI] using hRest
  · have hHI : H=aligned S 1 0 := by simp only [H,hr17,Nat.reduceDiv]
    have hBound : bounded (aligned S 1 0) := by simpa only [hHI] using hH
    have hMod : (14+q)%10=4+q := by omega
    have hRest : paddedScan H 1 0 (4+q) 8=X++[16] := by
      simpa only [hg14,Nat.reduceAdd,Nat.reduceDiv,hMod] using hRemaining
    refine ⟨S,hS,hBound,Or.inr ⟨?_,hs0,?_⟩⟩
    · simpa only [hr17] using hWord
    · simpa only [q,hHI] using hRest

#print axioms phase50_head_eight_fourteen_thirteen_preimage
end PhaseFiftyFourteenThirteenPreimage
end UniformCapLeftTailDynamics
