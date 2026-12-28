import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourEighteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import Lean.PrivateName

/-! A complete phase32 prefix10,18,9 has following coefficient at most10.
The original terminal16 and all empty residual borders remain explicit.
Existing first-ten/eighteen suppliers are reused without a new census. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseThirtyTwoThirtyFourSixteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "nine_following32_ten_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing
    `UniformCapLeftTailDynamics.PhaseThirtyTwoTenFourteenFollowing.ten_source_scalar))
macro "nine_following32_nine_eighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourEighteenSources
    `UniformCapLeftTailDynamics.PhaseThirtyTwoThirtyFourEighteenSources.nine_eighteen_reverse_zero))
macro "nine_following32_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))

namespace PhaseThirtyTwoTenEighteenNineUpper

theorem phase32_ten_eighteen_complete_cut
    (L T : List Nat) (u i : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::18::T)++[16]) :
    ∃ p C, (p=9 ∨ p=18) ∧ L=p::p::C ∧ bounded C ∧
      phase32AfterSecond (p::C) p (p/10)=(18::T)++[16] ∧
      phase32AfterSecond C p (p/10)=T++[16] := by
  cases L with
  | nil =>
    have hbad : ([] : List Nat)=(18::T)++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    have hlen := congrArg List.length hbad
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  | cons p A =>
    have hp : p≤18 := hL p List.mem_cons_self
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem p hx)
    have hrA : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hhead : (p+i)%10+(u+(p+exitCarry A.reverse 0)/10)%10=10 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hmap
    have hfirst := nine_following32_ten_source u i p (exitCarry A.reverse 0)
      hui hp hrA hhead
    have hpset : p=9 ∨ p=18 :=
      hfirst.1.elim (fun hh => Or.inl hh.1) Or.inr
    have hcut : phase32AfterSecond A p (p/10)=(18::T)++[16] := by
      have hh := hmap
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hfirst.2] using (List.cons.inj hh).2
    obtain ⟨C,hAword,hC,hCutC⟩ :=
      phase32_eighteen_complete_peel p A T hpset hA hcut
    exact ⟨p,C,hpset,by simpa only [hAword],hC,
      by simpa only [hAword] using hcut,hCutC⟩

theorem phase32_normal_nine_following_upper
    (L C : List Nat) (u i b : Nat) (hL : bounded L) (hi : i≤1)
    (hstate : (u+exitCarry L.reverse 0)%10+i=9+exitCarry L.reverse 0)
    (hmap : phase32AfterSecond L u i=(9::b::C)++[16]) :
    b≤10 := by
  cases L with
  | nil =>
    have hbad : ([] : List Nat)=(b::C)++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    have hlen := congrArg List.length hbad
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  | cons a A =>
    have ha : a≤18 := hL a List.mem_cons_self
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hstate' :
        (u+(a+exitCarry A.reverse 0)/10)%10+i=
          9+(a+exitCarry A.reverse 0)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hstate
    have hhead : (a+i)%10+(u+(a+exitCarry A.reverse 0)/10)%10=9 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hmap
    have hNext := nine_following32_normal_cell a i (exitCarry A.reverse 0)
      ((u+(a+exitCarry A.reverse 0)/10)%10) 9 9 ha hi hr hstate'
      hhead (by decide) (by decide)
    have htail : phase32AfterSecond A a ((a+i)/10)=(b::C)++[16] := by
      have hh := hmap
      rw [phase32_after_second_cons] at hh
      exact (List.cons.inj hh).2
    cases A with
    | nil =>
      have hLast := congrArg (fun W : List Nat => W.headD 0) htail
      simp only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons,Nat.add_zero] at hLast
      simp only [List.reverse_nil,exitCarry,Nat.add_zero,Nat.sub_self,
        Nat.zero_add] at hNext
      omega
    | cons x A =>
      have hFirst : (x+(a+i)/10)%10+
          (a+exitCarry (x::A).reverse 0)%10=b := by
        simpa only [phase32AfterSecond,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using
          congrArg (fun W : List Nat => W.headD 0) htail
      have hDigit : (x+(a+i)/10)%10<10 := Nat.mod_lt _ (by decide)
      simp only [Nat.sub_self,Nat.zero_add] at hNext
      omega

theorem phase32_ten_eighteen_nine_following_upper
    (L C : List Nat) (u i b : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::18::9::b::C)++[16]) :
    phase32AfterSecond L u i=(10::18::9::b::C)++[16] ∧ b≤10 := by
  refine ⟨hmap,?_⟩
  obtain ⟨p,A,hp,hLword,hA,hFirst,hCut⟩ :=
    phase32_ten_eighteen_complete_cut L (9::b::C) u i hL hui hmap
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  rcases hp with hp9 | hp18
  · have hhead : (9:Nat)+(9+(9+exitCarry A.reverse 0)/10)%10=18 := by
      simpa only [hp9,phase32_after_second_cons,List.cons_append,
        List.headD_cons,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] using
          congrArg (fun W : List Nat => W.headD 0) hFirst
    have hzero := nine_following32_nine_eighteen (exitCarry A.reverse 0) hr hhead
    have hstate : (9+exitCarry A.reverse 0)%10+0=
        9+exitCarry A.reverse 0 := by
      simp only [hzero,Nat.reduceAdd,Nat.reduceMod]
    have hcut : phase32AfterSecond A 9 0=(9::b::C)++[16] := by
      simpa only [hp9,Nat.reduceDiv] using hCut
    exact phase32_normal_nine_following_upper A C 9 0 b hA (by decide) hstate hcut
  · have hstate : (18+exitCarry A.reverse 0)%10+1=
        9+exitCarry A.reverse 0 := by
      have hbits : exitCarry A.reverse 0=0 ∨ exitCarry A.reverse 0=1 := by omega
      rcases hbits with hzero | hone
      · simp only [hzero,Nat.reduceAdd,Nat.reduceMod]
      · simp only [hone,Nat.reduceAdd,Nat.reduceMod]
    have hcut : phase32AfterSecond A 18 1=(9::b::C)++[16] := by
      simpa only [hp18,Nat.reduceDiv] using hCut
    exact phase32_normal_nine_following_upper A C 18 1 b hA (by decide) hstate hcut

#print axioms phase32_ten_eighteen_complete_cut
#print axioms phase32_normal_nine_following_upper
#print axioms phase32_ten_eighteen_nine_following_upper

end PhaseThirtyTwoTenEighteenNineUpper
end UniformCapLeftTailDynamics
