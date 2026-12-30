import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourceEqualHeadExclusion

/-! The two complete base6 maps left by the original head7/s1 cut
cannot have the retained zero source endpoints. The existing equal-head
supplier is used unchanged; every source/image inlet and literal target
border remains explicit. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open LowOneZeroSourceEqualHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SevenPositiveTwoMapExclusion

theorem low_one_six_two_zero_maps_impossible
    (U V L : List Nat)
    (hU : bounded U) (hV : bounded V) (hL : bounded L)
    (hUImage : bounded (aligned U 1 1))
    (hVImage : bounded (aligned V 1 0))
    (hUReverse : exitCarry U.reverse 1=0)
    (hVReverse : exitCarry V.reverse 0=0)
    (hLReverse : exitCarry L.reverse 1=0)
    (hFirst : paddedScan (aligned U 1 1) 0 0
      (6+exitCarry (aligned U 1 1).reverse 0) 2=V++[4])
    (hSecond : paddedScan (aligned V 1 0) 0 0
      (6+exitCarry (aligned V 1 0).reverse 0) 8=L++[16]) : False := by
  have hUNe : U≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hUReverse
    omega
  have hVNe : V≠[] := by
    intro hn
    have hh := congrArg List.length hFirst
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hh
    have hLength : U.length=0 := by omega
    exact hUNe (List.length_eq_zero_iff.mp hLength)
  have hLNe : L≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hLReverse
    omega
  obtain ⟨x,A,hUWord⟩ : ∃ x A, U=x::A := by
    cases U with
    | nil => exact False.elim (hUNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨v,D,hVWord⟩ : ∃ v D, V=v::D := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons v D => exact ⟨v,D,rfl⟩
  obtain ⟨l,F,hLWord⟩ : ∃ l F, L=l::F := by
    cases L with
    | nil => exact False.elim (hLNe rfl)
    | cons l F => exact ⟨l,F,rfl⟩
  have hvLower : 6≤v := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hFirst
    rw [hUWord,aligned_cons,padded_scan_cons] at hh
    simp only [hVWord,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    omega
  have hvNotSix : v≠6 := by
    intro hvSix
    have hMap : paddedScan (aligned U 1 1) 0 0
        (6+exitCarry (aligned U 1 1).reverse 0) 2=6::(D++[4]) := by
      simpa only [hVWord,hvSix,List.cons_append] using hFirst
    exact low_one_zero_source_equal_head_impossible U (D++[4]) 1 0 6 2
      (by decide) (by decide) (by decide) hU hUImage hUReverse hMap
  have hvSeven : 7≤v := by omega
  have hD : bounded D := fun a ha => hV a
    (by rw [hVWord]; exact List.mem_cons_of_mem v ha)
  have hF : bounded F := fun a ha => hL a
    (by rw [hLWord]; exact List.mem_cons_of_mem l ha)
  let s := exitCarry D.reverse 0
  have hs : s≤1 := exit_bound D.reverse 0 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  have hVSource : (v+s)/10=0 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,s] using hVReverse
  have hvNine : v≤9 := by omega
  let r := exitCarry F.reverse 1
  have hr : r≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hLSource : (l+r)/10=0 := by
    simpa only [hLWord,List.reverse_cons,exit_append,exitCarry,r] using hLReverse
  have hlNine : l≤9 := by omega
  let g := (v+1)%10+(v+s)%10
  let G := aligned D ((v+1)/10) 0
  have hVAlign : aligned V 1 0=g::G := by
    simp only [hVWord,aligned_cons,g,G,s]
  have hG : bounded G := fun a ha => hVImage a
    (by rw [hVAlign]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hCell : g%10+(6+(g+u)/10)=l := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hSecond
    rw [hVAlign,padded_scan_cons] at hh
    simpa only [hVAlign,hLWord,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,u,Nat.add_zero] using hh
  have hCases : v=7 ∨ v=8 ∨ v=9 := by omega
  rcases hCases with hv|hv|hv
  · dsimp only [g] at hCell
    omega
  · dsimp only [g] at hCell
    omega
  · dsimp only [g] at hCell
    omega

#print axioms low_one_six_two_zero_maps_impossible
end B537SevenPositiveTwoMapExclusion
end UniformCapLeftTailDynamics
