import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete phase50 preimage on the original surviving phase49 head8 row.
The same source word and literal terminal16 remain in every branch.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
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
  all_goals (first | decide | omega)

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


private theorem first_five_scalar (s r q g : Nat)
    (hs : s≤18) (hr : r≤1) (hq : q≤1)
    (hPort : (s+r)/10=1)
    (hg : g=(s+1)%10+(s+r)%10)
    (hCell : g%10+(5+(g+q)/10)=5) :
    s=9 ∧ r=1 ∧ g=0 := by
  have hsCases : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨
      s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hsCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hg
  all_goals
    subst g
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hCell
  all_goals (first | decide | omega)

private theorem state_zero_phase50_large_second_impossible
    (W Y : List Nat) (v : Nat) (hv : 2≤v)
    (hW : bounded W) (hI : bounded (aligned W 1 0))
    (hReverse : exitCarry W.reverse 0=1)
    (hState : Terminal16State (W++[4,10]) 0)
    (hMap : paddedScan (aligned W 1 0) 0 0
      (exitCarry (aligned W 1 0).reverse 0) 8=(v::Y)++[16]) : False := by
  have hWne : W≠[] := by
    intro he
    have hz : (0:Nat)=1 := by
      simpa only [he,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨w,A,hWord⟩ := List.exists_cons_of_ne_nil hWne
  have hA : bounded A := fun x hx => hW x
    (by rw [hWord]; exact List.mem_cons_of_mem w hx)
  have hAr : exitCarry A.reverse 0≤1 :=
    exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hHead := terminal16_head_bounds ((w::A)++[4,10]) 0
    (by simpa only [hWord] using hState)
  have hwTen : w≤10 := by
    simpa only [List.cons_append,List.headD_cons,Nat.zero_add] using hHead.2
  have hPort : (w+exitCarry A.reverse 0)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hReverse
  have hwCases : w=9 ∨ w=10 := by omega
  have hImageSmall : ∃ g K, g≤1 ∧ aligned W 1 0=g::K := by
    rcases hwCases with hw9|hw10
    · have ha : exitCarry A.reverse 0=1 := by omega
      refine ⟨0,aligned A 1 0,by decide,?_⟩
      simp only [hWord,hw9,aligned_cons,ha,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv]
    · have ha : exitCarry A.reverse 0=0 := by
        by_cases hn : exitCarry A.reverse 0=0
        · exact hn
        · have ha1 : exitCarry A.reverse 0=1 := by omega
          have hSuffix : exitCarry (A++[4,10]).reverse 1=1 := by
            simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
              List.nil_append,List.cons_append,exit_append,exitCarry,
              Nat.reduceAdd,Nat.reduceDiv,ha1]
          have hBound : bounded (A++[4,10]) := by
            intro x hx
            rcases List.mem_append.mp hx with hx|hx
            · exact hA x hx
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
              rcases hx with rfl|rfl <;> decide
          exact False.elim (terminal16_excess_reverse_impossible (A++[4,10]) 0
            (by simpa only [hWord,hw10,List.cons_append,Nat.zero_add] using hState)
            hBound hSuffix)
      refine ⟨1,aligned A 1 0,by decide,?_⟩
      simp only [hWord,hw10,aligned_cons,ha,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv]
  obtain ⟨g,K,hg,hImage⟩ := hImageSmall
  have hK : bounded K := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  have hKr : exitCarry K.reverse 0≤1 :=
    exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hRear : exitCarry (aligned W 1 0).reverse 0=0 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (g+exitCarry K.reverse 0)/10=0
    omega
  have hCut := hMap
  rw [hRear,hImage,padded_scan_cons] at hCut
  have hMod : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hCell : g=v := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hMod] using hh
  omega

private theorem state_nine_phase50_five_large_impossible
    (S Y : List Nat) (v : Nat) (hv : 2≤v)
    (hS : bounded S) (hI : bounded (aligned S 1 0))
    (hReverse : exitCarry S.reverse 0=1)
    (hState : Terminal16State (S++[4,10]) 9)
    (hMap : paddedScan (aligned S 1 0) 0 0
      (5+exitCarry (aligned S 1 0).reverse 0) 8=(5::v::Y)++[16]) : False := by
  have hSne : S≠[] := by
    intro he
    have hz : (0:Nat)=1 := by
      simpa only [he,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨s,W,hWord⟩ := List.exists_cons_of_ne_nil hSne
  have hs : s≤18 := hS s (by rw [hWord]; exact List.mem_cons_self)
  have hW : bounded W := fun x hx => hS x
    (by rw [hWord]; exact List.mem_cons_of_mem s hx)
  let r := exitCarry W.reverse 0
  have hr : r≤1 := exit_bound W.reverse 0 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have hPort : (s+r)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  let g := (s+1)%10+(s+r)%10
  let K := aligned W ((s+1)/10) 0
  have hImage : aligned S 1 0=g::K := by
    rw [hWord,aligned_cons] <;> rfl
  have hK : bounded K := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hRear : exitCarry (g::K).reverse 0=(g+q)/10 := by
    rw [List.reverse_cons,exit_append] <;> rfl
  have hCut := hMap
  rw [hImage,padded_scan_cons] at hCut
  have hCell : g%10+(5+(g+q)/10)=5 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hRear] using hh
  obtain ⟨hs9,hr1,hg0⟩ := first_five_scalar s r q g hs hr hq hPort rfl hCell
  have hKI : K=aligned W 1 0 := by
    simp only [K,hs9,Nat.reduceAdd,Nat.reduceDiv]
  have hStateW : Terminal16State (W++[4,10]) 0 := by
    have hh := terminal16_normal_step (W++[4,10]) 9 9
      (by simpa only [hWord,hs9,List.cons_append] using hState)
      (by decide) (by decide)
    exact hh
  have hRest : paddedScan K (g/10) 0 ((g+q)%10) 8=(v::Y)++[16] := by
    have hh := congrArg (fun L : List Nat => L.tail) hCut
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero] using hh
  have hMod : q%10=q := Nat.mod_eq_of_lt (by omega)
  have hRest0 : paddedScan K 0 0 q 8=(v::Y)++[16] := by
    simpa only [hg0,Nat.zero_add,Nat.reduceDiv,hMod] using hRest
  exact state_zero_phase50_large_second_impossible W Y v hv hW
    (by simpa only [hKI] using hK) hr1 hStateW
    (by simpa only [q,hKI] using hRest0)

theorem phase50_original_state_c9_large_second_impossible
    (R Y : List Nat) (v : Nat) (hv : 2≤v)
    (hR : bounded R)
    (hI : bounded (aligned (8::R) 0 0))
    (hReverse : exitCarry R.reverse 0=1)
    (hState : Terminal16State ((7::8::R)++[4,10]) 2)
    (hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::5::v::Y)++[16]) : False := by
  have hFive : Terminal16State ((8::R)++[4,10]) 5 := by
    have hh := terminal16_normal_step ((8::R)++[4,10]) 2 7
      (by simpa only [List.cons_append] using hState)
      (by decide) (by decide)
    exact hh
  have hThree : Terminal16State (R++[4,10]) 3 := by
    have hh := terminal16_normal_step (R++[4,10]) 5 8
      (by simpa only [List.cons_append] using hFive)
      (by decide) (by decide)
    exact hh
  obtain ⟨S,hS,hSI,hCases⟩ :=
    phase50_head_eight_fourteen_thirteen_preimage R (5::v::Y)
      hR hI hReverse hMap
  rcases hCases with ⟨hWord,hSr,hRest⟩|⟨hWord,hSr,hRest⟩
  · have hNine : Terminal16State (S++[4,10]) 9 := by
      have hh := terminal16_normal_step (S++[4,10]) 3 12
        (by simpa only [hWord,List.cons_append] using hThree)
        (by decide) (by decide)
      exact hh
    exact state_nine_phase50_five_large_impossible S Y v hv hS hSI hSr hNine hRest
  · have hh := terminal16_head_bounds ((17::S)++[4,10]) 3
      (by simpa only [hWord] using hThree)
    have hz : (17:Nat)≤13 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh.2
    omega

theorem phase50_original_state_c9_first_impossible
    (R Y : List Nat)
    (hR : bounded R)
    (hI : bounded (aligned (8::R) 0 0))
    (hReverse : exitCarry R.reverse 0=1)
    (hState : Terminal16State ((7::8::R)++[4,10]) 2)
    (hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::5::8::Y)++[16]) : False := by
  exact phase50_original_state_c9_large_second_impossible R Y 8 (by decide)
    hR hI hReverse hState hMap

#print axioms phase50_head_eight_fourteen_thirteen_preimage
#print axioms phase50_original_state_c9_first_impossible
#print axioms phase50_original_state_c9_large_second_impossible
end PhaseFiftyFourteenThirteenPreimage
end UniformCapLeftTailDynamics
