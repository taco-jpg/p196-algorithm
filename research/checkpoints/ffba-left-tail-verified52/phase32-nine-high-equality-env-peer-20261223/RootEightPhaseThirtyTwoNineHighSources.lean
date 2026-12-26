import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoNineSources

/-! The actual phase30 output15 bounds its same remaining suffix below.
On the head8 branch this removes only the source-head3 row from the
complete phase32 terminal16 pullback. All original words and ports remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting Agent2Exterior
open PhaseThirtyThreeTwelveEarlierSources PhaseThirtyThreeTwelveEarlierHighSecond
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeSecondNineSources
open PhaseThirtyTwoNineSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoNineHighSources

private theorem padded_tail_head_lower
    (N : List Nat) (l p : Nat) (hp : 6≤p) :
    6≤(List.zipWith (·+·) (digits N l++[2+exitCarry N l])
      (p::(digits N.reverse 0).reverse)).headD 0 := by
  cases N with
  | nil =>
    change 6≤2+l+p
    omega
  | cons g W =>
    change 6≤(g+l)%10+p
    omega

/-- The SAME complete phase30 residual output15 forces a lower bound
on its remaining S. The low inlet remains literally u/10. -/
theorem phase30_eight_seventeen_fifteen_tail_lower
    (L S : List Nat) (u : Nat) (hL : bounded L)
    (hu : u=8 ∨ u=17) (hmap : phase30AfterSecond L u=15::S) :
    6≤S.headD 0 := by
  cases L with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    rcases hu with rfl|rfl <;> change (10:Nat)=15 at hh <;> omega
  | cons f M =>
    have hf : f≤18 := hL f List.mem_cons_self
    have hM : bounded M := by
      intro x hx
      exact hL x (List.mem_cons_of_mem f hx)
    let r := exitCarry M.reverse 0
    have hr : r≤1 := exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
    let q := (f+r)/10
    have hq1 : q≤1 := by dsimp [q]; omega
    have hq : exitCarry (f::M).reverse 0=q := by
      simp only [List.reverse_cons,exit_append,exitCarry,q,r]
    have hcell : (f+u/10)%10+(u+q)%10=15 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [phase30AfterSecond,hq,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using hh
    have hpre : f=7 ∨ f=16 := by
      apply ffba_head8_phase30_digit_preimage f r 7 hf hr (by decide)
      rcases hu with hu8|hu17
      · have hpad : (8+q)%10=8+q := Nat.mod_eq_of_lt (by omega)
        have hh := hcell
        rw [hu8] at hh
        simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hh
        apply Or.inl
        change q+f%10=7
        omega
      · have hpad : (17+q)%10=7+q := by omega
        have hh := hcell
        rw [hu17] at hh
        simp only [Nat.reduceDiv,hpad] at hh
        apply Or.inr
        change q+(f+1)%10=7+1
        omega
    have hhigh : 6≤(f+r)%10 := by
      rcases hpre with hf7|hf16
      · rw [hf7]
        omega
      · rw [hf16]
        omega
    let V := List.zipWith (·+·)
      (digits M ((f+u/10)/10)++[2+exitCarry M ((f+u/10)/10)])
      (((f+r)%10)::(digits M.reverse 0).reverse)
    have hhi := ffba_twelve_nine_nine_reverse_digits_cons f M 0
    have hfactor : phase30AfterSecond (f::M) u=
        ((f+u/10)%10+(u+q)%10)::V := by
      simp only [phase30AfterSecond,hq,hhi,digits,exitCarry,V,r,
        List.cons_append,List.zipWith_cons_cons]
    have hV : V=S := by
      have hh := hfactor.symm.trans hmap
      rw [hcell] at hh
      exact (List.cons.inj hh).2
    rw [←hV]
    exact padded_tail_head_lower M ((f+u/10)/10) ((f+r)%10) hhigh

/-- Retain the whole four-row supplier and specialize its actual
head8 predecessor using the complete SAME-L phase30 equation. -/
theorem phase30_phase32_nine_high_source
    (L S M A : List Nat) (u : Nat)
    (hL : bounded L) (hu : u=8 ∨ u=17)
    (hmap30 : phase30AfterSecond L u=15::S)
    (hS : bounded S) (hSne : S≠[]) (hM : bounded M)
    (hSf : exitCarry S 1=0) (hSr : exitCarry S.reverse 0=0)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned S 1 0)
    (hmap32 : phase32AfterSecond M 10 1=(9::A)++[16]) :
    NineEarlierSources 1 S M A ∧
      ∃ T R, S=8::T ∧ M=17::R ∧ bounded T ∧ bounded R ∧
        exitCarry T.reverse 0=0 ∧ exitCarry T 0=0 ∧
        R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
        phase32AfterSecond R 17 1=A++[16] ∧ R.length=A.length := by
  have hlower := phase30_eight_seventeen_fifteen_tail_lower L S u hL hu hmap30
  have hsource := phase32_nine_actual_source 1 S M A (by decide)
    hS hSne hM hSf hSr hMword hmap32
  have hkeep := hsource
  obtain ⟨x,T,w,R,hSform,hMform,hT,hR,hdiv,hRword,hTf,hrows,htail,hlen⟩ :=
    hsource
  have hx6 : 6≤x := by
    simpa only [hSform,List.headD_cons] using hlower
  have hrow : x=8 ∧ exitCarry T.reverse 0=0 ∧ w=17 := by
    rcases hrows with
      ⟨hs0,_,_,_⟩|⟨_,hx3,_,_⟩|⟨hs0,_,_,_⟩|⟨_,hx8,hd0,hw17⟩
    · omega
    · omega
    · omega
    · exact ⟨hx8,hd0,hw17⟩
  refine ⟨hkeep,T,R,?_,?_,hT,hR,hrow.2.1,hTf,hRword,?_,hlen⟩
  · simpa only [hrow.1] using hSform
  · simpa only [hrow.2.2] using hMform
  · simpa only [hrow.2.2,Nat.reduceAdd,Nat.reduceDiv] using htail

/-- The complete accepted earlier trace is preserved. All phase31,
phase32 and phase33 suffixes are the SAME physical words; no new carry
or phase30 realization is selected independently. -/
theorem returning_phase12_two_head8_second9_third9_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h8 : (Q 31).headD 0=8)
    (h9 : (Q 33).tail.headD 0=9)
    (hthird9 : (Q 33).tail.tail.headD 0=9) :
    SecondNineCompleteTrace Q ∧
      ∃ T R A,
        Q 31=8::15::8::T ∧ Q 32=17::10::17::R ∧ Q 33=12::9::9::A ∧
        NineEarlierSources 1 (8::T) (17::R) A ∧
        bounded T ∧ bounded R ∧
        exitCarry T.reverse 0=0 ∧ exitCarry T 0=0 ∧
        R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
        phase32AfterSecond R 17 1=A++[16] ∧ R.length=A.length ∧
        (alternatingSum (9::A)+8*paritySign (9::A).length)%11=1 := by
  have hwhole := returning_phase12_two_second9_joined_words Q h P hrow12 h9
  have hkeep := hwhole
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,hcomplete,hjoined⟩ := hwhole
  have hs1 : s=1 := by omega
  rcases hs1 with rfl
  obtain ⟨v,Y,u,L,K,x,S,M,h29,hY,h30,hL,hLword,h31joined,hearlier,hlen,
    hmap30,h33joined,hK,hKne,hKr,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hx,hSr,hMr,hwdiv,hmap32,hlenS,hlenM⟩ := hjoined
  have hx15 : x=15 := by
    simpa only [Nat.mul_one,Nat.reduceAdd] using hx
  have hu : u=8 ∨ u=17 := by
    rcases hearlier with ⟨_,_,hu8⟩|⟨_,_,hu17⟩
    · exact Or.inl (by simpa only [Nat.mul_one,Nat.reduceAdd] using hu8)
    · exact Or.inr (by simpa only [Nat.mul_one,Nat.reduceAdd] using hu17)
  have hmap15 : phase30AfterSecond L u=15::S := by
    simpa only [hx15] using hmap30
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons k A =>
    have hk9 : k=9 := by
      simpa only [h33joined,List.tail_cons,List.headD_cons] using hthird9
    subst k
    obtain ⟨hsource,T,R,hS8,hM17,hT,hR,hTr,hTf,hRword,htail,hlenR⟩ :=
      phase30_phase32_nine_high_source L S M A u hL hu hmap15
        hS hSne hM hSf hSr hMword hmap32
    have hcharge := phase32_ten_complete_charge M (9::A) hM hmap32
    refine ⟨hkeep,T,R,A,?_,?_,h33joined,?_,hT,hR,hTr,hTf,hRword,
      htail,hlenR,hcharge⟩
    · simpa only [hx15,hS8,Nat.mul_one,Nat.reduceAdd] using h31joined
    · simpa only [hM17,Nat.mul_one,Nat.reduceAdd] using h32
    · simpa only [hS8,hM17] using hsource

#print axioms phase30_eight_seventeen_fifteen_tail_lower
#print axioms phase30_phase32_nine_high_source
#print axioms returning_phase12_two_head8_second9_third9_sources
end PhaseThirtyTwoNineHighSources
end UniformCapLeftTailDynamics
