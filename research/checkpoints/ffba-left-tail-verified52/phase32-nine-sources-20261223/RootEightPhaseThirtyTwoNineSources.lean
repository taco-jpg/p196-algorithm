import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineSources
import P196.UniformCapAccounting.Charge

/-! The same phase32 input10/inlet1 word must reach the complete terminal16.
The charge statement specializes the accepted window theorem. The head
pullback keeps the actual aligned predecessor and the entire residual word.
The two earlier local J0 controls are rejected only at this missing map. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting Agent2Exterior
open PhaseThirtyThreeTwelvePreimage PhaseThirtyThreeSecondNineSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoNineSources

private theorem phase32_ten_window_charge
    (M : List Nat) (hM : bounded M) :
    alternatingSum (phase32AfterSecond M 10 1)%11=
      (1+8*paritySign M.length)%11 := by
  have hq : exitCarry M.reverse 0≤1 :=
    exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
  have hpad : (10+exitCarry M.reverse 0)%10=exitCarry M.reverse 0 := by
    omega
  have hword : phase32AfterSecond M 10 1=
      window M 1 0 [8+exitCarry M 1] [exitCarry M.reverse 0] [] := by
    simp only [phase32AfterSecond,window,hpad,
      List.singleton_append,List.append_nil]
  have hc := window_charge M [8+exitCarry M 1]
    [exitCarry M.reverse 0] [] 1 0 (by decide)
  rw [←hword] at hc
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,
    alternatingSum,Int.sub_zero,Int.mul_zero,Int.add_zero,Int.natCast_add] at hc
  have hp1 : paritySign 1=(-1:Int) := rfl
  rcases paritySign_cases M.length with hp|hp <;>
    simp only [hp1,hp,Int.zero_mul,Int.one_mul,Int.neg_mul,Int.mul_neg,
      Int.neg_neg,Int.mul_one,Int.add_zero,Int.mul_zero] at hc ⊢ <;> omega

/-- The actual complete terminal16 is retained. No value of a free carry
or width bound is used; the generic charge theorem is reused unchanged. -/
theorem phase32_ten_complete_charge
    (M K : List Nat) (hM : bounded M)
    (hmap : phase32AfterSecond M 10 1=K++[16]) :
    (alternatingSum K+8*paritySign K.length)%11=1 := by
  have hlen : M.length=K.length := by
    have hh := congrArg List.length hmap
    simp [phase32AfterSecond,digits_length] at hh
    omega
  have hc := phase32_ten_window_charge M hM
  rw [hmap,alternatingSum_append,hlen] at hc
  simp only [alternatingSum,Int.sub_zero] at hc
  rcases paritySign_cases K.length with hp|hp <;> rw [hp] at hc ⊢ <;> omega

abbrev NineSourceRows (s x d u : Nat) : Prop :=
  (s=0 ∧ x=4 ∧ d=0 ∧ u=8) ∨
  (s=1 ∧ x=3 ∧ d=1 ∧ u=8) ∨
  (s=0 ∧ x=8 ∧ d=1 ∧ u=17) ∨
  (s=1 ∧ x=8 ∧ d=0 ∧ u=17)

abbrev NineEarlierSources (s : Nat) (S M A : List Nat) : Prop :=
  ∃ x T u R,
    S=x::T ∧ M=u::R ∧ bounded T ∧ bounded R ∧
    (x+s)/10=0 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
    exitCarry T 0=0 ∧ NineSourceRows s x (exitCarry T.reverse 0) u ∧
    phase32AfterSecond R u ((u+1)/10)=A++[16] ∧
    R.length=A.length

private theorem aligned_eight_seventeen_rows
    (s x d u : Nat) (hs : s≤1) (hx : x≤18) (hd : d≤1)
    (hsource : (x+d)/10=0)
    (hu : u=(x+s)%10+(x+d)%10)
    (hucases : u=8 ∨ u=17) :
    (x+s)/10=0 ∧ NineSourceRows s x d u := by
  have hxd : x+d<10 := by omega
  have hx9 : x≤9 := by omega
  have hxs : x+s<10 := by
    by_cases hh : x+s<10
    · exact hh
    · have hx9' : x=9 := by omega
      have hs1 : s=1 := by omega
      have hd0 : d=0 := by omega
      have hu9 : u=9 := by
        simpa only [hx9',hs1,hd0,Nat.reduceAdd,Nat.reduceMod] using hu
      rcases hucases with hu8|hu17 <;> omega
  have hmod0 : (x+s)%10=x+s := Nat.mod_eq_of_lt hxs
  have hmod1 : (x+d)%10=x+d := Nat.mod_eq_of_lt hxd
  rw [hmod0,hmod1] at hu
  refine ⟨Nat.div_eq_of_lt hxs,?_⟩
  change (s=0 ∧ x=4 ∧ d=0 ∧ u=8) ∨
    (s=1 ∧ x=3 ∧ d=1 ∧ u=8) ∨
    (s=0 ∧ x=8 ∧ d=1 ∧ u=17) ∨
    (s=1 ∧ x=8 ∧ d=0 ∧ u=17)
  rcases hucases with hu8|hu17 <;> omega

private theorem phase32_after_cons (u : Nat) (R : List Nat) :
    phase32AfterSecond (u::R) 10 1=
      ((u+1)%10+(10+exitCarry (u::R).reverse 0)%10)::
        phase32AfterSecond R u ((u+1)/10) := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons u R 0
  unfold phase32AfterSecond
  rw [hh]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons]

/-- The four rows come from the SAME actual S, M and output9::A.
The true lower quotient is zero, while the retained next phase32 inlet
is literally (u+1)/10. Both short words and terminal16 remain covered. -/
theorem phase32_nine_actual_source
    (s : Nat) (S M A : List Nat)
    (hs : s≤1) (hS : bounded S) (hSne : S≠[]) (hM : bounded M)
    (hSf : exitCarry S s=0) (hSr : exitCarry S.reverse 0=0)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned S s 0)
    (hmap : phase32AfterSecond M 10 1=(9::A)++[16]) :
    NineEarlierSources s S M A := by
  cases S with
  | nil => exact False.elim (hSne rfl)
  | cons x T =>
    have hx : x≤18 := hS x (by simp)
    have hT : bounded T := by
      intro y hy
      exact hS y (List.mem_cons_of_mem x hy)
    let d := exitCarry T.reverse 0
    have hd : d≤1 := exit_bound T.reverse 0 (by decide)
      (fun y hy => hT y (List.mem_reverse.mp hy))
    have hsource : (x+d)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,d] using hSr
    let u := (x+s)%10+(x+d)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T ((x+s)/10) 0
    have hMform : M=u::R := by
      simpa only [aligned_cons,u,R,d] using hMword
    have hu18 : u≤18 := by
      apply hM u
      rw [hMform]
      exact List.mem_cons_self
    have hR : bounded R := by
      intro y hy
      apply hM y
      rw [hMform]
      exact List.mem_cons_of_mem u hy
    let r := exitCarry R.reverse 0
    have hr : r≤1 := exit_bound R.reverse 0 (by decide)
      (fun y hy => hR y (List.mem_reverse.mp hy))
    have hMp : exitCarry (u::R).reverse 0=(u+r)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,r]
    have hwhole := hmap
    rw [hMform,phase32_after_cons] at hwhole
    change _::_=9::(A++[16]) at hwhole
    have hcell := (List.cons.inj hwhole).1
    have htail := (List.cons.inj hwhole).2
    have hq : (u+r)/10≤1 := by omega
    have hpad : (10+(u+r)/10)%10=(u+r)/10 := by omega
    rw [hMp,hpad] at hcell
    have hucases : u=8 ∨ u=17 :=
      phase30_digit_preimage u r 8 hu18 hr (by decide)
        (Or.inr (by omega))
    have hscalar := aligned_eight_seventeen_rows s x d u
      hs hx hd hsource rfl hucases
    refine ⟨x,T,u,R,rfl,hMform,hT,hR,hscalar.1,?_,?_,hscalar.2,htail,?_⟩
    · dsimp only [R]
      rw [hscalar.1]
    · simpa only [exitCarry,hscalar.1] using hSf
    · have hh := congrArg List.length htail
      simp [phase32AfterSecond,digits_length] at hh
      omega

/-- Preserve the full accepted earlier trace and expose its actual
phase31 source, phase32 aligned word, and SAME phase33 K=9::A. -/
theorem returning_phase12_two_second9_third9_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hthird9 : (Q 33).tail.tail.headD 0=9) :
    SecondNineCompleteTrace Q ∧
      ∃ s S M A, s≤1 ∧
        Q 31=(4+4*s)::(5+10*s)::S ∧
        Q 32=(8+9*s)::10::M ∧ Q 33=12::9::9::A ∧
        NineEarlierSources s S M A ∧
        (alternatingSum (9::A)+8*paritySign (9::A).length)%11=1 := by
  have hwhole := returning_phase12_two_second9_joined_words Q h P hrow12 h9
  have hkeep := hwhole
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,hcomplete,hjoined⟩ := hwhole
  obtain ⟨v,Y,u,L,K,x,S,M,h29,hY,h30,hL,hLword,h31joined,hearlier,hlen,
    hmap30,h33joined,hK,hKne,hKr,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hx,hSr,hMr,hwdiv,hmap32,hlenS,hlenM⟩ := hjoined
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons k A =>
    have hk9 : k=9 := by
      simpa only [h33joined,List.tail_cons,List.headD_cons] using hthird9
    subst k
    have hraw := phase32_nine_actual_source s S M A
      hs hS hSne hM hSf hSr hMword hmap32
    have hcharge := phase32_ten_complete_charge M (9::A) hM hmap32
    refine ⟨hkeep,s,S,M,A,hs,?_,h32,h33joined,hraw,hcharge⟩
    simpa only [hx] using h31joined

/-- The small local phase34/36 control cannot supply the missing
complete phase32 terminal16 map, even before requiring an aligned source. -/
theorem phase32_small_zero_control_impossible
    (M : List Nat) (hM : bounded M)
    (hmap : phase32AfterSecond M 10 1=[9,12,16,16]++[16]) : False := by
  have hc := phase32_ten_complete_charge M [9,12,16,16] hM hmap
  have hbad : ¬ ((alternatingSum [9,12,16,16]+
      8*paritySign ([9,12,16,16] : List Nat).length)%11=1) := by decide
  exact hbad hc

/-- Even the stronger local control satisfying the full phase37--40
terminal predicate fails this earlier SAME-K compatibility condition. -/
theorem phase32_terminal_zero_control_impossible
    (M : List Nat) (hM : bounded M)
    (hmap : phase32AfterSecond M 10 1=[9,12,11,16,16]++[16]) : False := by
  have hc := phase32_ten_complete_charge M [9,12,11,16,16] hM hmap
  have hbad : ¬ ((alternatingSum [9,12,11,16,16]+
      8*paritySign ([9,12,11,16,16] : List Nat).length)%11=1) := by decide
  exact hbad hc

#print axioms phase32_ten_complete_charge
#print axioms phase32_nine_actual_source
#print axioms returning_phase12_two_second9_third9_sources
#print axioms phase32_small_zero_control_impossible
#print axioms phase32_terminal_zero_control_impossible
end PhaseThirtyTwoNineSources
end UniformCapLeftTailDynamics
