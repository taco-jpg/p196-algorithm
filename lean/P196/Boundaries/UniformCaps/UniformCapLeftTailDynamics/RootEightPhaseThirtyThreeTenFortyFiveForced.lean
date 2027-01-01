import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFortyHeads
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete

/-! The complete phase45 consumed head selects one of the five actual
phase40 states in the phase33 head10 branch. Every prior whole word stays. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTenFollowing PhaseThirtyThreeTenFortyHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThreeTenFortyFiveForced

theorem scalar_forty_to_fortyfive
    (x a b c d r s u v w : Nat)
    (hx1 : 1≤x) (hx5 : x≤5) (hd18 : d≤18)
    (hr : r≤1) (hs : s≤1) (hu : u≤1) (hv : v≤1) (hw : w≤1)
    (ha : a=(x+1)%10+(7+(x+r)/10))
    (hAr : (a+s)/10=1)
    (hb : b=(a+1)%10+(a+s)%10)
    (hc : c=b%10+(5+(b+u)/10))
    (hCr : (c+v)/10=0)
    (hd : d=c%10+(c+v)%10)
    (he : 8=(d+1)%10+(4+(d+w)/10)) :
    x=2 ∧ a=10 ∧ s=0 ∧ b=1 ∧ c=6 ∧ v=0 ∧ d=12 := by
  have hxm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  have hxq : (x+r)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha' : a=x+8 := by rw [hxm,hxq] at ha; omega
  have ham : (a+1)%10=a-9 := by omega
  have hasm : (a+s)%10=a+s-10 := by omega
  rw [ham,hasm] at hb
  have hb8 : b≤8 := by omega
  have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hbq : (b+u)/10=0 := Nat.div_eq_of_lt (by omega)
  have hc' : c=b+5 := by rw [hbm,hbq] at hc; omega
  have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
  have hcvm : (c+v)%10=c+v := Nat.mod_eq_of_lt (by omega)
  have hd' : d=2*c+v := by rw [hcm,hcvm] at hd; omega
  have hd10 : 10≤d := by omega
  have hdm : (d+1)%10=d-9 := by omega
  have hdq : (d+w)/10=1 := by omega
  have hd12 : d=12 := by rw [hdm,hdq] at he; omega
  have hcv : c=6 ∧ v=0 := by constructor <;> omega
  have hb1 : b=1 := by omega
  have has : a=10 ∧ s=0 := by constructor <;> omega
  exact ⟨by omega,has.1,has.2,hb1,hcv.1,hcv.2,hd12⟩

private theorem terminal_map_length
    (D Z : List Nat) (lo hi t p e : Nat)
    (hmap : List.zipWith (·+·) (digits D lo++[t+exitCarry D lo])
      ((p+exitCarry D.reverse hi)::(digits D.reverse hi).reverse)=Z++[e]) :
    D.length=Z.length := by
  have hh := congrArg List.length hmap
  simp [digits_length] at hh
  omega

private theorem nonempty_of_equal_length (A B : List Nat)
    (hA : A≠[]) (hlen : B.length=A.length) : B≠[] := by
  intro hz
  have hh : A.length=0 := by simpa only [hz,List.length_nil] using hlen.symm
  exact hA (List.length_eq_zero_iff.mp hh)

private theorem terminal_map_head
    (D Z : List Nat) (lo hi t p e : Nat) (hD : D≠[]) (hZ : Z≠[])
    (hmap : List.zipWith (·+·) (digits D lo++[t+exitCarry D lo])
      ((p+exitCarry D.reverse hi)::(digits D.reverse hi).reverse)=Z++[e]) :
    Z.headD 0=(D.headD 0+lo)%10+
      (p+(D.headD 0+exitCarry D.tail.reverse hi)/10) := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    cases Z with
    | nil => exact False.elim (hZ rfl)
    | cons z S =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hh.symm

private theorem actual_aligned_head
    (D Z : List Nat) (lo hi : Nat) (hD : D≠[])
    (hword : Z=N152CarrySeparation.NeutralRunInverse.aligned D lo hi) :
    Z.headD 0=(D.headD 0+lo)%10+
      (D.headD 0+exitCarry D.tail.reverse hi)%10 := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    rw [hword,aligned_cons]
    rfl

private theorem actual_reverse_head (D : List Nat) (hi : Nat) (hD : D≠[]) :
    exitCarry D.reverse hi=(D.headD 0+exitCarry D.tail.reverse hi)/10 := by
  cases D with
  | nil => exact False.elim (hD rfl)
  | cons a T =>
    simp only [List.headD_cons,List.tail_cons,List.reverse_cons,exit_append,exitCarry]

private theorem actual_tail_bound (D : List Nat) (hi : Nat)
    (hD : bounded D) (hi1 : hi≤1) : exitCarry D.tail.reverse hi≤1 := by
  apply exit_bound _ hi hi1
  intro x hx
  exact hD x (List.mem_of_mem_tail (List.mem_reverse.mp hx))

/-- All scalar ports are extracted from the same complete six words. -/
theorem complete_words_force_head_two
    (D A B C E V : List Nat)
    (hD : bounded D) (hA : bounded A) (hB : bounded B)
    (hC : bounded C) (hE : bounded E)
    (hx : 1≤D.headD 0 ∧ D.headD 0≤5)
    (hm40 : phase40Prefix D=A++[10])
    (hAr : exitCarry A.reverse 1=1)
    (hm41 : B=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hm42 : phase42Prefix B=C++[4])
    (hCr : exitCarry C.reverse 0=0)
    (hm43 : E=N152CarrySeparation.NeutralRunInverse.aligned C 0 0)
    (hm44 : phase44Prefix E=V++[16]) (hV : V.headD 0=8) :
    D.headD 0=2 ∧ A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0 ∧
      B.headD 0=1 ∧ C.headD 0=6 ∧ exitCarry C.tail.reverse 0=0 ∧
      E.headD 0=12 ∧ exitCarry D.reverse 1=0 ∧
      exitCarry B.reverse 0=0 ∧ exitCarry E.reverse 0=1 := by
  have hDne : D≠[] := by intro hz; simp [hz] at hx
  have hl40 := terminal_map_length D A 1 1 4 7 10 hm40
  have hAne := nonempty_of_equal_length D A hDne hl40.symm
  have hl41 : B.length=A.length := by
    rw [hm41]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hBne := nonempty_of_equal_length A B hAne hl41
  have hl42 := terminal_map_length B C 0 0 2 5 4 hm42
  have hCne := nonempty_of_equal_length B C hBne hl42.symm
  have hl43 : E.length=C.length := by
    rw [hm43]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hEne := nonempty_of_equal_length C E hCne hl43
  have hVne : V≠[] := by intro hz; simp [hz] at hV
  have hr := actual_tail_bound D 1 hD (by decide)
  have hs := actual_tail_bound A 1 hA (by decide)
  have hu := actual_tail_bound B 0 hB (by decide)
  have hv := actual_tail_bound C 0 hC (by decide)
  have hw := actual_tail_bound E 0 hE (by decide)
  have he18 : E.headD 0≤18 := by
    cases E with
    | nil => simp
    | cons e T => exact hE e List.mem_cons_self
  have ha := terminal_map_head D A 1 1 4 7 10 hDne hAne hm40
  have hb := actual_aligned_head A B 1 1 hAne hm41
  have hc := terminal_map_head B C 0 0 2 5 4 hBne hCne hm42
  have hd := actual_aligned_head C E 0 0 hCne hm43
  have he := terminal_map_head E V 1 0 8 4 16 hEne hVne hm44
  rw [actual_reverse_head A 1 hAne] at hAr
  rw [actual_reverse_head C 0 hCne] at hCr
  simp only [Nat.add_zero] at hc hd
  rw [hV] at he
  obtain ⟨hx2,ha10,hs0,hb1,hc6,hv0,he12⟩ :=
    scalar_forty_to_fortyfive (D.headD 0) (A.headD 0) (B.headD 0)
      (C.headD 0) (E.headD 0) (exitCarry D.tail.reverse 1)
      (exitCarry A.tail.reverse 1) (exitCarry B.tail.reverse 0)
      (exitCarry C.tail.reverse 0) (exitCarry E.tail.reverse 0)
      hx.1 hx.2 he18 hr hs hu hv hw ha hAr hb hc hCr hd he
  refine ⟨hx2,ha10,hs0,hb1,hc6,hv0,he12,?_,?_,?_⟩
  · rw [actual_reverse_head D 1 hDne,hx2]
    omega
  · rw [actual_reverse_head B 0 hBne,hb1]
    omega
  · rw [actual_reverse_head E 0 hEne,he12]
    omega

abbrev TenForcedTrace (Q : Nat → List Nat) : Prop :=
  ∃ W S, bounded W ∧ W≠[] ∧ bounded S ∧ S≠[] ∧
    Q 35=2::10::W ∧ Q 37=8::6::S ∧
    exitCarry W.reverse 1=1 ∧ exitCarry S.reverse 0=0 ∧
    (Q 39).headD 0=11 ∧ exitCarry (Q 39).tail.reverse 1=0 ∧
    (Q 40).headD 0=2 ∧ (Q 41).headD 0=10 ∧
    exitCarry (Q 41).tail.reverse 1=0 ∧ (Q 42).headD 0=1 ∧
    (Q 43).headD 0=6 ∧ exitCarry (Q 43).tail.reverse 0=0 ∧
    (Q 44).headD 0=12 ∧ (Q 45).headD 0=8 ∧
    exitCarry (Q 40).reverse 1=0 ∧ exitCarry (Q 42).reverse 0=0 ∧
    exitCarry (Q 44).reverse 0=1

/-- One correlated phase39--45 state remains under the original head10 premise. -/
theorem returning_phase33_ten_forced_through_fortyfive
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 33).headD 0=10) :
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q ∧
      FortyHeadTrace Q ∧ TenFollowingTrace Q ∧ TenFortyTrace Q) ∧
      FortyOneFortyFiveTrace Q ∧ TenForcedTrace Q := by
  have hprior := returning_phase33_ten_phase40_heads Q h h10
  have hkeep := hprior
  have hnext := returning_phase41_fortyfive_complete Q h
  have hnextKeep := hnext.2.2.2
  obtain ⟨W,A,S,h35,hW,hWne,hAword,hA,h36,h37,hS,hSne,hres,
    hlenSA,hlenAW,hrows⟩ := hprior.2.2.2.2
  have hx : 1≤(Q 40).headD 0 ∧ (Q 40).headD 0≤5 := by
    rcases hrows with ⟨_,_,_,_,hx⟩|⟨_,_,_,_,hx⟩|
      ⟨_,_,_,_,hx⟩|⟨_,_,_,_,hx⟩|⟨_,_,_,_,hx⟩ <;> constructor <;> omega
  obtain ⟨h40,h41,hm40,_,hr41,_⟩ := hprior.2.2.1
  obtain ⟨hedges,U,h42,h43,h44,h45,hf41,hm41,hm42,hf43,hr43,hm43,
    hm44,hm45,h45word,hU,hUne,hUr,h45r,h46word⟩ := hnext.2.2.2
  have h45head : (Q 45).headD 0=8 := by simp only [h45word,List.headD_cons]
  have hp := complete_words_force_head_two (Q 40) (Q 41) (Q 42)
    (Q 43) (Q 44) (Q 45) h40 h41 h42 h43 h44 hx hm40 hr41
    hm41 hm42 hr43 hm43 hm44 h45head
  have hselected : exitCarry W.reverse 1=1 ∧ exitCarry S.reverse 0=0 ∧
      exitCarry (Q 39).tail.reverse 1=0 ∧ (Q 39).headD 0=11 := by
    rw [hp.1] at hrows
    simpa [TenFortyRows] using hrows
  have h37six : Q 37=8::6::S := by
    simpa only [hselected.1,Nat.reduceAdd] using h37
  obtain ⟨h40two,h41ten,h41tail,h42one,h43six,h43tail,h44twelve,
    h40r,h42r,h44r⟩ := hp
  exact ⟨hkeep,hnextKeep,W,S,hW,hWne,hS,hSne,h35,h37six,hselected.1,
    hselected.2.1,hselected.2.2.2,hselected.2.2.1,h40two,h41ten,h41tail,
    h42one,h43six,h43tail,h44twelve,h45head,h40r,h42r,h44r⟩

#print axioms scalar_forty_to_fortyfive
#print axioms complete_words_force_head_two
#print axioms returning_phase33_ten_forced_through_fortyfive
end PhaseThirtyThreeTenFortyFiveForced
end UniformCapLeftTailDynamics
