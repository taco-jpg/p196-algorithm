import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyFourLowSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical

/-! The SAME phase18/20/22 words exclude the low phase21 head-three arm
when the actual phase23 head is six or seven. Both complete terminal
cuts, the actual reflected inlets, and the original physical producers remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseTwentyTwoTwentyFourLowSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseEighteenTwentyTwoLowSources

private theorem phase18_eleven_source_scalar
    (a c : Nat) (ha : a≤18) (hc : c≤1)
    (he : a%10+(3+(a+c)/10)=11) : a=8 ∨ a=17 := by
  by_cases hlo : a<10
  · have hm : a%10=a := Nat.mod_eq_of_lt hlo
    rw [hm] at he
    have ha8 : a≤8 := by omega
    have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at he
    exact Or.inl (by omega)
  · have hq : (a+c)/10=1 := by omega
    have hm : a%10=a-10 := by omega
    rw [hm,hq] at he
    exact Or.inr (by omega)

/-- The actual next image coefficient is at least seven. The singleton
source contributes ten, so no remaining-source nonemptiness is assumed. -/
theorem phase18_eleven_image_second_lower
    (U : List Nat) (hU : bounded U)
    (hhead : (phase18Prefix U).headD 0=11) :
    7≤(phase18Prefix U).tail.headD 0 := by
  cases U with
  | nil =>
    change (5:Nat)=11 at hhead
    exact False.elim ((by decide : (5:Nat)≠11) hhead)
  | cons a R =>
    have ha : a≤18 := hU a (by simp)
    have hR : bounded R := fun x hx => hU x (List.mem_cons_of_mem a hx)
    have hr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have he : a%10+(3+(a+exitCarry R.reverse 0)/10)=11 := by
      simpa only [phase18Prefix,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero]
        using hhead
    rcases phase18_eleven_source_scalar a (exitCarry R.reverse 0) ha hr he
      with h8|h17
    · subst a
      cases R with
      | nil => decide
      | cons b B =>
        have hm : (8+exitCarry (b::B).reverse 0)%10=
            8+exitCarry (b::B).reverse 0 :=
          Nat.mod_eq_of_lt (by omega)
        have hhi := low22_reverse_digits_cons 8 (b::B) 0
        simp only [phase18Prefix,hhi,digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.add_zero,Nat.reduceDiv,hm]
        omega
    · subst a
      cases R with
      | nil => decide
      | cons b B =>
        have hm : (17+exitCarry (b::B).reverse 0)%10=
            7+exitCarry (b::B).reverse 0 := by omega
        have hhi := low22_reverse_digits_cons 17 (b::B) 0
        simp only [phase18Prefix,hhi,digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.add_zero,Nat.reduceDiv,hm]
        omega

/-- The terminal four cannot serve as the required following coefficient. -/
theorem phase18_eleven_following_lower
    (U A : List Nat) (hU : bounded U)
    (hmap : phase18Prefix U=A++[4]) (hhead : A.headD 0=11) :
    A.tail≠[] ∧ 7≤A.tail.headD 0 := by
  cases A with
  | nil =>
    change (0:Nat)=11 at hhead
    exact False.elim ((by decide : (0:Nat)≠11) hhead)
  | cons a R =>
    have ha : a=11 := by simpa only [List.headD_cons] using hhead
    subst a
    have hh : (phase18Prefix U).headD 0=11 := by
      rw [hmap]
      simp only [List.cons_append,List.headD_cons]
    have hlo := phase18_eleven_image_second_lower U hU hh
    rw [hmap] at hlo
    cases R with
    | nil =>
      change (7:Nat)≤4 at hlo
      exact False.elim ((by decide : ¬ (7:Nat)≤4) hlo)
    | cons b B =>
      exact ⟨by simp,by
        simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hlo⟩

private theorem seven_reverse_zero_aligned_mod_scalar
    (a c : Nat) (ha : 7≤a) (hc : c≤1) (hz : (a+c)/10=0) :
    5≤((a+1)%10+(a+c)%10)%10 := by
  have ha9 : a≤9 := by omega
  have harows : a=7 ∨ a=8 ∨ a=9 := by omega
  have hcrows : c=0 ∨ c=1 := by omega
  rcases harows with rfl|rfl|rfl <;> rcases hcrows with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hz ⊢ <;>
    first | decide | omega

/-- Both the low-one inlet and the actual reflected-zero outlet are retained. -/
theorem aligned_seven_reverse_zero_head_mod_lower
    (R C : List Nat) (hR : bounded R) (hhead : 7≤R.headD 0)
    (hr : exitCarry R.reverse 0=0)
    (hword : C=N152CarrySeparation.NeutralRunInverse.aligned R 1 0) :
    5≤C.headD 0%10 := by
  cases R with
  | nil =>
    change (7:Nat)≤0 at hhead
    exact False.elim ((by decide : ¬ (7:Nat)≤0) hhead)
  | cons a B =>
    have hB : bounded B := fun x hx => hR x (List.mem_cons_of_mem a hx)
    have hc : exitCarry B.reverse 0≤1 :=
      exit_bound B.reverse 0 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hz : (a+exitCarry B.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    have ha : 7≤a := by simpa only [List.headD_cons] using hhead
    have hlow := seven_reverse_zero_aligned_mod_scalar a
      (exitCarry B.reverse 0) ha hc hz
    simpa only [hword,aligned_cons,List.headD_cons] using hlow

def phase20ThreeTail (C : List Nat) : List Nat :=
  List.zipWith (·+·) (digits C 0++[8+exitCarry C 0])
    ((3+exitCarry C.reverse 0)::(digits C.reverse 0).reverse)

/-- Complete phase20 factor; the appended pad remains eight plus the real exit. -/
theorem phase20_three_complete_factor (C : List Nat) (hC : bounded C) :
    phase20Prefix (3::C)=3::phase20ThreeTail C := by
  have hr : exitCarry C.reverse 0≤1 :=
    exit_bound C.reverse 0 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
  have hq : (3+exitCarry C.reverse 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hm : (3+exitCarry C.reverse 0)%10=3+exitCarry C.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hhi := low22_reverse_digits_cons 3 C 0
  simp only [phase20Prefix,phase20ThreeTail,hhi,List.reverse_cons,exit_append,
    exitCarry,digits,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hq,hm]

/-- The zero reverse exit at inlet one excludes an empty S. The whole
terminal-sixteen equality is used before taking its actual first cell. -/
theorem phase20_three_following_lower
    (C S : List Nat) (hC : bounded C) (hmod : 5≤C.headD 0%10)
    (hmap : phase20Prefix (3::C)=(3::S)++[16])
    (hSr : exitCarry S.reverse 1=0) :
    S≠[] ∧ 8≤S.headD 0 := by
  have hSne : S≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hSr
    exact (by decide : (1:Nat)≠0) hbad
  have htail := congrArg List.tail hmap
  have hcut : phase20ThreeTail C=S++[16] := by
    simpa only [phase20_three_complete_factor C hC,List.cons_append,List.tail_cons]
      using htail
  refine ⟨hSne,?_⟩
  cases C with
  | nil =>
    change (5:Nat)≤0 at hmod
    exact False.elim ((by decide : ¬ (5:Nat)≤0) hmod)
  | cons c R =>
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons s T =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hcut
      have he : c%10+(3+exitCarry (c::R).reverse 0)=s := by
        simpa only [phase20ThreeTail,digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,Nat.add_zero] using hh
      have hc5 : 5≤c%10 := by simpa only [List.headD_cons] using hmod
      have hs8 : 8≤s := by omega
      simpa only [List.headD_cons] using hs8

/-- The SAME source S has reverse-one exit zero. No independent image
head or freely chosen reflected carry is introduced. -/
theorem aligned_eight_reverse_one_head_bounds
    (S T : List Nat) (hS : bounded S) (hhead : 8≤S.headD 0)
    (hr : exitCarry S.reverse 1=0)
    (hword : T=N152CarrySeparation.NeutralRunInverse.aligned S 0 1) :
    16≤T.headD 0 ∧ T.headD 0≤18 := by
  cases S with
  | nil =>
    change (8:Nat)≤0 at hhead
    exact False.elim ((by decide : ¬ (8:Nat)≤0) hhead)
  | cons s R =>
    have hs : 8≤s := by simpa only [List.headD_cons] using hhead
    have hq : (s+exitCarry R.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    have hsum : s+exitCarry R.reverse 1<10 := by omega
    have hsm : s%10=s := Nat.mod_eq_of_lt (by omega)
    have hsum_m : (s+exitCarry R.reverse 1)%10=s+exitCarry R.reverse 1 :=
      Nat.mod_eq_of_lt hsum
    have hbounds :
        16≤s+(s+exitCarry R.reverse 1) ∧ s+(s+exitCarry R.reverse 1)≤18 := by
      omega
    simpa only [hword,aligned_cons,List.headD_cons,Nat.add_zero,hsm,hsum_m]
      using hbounds

/-- This uses the complete existing phase22 factor, including its final pad. -/
theorem phase22_six_large_following_lower
    (T Z : List Nat) (hT : bounded T)
    (hlo : 16≤T.headD 0) (hhi : T.headD 0≤18)
    (hmap : phase22Prefix (6::T)=10::Z) :
    12≤Z.headD 0 := by
  have htail := congrArg List.tail hmap
  have hcut : phase22SixTail T=Z := by
    simpa only [phase22_six_complete_factor T hT,List.tail_cons] using htail
  cases T with
  | nil =>
    change (16:Nat)≤0 at hlo
    exact False.elim ((by decide : ¬ (16:Nat)≤0) hlo)
  | cons t R =>
    have htlo : 16≤t := by simpa only [List.headD_cons] using hlo
    have hthi : t≤18 := by simpa only [List.headD_cons] using hhi
    have htm : 6≤t%10 := by omega
    have hh := congrArg (fun L : List Nat => L.headD 0) hcut
    have he : t%10+(6+exitCarry (t::R).reverse 1)=Z.headD 0 := by
      simpa only [phase22SixTail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero] using hh
    omega

/-- Full phase18 terminal4, phase20 terminal16 and the complete phase22
equation are joined on the identical A/W/B/D words. -/
theorem phase18_eleven_twenty_two_head_lower
    (U A W B D Z : List Nat)
    (hU : bounded U) (hA : bounded A) (hW : bounded W)
    (hB : bounded B) (hD : bounded D)
    (h18 : phase18Prefix U=A++[4])
    (hA11 : A.headD 0=11) (hAr : exitCarry A.tail.reverse 0=0)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (h20 : phase20Prefix W=B++[16])
    (hB3 : B.headD 0=3) (hBr : exitCarry B.tail.reverse 1=0)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (h22 : phase22Prefix D=10::Z) : 12≤Z.headD 0 := by
  have hAlow := phase18_eleven_following_lower U A hU h18 hA11
  cases A with
  | nil =>
    change (0:Nat)=11 at hA11
    exact False.elim ((by decide : (0:Nat)≠11) hA11)
  | cons a R =>
    have ha : a=11 := by simpa only [List.headD_cons] using hA11
    subst a
    have hR : bounded R := fun x hx => hA x (List.mem_cons_of_mem 11 hx)
    have hRr : exitCarry R.reverse 0=0 := by
      simpa only [List.tail_cons] using hAr
    have hRhead : 7≤R.headD 0 := by
      simpa only [List.tail_cons] using hAlow.2
    let C := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
    have hWshape : W=3::C := by
      simpa only [aligned_cons,hRr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,C]
        using hWword
    have hC : bounded C := fun x hx =>
      hW x (by rw [hWshape]; exact List.mem_cons_of_mem 3 hx)
    have hCmod : 5≤C.headD 0%10 :=
      aligned_seven_reverse_zero_head_mod_lower R C hR hRhead hRr rfl
    cases B with
    | nil =>
      change (0:Nat)=3 at hB3
      exact False.elim ((by decide : (0:Nat)≠3) hB3)
    | cons b S =>
      have hb : b=3 := by simpa only [List.headD_cons] using hB3
      subst b
      have hS : bounded S := fun x hx => hB x (List.mem_cons_of_mem 3 hx)
      have hSr : exitCarry S.reverse 1=0 := by
        simpa only [List.tail_cons] using hBr
      have h20same : phase20Prefix (3::C)=(3::S)++[16] := by
        simpa only [hWshape] using h20
      have hSlow := phase20_three_following_lower C S hC hCmod h20same hSr
      let T := N152CarrySeparation.NeutralRunInverse.aligned S 0 1
      have hDshape : D=6::T := by
        simpa only [aligned_cons,hSr,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv,T] using hDword
      have hT : bounded T := fun x hx =>
        hD x (by rw [hDshape]; exact List.mem_cons_of_mem 6 hx)
      have hTbounds := aligned_eight_reverse_one_head_bounds S T hS hSlow.2 hSr rfl
      have h22same : phase22Prefix (6::T)=10::Z := by
        simpa only [hDshape] using h22
      exact phase22_six_large_following_lower T Z hT hTbounds.1 hTbounds.2 h22same

abbrev PhaseEighteenTwentyTwoLowFacts (Q : Nat → List Nat) : Prop :=
  (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
    (Q 21).headD 0=7 ∧ exitCarry (Q 21).tail.reverse 1=1 ∧
    (Q 22).headD 0=15

abbrev PhaseEighteenTwentyTwoLowTrace (Q : Nat → List Nat) (Z : List Nat) : Prop :=
  PhaseTwentyTwoTwentyFourLowTrace Q Z ∧
    PhaseNineteenHeadTrace Q (Q 18) ∧ PhaseEighteenTwentyTwoLowFacts Q

/-- The complete earlier producer is retained. Only the low-history head-three
alternative is removed; both correlated phase23/25/27 alternatives remain. -/
theorem phase18_phase22_actual_low_sources
    (Q : Nat → List Nat) (Z : List Nat)
    (hLow : PhaseTwentyTwoTwentyFourLowTrace Q Z)
    (h19 : PhaseNineteenHeadTrace Q (Q 18)) :
    PhaseEighteenTwentyTwoLowTrace Q Z := by
  have hLowFull := hLow
  have h19Full := h19
  have h20Full := hLow.2.1
  have h23Facts := hLow.2.2
  obtain ⟨h18,_,h19rows⟩ := h19
  obtain ⟨hU,_,hA,_,h18map,hWword,_,_,_⟩ := h18
  obtain ⟨hW,_,hB,h20map,hDword,_,_,hD,h22map,_,h21rows⟩ := h20Full
  obtain ⟨_,_,_,h23rows⟩ := h23Facts
  rcases h19rows with ⟨h11,hAr,h3⟩|⟨h13,hAr,h7⟩
  · have hBr : exitCarry (Q 21).tail.reverse 1=0 := by
      rcases h21rows with ⟨_,hc⟩|⟨h7,_⟩
      · exact hc
      · have hbad : (3:Nat)=7 := h3.symm.trans h7
        exact False.elim ((by decide : (3:Nat)≠7) hbad)
    have hlower := phase18_eleven_twenty_two_head_lower
      (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23)
      hU hA hW hB hD h18map h11 hAr hWword h20map h3 hBr hDword h22map
    rcases h23rows with h6|h7
    · have hbad : (12:Nat)≤6 := by simpa only [h6.1] using hlower
      exact False.elim ((by decide : ¬ (12:Nat)≤6) hbad)
    · have hbad : (12:Nat)≤7 := by simpa only [h7.1] using hlower
      exact False.elim ((by decide : ¬ (12:Nat)≤7) hbad)
  · have hactual := phase21_twenty_two_actual_head_rows Q (Q 20) hLowFull.2.1
    rcases hactual with ⟨h3,_,_⟩|⟨_,hc,h15⟩
    · have hbad : (3:Nat)=7 := h3.symm.trans h7
      exact False.elim ((by decide : (3:Nat)≠7) hbad)
    · exact ⟨hLowFull,h19Full,h13,hAr,h7,hc,h15⟩

theorem returning_phase18_phase22_actual_low_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (Z : List Nat)
    (hLow : PhaseTwentyTwoTwentyFourLowTrace Q Z) :
    PhaseEighteenTwentyTwoLowTrace Q Z :=
  phase18_phase22_actual_low_sources Q Z hLow
    (returning_phase18_twenty_three_head Q h (Q 18) rfl)

#print axioms phase18_eleven_image_second_lower
#print axioms phase18_eleven_following_lower
#print axioms aligned_seven_reverse_zero_head_mod_lower
#print axioms phase20_three_complete_factor
#print axioms phase20_three_following_lower
#print axioms aligned_eight_reverse_one_head_bounds
#print axioms phase22_six_large_following_lower
#print axioms phase18_eleven_twenty_two_head_lower
#print axioms phase18_phase22_actual_low_sources
#print axioms returning_phase18_phase22_actual_low_sources

end PhaseEighteenTwentyTwoLowSources
end UniformCapLeftTailDynamics
