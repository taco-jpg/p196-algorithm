import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixEdges
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction

/-! SAME-word phase20/22/24 exclusion for the actual head-six, second14
alternative when the phase25 word begins5,9,10. Every scan retains its
original reflected inlet and complete final pad. Existing accepted
normal/excess steps and the terminal8 zero-scan induction are reused.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyEightZeroScanReverseObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixFourteenExclusion

private theorem phase24_second_nine_choices
    (y c r e : Nat) (hc : c≤1) (he : e≤1)
    (hsmall : y+c<10) (hr : r=2*y+c)
    (hcell : (r+1)%10+(13+(r+e)/10)%10=9) :
    (y=2 ∧ c=1 ∧ r=5) ∨ (y=7 ∧ c=0 ∧ r=14) := by
  have hr18 : r≤18 := by omega
  have hq : (r+e)/10≤1 := by omega
  have hm : (13+(r+e)/10)%10=3+(r+e)/10 := by omega
  rw [hm] at hcell
  have hbits : (r+e)/10=0 ∨ (r+e)/10=1 := by omega
  rcases hbits with h0|h1
  · have hr9 : r≤9 := by omega
    have hr5 : r=5 := by omega
    exact Or.inl ⟨by omega,by omega,hr5⟩
  · have hr9 : 9≤r := by omega
    have hr14 : r=14 := by omega
    exact Or.inr ⟨by omega,by omega,hr14⟩

private theorem phase24_six_two_third_lower
    (z q e : Nat) (hq : q≤1) (he : e≤1)
    (hquot : (z+q)/10=1)
    (hcell : (z%10+(z+q)%10)%10+5+e=10) : 12≤z := by
  by_contra h
  have hz11 : z≤11 := by omega
  have hz9 : 9≤z := by omega
  by_cases h9 : z=9
  · have hq1 : q=1 := by omega
    simp only [h9,hq1,Nat.reduceAdd,Nat.reduceMod] at hcell
    omega
  · have hz10 : 10≤z := by omega
    have hm0 : z%10=z-10 := by omega
    have hm1 : (z+q)%10=z+q-10 := by omega
    have hsum : z%10+(z+q)%10≤3 := by
      rw [hm0,hm1]
      omega
    have hm : (z%10+(z+q)%10)%10=z%10+(z+q)%10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hcell
    omega

private theorem aligned_one_one_sixteen_source
    (v q : Nat) (hv : v≤18) (hq : q≤1)
    (hquot : (v+q)/10=1)
    (hcell : (v+1)%10+(v+q)%10=16) : v=17 ∧ q=1 := by
  have hv9 : 9≤v := by omega
  by_cases h9 : v=9
  · have hq1 : q=1 := by omega
    simp only [h9,hq1,Nat.reduceAdd,Nat.reduceMod] at hcell
    omega
  · have hv10 : 10≤v := by omega
    have hm0 : (v+1)%10=v-9 := by omega
    have hm1 : (v+q)%10=v+q-10 := by omega
    rw [hm0,hm1] at hcell
    exact ⟨by omega,by omega⟩

theorem phase22_phase24_six_fourteen_third
    (V D C E R : List Nat)
    (hV : bounded V) (hD : bounded D) (hC : bounded C) (hE : bounded E)
    (hVr : exitCarry V.reverse 1=1)
    (hDtail : exitCarry D.tail.tail.reverse 1=1)
    (hDword : D=aligned (7::14::V) 0 1)
    (h22 : phase22Prefix D=10::C)
    (hChead : C.headD 0=6) (hCtail : exitCarry C.tail.reverse 1=0)
    (hEword : E=aligned C 1 1)
    (h24 : phase24Prefix E=(5::9::10::R)++[4]) :
    ∃ T, V=17::T ∧ bounded T ∧ exitCarry T.reverse 1=1 := by
  have hElen : E.length=C.length := by
    rw [hEword]
    exact aligned_length C 1 1
  have h24len := congrArg List.length h24
  change (paddedScan E 0 0 (1+exitCarry E.reverse 0) 2).length=
    ((5::9::10::R)++[4]).length at h24len
  rw [padded_scan_length] at h24len
  simp only [List.length_append,List.length_cons,List.length_nil] at h24len
  have hClen : 3≤C.length := by omega
  have hDlen : D.length=V.length+2 := by
    rw [hDword,aligned_length]
    simp only [List.length_cons]
    omega
  have h22len := congrArg List.length h22
  change (paddedScan D 0 1 (4+exitCarry D.reverse 1) 4).length=
    (10::C).length at h22len
  rw [padded_scan_length] at h22len
  simp only [List.length_cons] at h22len
  have hVne : V≠[] := by
    intro hz
    rw [hz] at hDlen
    simp only [List.length_nil] at hDlen
    omega
  obtain ⟨v,T,hVshape⟩ : ∃ v T, V=v::T := by
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons v T => exact ⟨v,T,rfl⟩
  subst V
  obtain ⟨y,z,J,hCshape⟩ : ∃ y z J, C=6::y::z::J := by
    cases C with
    | nil =>
      simp only [List.length_nil] at hClen
      omega
    | cons c U =>
      have hc : c=6 := by simpa only [List.headD_cons] using hChead
      subst c
      cases U with
      | nil =>
        simp only [List.length_cons,List.length_nil] at hClen
        omega
      | cons y U =>
        cases U with
        | nil =>
          simp only [List.length_cons,List.length_nil] at hClen
          omega
        | cons z J => exact ⟨y,z,J,rfl⟩
  subst C
  change exitCarry (y::z::J).reverse 1=0 at hCtail
  have hv18 : v≤18 := hV v List.mem_cons_self
  have hT : bounded T := fun x hx => hV x (List.mem_cons_of_mem v hx)
  have hU : bounded (z::J) := by
    intro x hx
    exact hC x (List.mem_cons_of_mem 6 (List.mem_cons_of_mem y hx))
  have hJ : bounded J := fun x hx => hU x (List.mem_cons_of_mem z hx)
  let q := exitCarry T.reverse 1
  have hq : q≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hvquot : (v+q)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using hVr
  let S := aligned (v::T) 1 1
  have h14r : exitCarry (14::v::T).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+exitCarry (v::T).reverse 1)/10=1
    rw [hVr]
    decide
  have hDshape : D=15::9::S := by
    simpa only [aligned_cons,h14r,hVr,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,S] using hDword
  have hS : bounded S := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9 hx)
  have hSr : exitCarry S.reverse 1=1 := by
    simpa only [hDshape,List.tail_cons] using hDtail
  have h9r : exitCarry (9::S).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry S.reverse 1)/10=1
    rw [hSr]
    decide
  have hDr : exitCarry D.reverse 1=1 := by
    rw [hDshape,List.reverse_cons,exit_append]
    change (15+exitCarry (9::S).reverse 1)/10=1
    rw [h9r]
    decide
  have h22scan : paddedScan (15::9::S) 0 1 5 4=
      10::6::y::z::J := by
    change paddedScan D 0 1 (4+exitCarry D.reverse 1) 4=
      10::6::y::z::J at h22
    rw [hDr,hDshape] at h22
    exact h22
  have h22tail : paddedScan S 1 1 0 4=y::z::J := by
    have hh := congrArg (fun L : List Nat => L.tail.tail) h22scan
    simpa only [padded_scan_cons,h9r,hSr,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.tail_cons] using hh
  let s := (v+1)%10+(v+q)%10
  let Y := aligned T ((v+1)/10) 1
  have hSshape : S=s::Y := by
    exact aligned_cons v T 1 1
  have hs18 : s≤18 := hS s (by rw [hSshape]; exact List.mem_cons_self)
  have hY : bounded Y := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem s hx
  let f := exitCarry Y.reverse 1
  have hf : f≤1 := exit_bound Y.reverse 1 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hsquot : (s+f)/10=1 := by
    simpa only [hSshape,List.reverse_cons,exit_append,exitCarry,f] using hSr
  have hs9 : 9≤s := by omega
  have h22cells :
      ((s+1)%10)::paddedScan Y ((s+1)/10) 1 ((s+f)%10) 4=y::z::J := by
    simpa only [hSshape,padded_scan_cons,Nat.add_zero,f] using h22tail
  have hsy : (s+1)%10=y := (List.cons.inj h22cells).1
  have hYmap : paddedScan Y ((s+1)/10) 1 ((s+f)%10) 4=z::J :=
    (List.cons.inj h22cells).2
  let c := exitCarry (z::J).reverse 1
  have hc : c≤1 := exit_bound (z::J).reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hsmall : y+c<10 := by
    have hq0 : (y+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hCtail
    omega
  have hym : y%10=y := Nat.mod_eq_of_lt (by omega)
  have hymc : (y+c)%10=y+c := Nat.mod_eq_of_lt hsmall
  have hyq : y/10=0 := Nat.div_eq_of_lt (by omega)
  let r := 2*y+c
  let K := aligned (z::J) 0 1
  have hEshape : E=13::r::K := by
    rw [hEword,aligned_cons,hCtail]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    rw [aligned_cons]
    change 13::(y%10+(y+c)%10)::aligned (z::J) (y/10) 1=13::r::K
    rw [hym,hymc,hyq]
    have hr : y+(y+c)=r := by dsimp only [r]; omega
    rw [hr]
    rfl
  have hr18 : r≤18 := hE r (by
    rw [hEshape]
    exact List.mem_cons_of_mem 13 List.mem_cons_self)
  have hK : bounded K := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem r hx)
  let e := exitCarry K.reverse 0
  have he : e≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hre : (r+e)/10≤1 := by omega
  have hrK : exitCarry (r::K).reverse 0=(r+e)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry,e]
  have hEr : exitCarry E.reverse 0=1 := by
    rw [hEshape,List.reverse_cons,exit_append]
    change (13+exitCarry (r::K).reverse 0)/10=1
    rw [hrK]
    omega
  have h24scan : paddedScan (13::r::K) 0 0 2 2=
      (5::9::10::R)++[4] := by
    change paddedScan E 0 0 (1+exitCarry E.reverse 0) 2=
      (5::9::10::R)++[4] at h24
    rw [hEr,hEshape] at h24
    exact h24
  have h24cells :
      ((r+1)%10+(13+(r+e)/10)%10)::
        paddedScan K ((r+1)/10) 0 ((r+e)%10) 2=9::10::(R++[4]) := by
    have hh := congrArg (fun L : List Nat => L.tail) h24scan
    simpa only [padded_scan_cons,hrK,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.cons_append,List.tail_cons,e] using hh
  have h9 : (r+1)%10+(13+(r+e)/10)%10=9 := (List.cons.inj h24cells).1
  have hKmap : paddedScan K ((r+1)/10) 0 ((r+e)%10) 2=10::(R++[4]) :=
    (List.cons.inj h24cells).2
  have hchoices := phase24_second_nine_choices y c r e hc he hsmall rfl h9
  rcases hchoices with ⟨hy2,hc1,hr5⟩|⟨hy7,hc0,hr14⟩
  · have hs11 : s=11 := by omega
    have hfmod : (11+f)%10=1+f := by omega
    have hYmap' : paddedScan Y 1 1 (1+f) 4=z::J := by
      simpa only [hs11,hfmod,Nat.reduceAdd,Nat.reduceDiv] using hYmap
    have hupper : (paddedScan Y 1 1 (1+f) 4).headD 0≤11 := by
      cases Y with
      | nil =>
        simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
          List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
        omega
      | cons a A =>
        rw [padded_scan_cons]
        simp only [List.headD_cons]
        have hm := Nat.mod_lt (a+1) (by decide : 0<10)
        omega
    have hz11 : z≤11 := by
      simpa only [hYmap',List.headD_cons] using hupper
    let t := exitCarry J.reverse 1
    have ht : t≤1 := exit_bound J.reverse 1 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hzquot : (z+t)/10=1 := by
      change exitCarry (z::J).reverse 1=1 at hc1
      simpa only [List.reverse_cons,exit_append,exitCarry,t] using hc1
    have hKshape : K=(z%10+(z+t)%10)::aligned J (z/10) 1 := by
      simp only [K,aligned_cons,Nat.add_zero,t]
    have hrmod : (5+e)%10=5+e := Nat.mod_eq_of_lt (by omega)
    have hthird : (z%10+(z+t)%10)%10+5+e=10 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hKmap
      simpa only [hr5,hrmod,hKshape,padded_scan_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.add_assoc] using hh
    have hz12 := phase24_six_two_third_lower z t e ht he hzquot hthird
    omega
  · have hs16 : s=16 := by omega
    have hvs : (v+1)%10+(v+q)%10=16 := hs16
    obtain ⟨hv17,hq1⟩ := aligned_one_one_sixteen_source v q hv18 hq hvquot hvs
    exact ⟨T,by rw [hv17],hT,hq1⟩

/-- The complete phase20 image retains the same terminal16 and suffix.
The existing normal steps give bases0,7,7; the existing excess10 step
and accepted zero-scan obstruction close the same residual word. -/
theorem phase20_seven_fourteen_seventeen_reverse_impossible
    (W T : List Nat) (hW : bounded W) (hT : bounded T)
    (hTr : exitCarry T.reverse 1=1)
    (h20 : phase20Prefix W=(7::14::17::T)++[16]) : False := by
  have hm : phase38Scan W 0 (exitCarry W.reverse 0)=
      7::14::17::(T++[16]) := by
    simpa only [phase20Prefix,phase38Scan,Nat.zero_add,List.cons_append] using h20
  have hstate : exitCarry W.reverse 0+0=0+exitCarry W.reverse 0 := by omega
  obtain ⟨a,A,hWshape,hA,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step W (14::17::(T++[16])) 0 (exitCarry W.reverse 0) 0 7
      hW (by decide) (by intro hz; cases hz) hstate (by decide) (by decide) hm
  let i1 := a/10
  let p1 := (a+exitCarry A.reverse 0)%10
  have hs1 : p1+i1=7+exitCarry A.reverse 0 := by
    simpa only [Nat.add_zero,Nat.sub_zero] using hstate1
  have hc1 : phase38Scan A i1 p1=14::17::(T++[16]) := by
    simpa only [Nat.add_zero] using hcut1.symm
  obtain ⟨b,B,hAshape,hB,hi2,hcut2,hstate2⟩ :=
    o17_scan_normal_step A (17::(T++[16])) i1 p1 7 14 hA hi1
      (by intro hz; cases hz) hs1 (by decide) (by decide) hc1
  let i2 := (b+i1)/10
  let p2 := (b+exitCarry B.reverse 0)%10
  have hs2 : p2+i2=7+exitCarry B.reverse 0 := hstate2
  have htailne : T++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨F,hF,hFr,hFmap⟩ :=
    o17_scan_excess_ten_step B (T++[16]) i2 p2 7 hB hi2 htailne hs2 hcut2.symm
  have hImage : bounded (phase38Scan F 0 0) := by
    rw [←hFmap]
    intro x hx
    rcases List.mem_append.mp hx with ht|h16
    · exact hT x ht
    · have hx16 : x=16 := by simpa only [List.mem_singleton] using h16
      rw [hx16]
      decide
  have hOut : exitCarry (phase38Scan F 0 0).reverse 1=1 := by
    rw [←hFmap]
    simpa only [List.reverse_append,exit_append,List.reverse_cons,List.reverse_nil,
      exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTr
  exact phase38_zero_scan_reverse_one_impossible F hF hImage hFr hOut

#print axioms phase24_second_nine_choices
#print axioms phase24_six_two_third_lower
#print axioms aligned_one_one_sixteen_source
#print axioms phase22_phase24_six_fourteen_third
#print axioms phase20_seven_fourteen_seventeen_reverse_impossible
end PhaseTwentyTwentyFourSixFourteenExclusion
end UniformCapLeftTailDynamics
