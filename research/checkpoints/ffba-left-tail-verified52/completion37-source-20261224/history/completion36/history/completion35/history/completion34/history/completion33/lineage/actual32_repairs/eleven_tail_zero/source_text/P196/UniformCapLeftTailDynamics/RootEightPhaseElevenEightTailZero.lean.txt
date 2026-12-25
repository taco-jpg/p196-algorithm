import P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
import Lean.PrivateName

/-! Same-family refinement of the remaining phase11 tail-head8 case.
The complete phase14 terminal16 identifies the actual phase15 second cell. -/
namespace UniformCapLeftTailDynamics.PhaseElevenEightTailZero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseFourteenHeadTwelveSecond PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "third12_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.third12))
macro "third14_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.third14))
macro "upper_second_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.source_second_upper))
macro "word_six_fourteen_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.word_six_fourteen))

theorem phase12_eleven_fourteen_eight_third
    (D : List Nat) (hD : bounded D)
    (hTr : exitCarry (8::D).reverse 1=0)
    (hUr : exitCarry (aligned (8::D) 1 1).reverse 0=1) :
    (phase12Prefix (aligned (11::14::8::D) 1 1)).tail.tail.headD 0=
      7+exitCarry D.reverse 1 := by
  let c := exitCarry D.reverse 1
  let J := aligned D 0 1
  have hc : c≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hcm : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
  have h14 : exitCarry (14::8::D).reverse 1=1 := by
    calc
      exitCarry (14::8::D).reverse 1=
          (14+exitCarry (8::D).reverse 1)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=1 := by rw [hTr]
  have hTword : aligned (8::D) 1 1=(17+c)::J := by
    rw [aligned_cons]
    change (9+(8+c)%10)::J=(17+c)::J
    rw [hcm]
    apply congrArg (fun n : Nat => n::J)
    omega
  have hUword : aligned (11::14::8::D) 1 1=4::9::(17+c)::J := by
    calc
      aligned (11::14::8::D) 1 1=4::aligned (14::8::D) 1 1 := by
        rw [aligned_cons,h14] <;> rfl
      _=4::9::aligned (8::D) 1 1 := by
        rw [aligned_cons,hTr] <;> rfl
      _=4::9::(17+c)::J := by rw [hTword]
  have hJr : exitCarry ((17+c)::J).reverse 0=1 := by
    simpa only [hTword] using hUr
  rw [hUword,third12_existing]
  have hcm17 : (17+c)%10=7+c := by omega
  simpa only [hJr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,c]
    using hcm17

theorem phase14_six_fourteen_seven_eight_second
    (v : Nat) (D U B : List Nat) (hv : v=7 ∨ v=8)
    (hV : bounded (6::14::v::D))
    (hVr : exitCarry (v::D).reverse 0=0)
    (hU : bounded U) (hUform : U=aligned (6::14::v::D) 0 0)
    (hBtail : B.tail≠[])
    (hmap : phase14Prefix U=(11::B)++[16])
    (hupper : B.tail.headD 0≤15) :
    v=7 ∧ B.tail.headD 0=14+exitCarry D.reverse 0 ∧
      exitCarry D.reverse 0≤1 := by
  have hD : bounded D := by
    intro x hx
    exact hV x (List.mem_cons_of_mem 6
      (List.mem_cons_of_mem 14 (List.mem_cons_of_mem v hx)))
  let c := exitCarry D.reverse 0
  let r := 2*v+1+c
  let J := aligned D 0 0
  have hc : c≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have h14 : exitCarry (14::v::D).reverse 0=1 := by
    calc
      exitCarry (14::v::D).reverse 0=
          (14+exitCarry (v::D).reverse 0)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=1 := by rw [hVr]
  have hm1 : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (v+c)%10=v+c := Nat.mod_eq_of_lt (by omega)
  have hd : (v+1)/10=0 := by omega
  have hXword : aligned (v::D) 1 0=r::J := by
    rw [aligned_cons]
    change ((v+1)%10+(v+c)%10)::aligned D ((v+1)/10) 0=r::J
    rw [hm1,hm2,hd]
    have heq : (v+1)+(v+c)=r := by dsimp only [r]; omega
    rw [heq] <;> rfl
  have hword : U=13::8::r::J := by
    calc
      U=aligned (6::14::v::D) 0 0 := hUform
      _=13::aligned (14::v::D) 0 0 := by
        rw [aligned_cons,h14] <;> rfl
      _=13::8::aligned (v::D) 1 0 := by
        rw [aligned_cons,hVr] <;> rfl
      _=13::8::r::J := by rw [hXword]
  have hrlo : 15≤r := by dsimp only [r]; omega
  have hrhi : r≤18 := by dsimp only [r]; omega
  have hJ : bounded J := by
    intro x hx
    apply hU x
    rw [hword]
    exact List.mem_cons_of_mem 13
      (List.mem_cons_of_mem 8 (List.mem_cons_of_mem r hx))
  have hJr : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have he1 : exitCarry (r::J).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hright : ((11::B)++[16]).tail.tail.headD 0=B.tail.headD 0 := by
    cases B with
    | nil => simp at hBtail
    | cons b C =>
      cases C with
      | nil => simp at hBtail
      | cons d E => rfl
  have hh := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
  dsimp only at hh
  rw [hword,third14_existing,hright] at hh
  have hnum : r%10+9=B.tail.headD 0 := by
    simpa only [he1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh
  have hrmod : r%10+10=r := by omega
  have hactual : B.tail.headD 0=2*v+c := by dsimp only [r] at *; omega
  have hv7 : v=7 := by omega
  refine ⟨hv7,?_,hc⟩
  change B.tail.headD 0=14+c
  omega

/-- Later second-cell constraints force the same remaining phase11
reverse carry to zero and select phase15 second14 or15. -/
theorem returning_phase12_eight_tail_zero_second_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (D : List Nat) (hD : bounded D)
    (hrow12 : Q 12=aligned (11::14::8::D) 1 1++[2])
    (hTr : exitCarry (8::D).reverse 1=0)
    (hUr : exitCarry (aligned (8::D) 1 1).reverse 0=1)
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    ∃ B : List Nat, exitCarry D.reverse 1=0 ∧
      (Q 13).tail.tail.headD 0=7 ∧ Q 15=11::B ∧
      phase14Prefix (Q 14)=(11::B)++[16] ∧
      B.headD 0=12 ∧ (B.tail.headD 0=14 ∨ B.tail.headD 0=15) ∧
      PhaseFifteenTwelveOneSecondTrace Q B := by
  let P := aligned (11::14::8::D) 1 1
  let V := phase12Prefix P
  let c := exitCarry D.reverse 1
  have hc : c≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hthird : V.tail.tail.headD 0=7+c :=
    phase12_eleven_fourteen_eight_third D hD hTr hUr
  obtain ⟨_,hrow13,hV,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hVhead : V.headD 0=6 := by simpa only [hrow13] using hhead13
  have hVsecond : V.tail.headD 0=14 := by simpa only [hrow13] using hsecond13
  obtain ⟨B,htrace,_,hpaired,hearly,_,_,_,_,hsecond⟩ :=
    returning_phase12_two_twelve_one_second_states Q h P hrow12
  have hB12 : B.headD 0=12 := by
    rcases hearly with ⟨_,hs⟩|⟨hb,_⟩
    · rcases hs with ⟨hv,_⟩|⟨hv,_⟩|⟨_,hv2⟩ <;> omega
    · exact hb
  have hBtrace := hsecond hB12
  have hupper : B.tail.headD 0≤15 :=
    upper_second_existing _ _ _ _ _ _ hBtrace.2.2.2.1
  have hphysical : PhaseFifteenHeadTwelveSecond Q V := by
    rcases hpaired with ⟨hb10,_⟩|⟨_,hp⟩
    · omega
    · exact hp
  have hXr : exitCarry V.tail.tail.reverse 0=0 := by
    have hs := hphysical.2
    rcases hs with ⟨hv,_,_,_,_,_⟩|⟨hv,_,_,_,_,_⟩|
      ⟨_,_,hc0,_,_,_⟩|⟨_,hv2,_,_,_,_⟩
    · omega
    · omega
    · exact hc0
    · omega
  have hVword := word_six_fourteen_existing V hVhead hVsecond
  have ht := htrace
  rcases ht with ⟨hends,h16,_,_,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_,_,_,_,_,_⟩
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  have hactual14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at hactual14
  have hU : bounded (Q 14) := by
    intro y hy
    exact hactual14.1 y (List.mem_append_left _ hy)
  cases hXeq : V.tail.tail with
  | nil =>
    have he : (0 : Nat)=7+c := by
      simpa only [hXeq,List.headD_nil] using hthird
    omega
  | cons v E =>
    have hvform : v=7+c := by
      simpa only [hXeq,List.headD_cons] using hthird
    have hv : v=7 ∨ v=8 := by omega
    have hVactual : V=6::14::v::E := by simpa only [hXeq] using hVword
    have hVbound : bounded (6::14::v::E) := by
      rw [←hVactual]
      exact hV
    have hVr : exitCarry (v::E).reverse 0=0 := by simpa only [hXeq] using hXr
    have hUform : Q 14=aligned (6::14::v::E) 0 0 := by
      change Q 14=aligned V 0 0 at hrow14
      exact hrow14.trans (congrArg (fun W : List Nat => aligned W 0 0) hVactual)
    obtain ⟨hv7,hBsecond,hEcarry⟩ :=
      phase14_six_fourteen_seven_eight_second
        v E (Q 14) B hv hVbound hVr hU hUform hBtrace.1 hmap hupper
    have hc0 : c=0 := by omega
    have hactualthird : (Q 13).tail.tail.headD 0=7 := by
      rw [hrow13]
      change V.tail.tail.headD 0=7
      rw [hXeq]
      exact hv7
    exact ⟨B,hc0,hactualthird,hrow15,hmap,hB12,by omega,hBtrace⟩

#print axioms phase12_eleven_fourteen_eight_third
#print axioms phase14_six_fourteen_seven_eight_second
#print axioms returning_phase12_eight_tail_zero_second_states
end UniformCapLeftTailDynamics.PhaseElevenEightTailZero
