import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCoupling

/-! A complete positive-carry residual step. The actual terminal-four
map is retained, and its second image cell cannot be nine.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyEightTenSixCarryCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtySixSevenSmallTailSources

private theorem four_eleven_image_not_nine
    (m p : Nat) (hm0 : 4≤m) (hm1 : m≤11) (hp : p≤1) :
    (m+1)%10+5+(m+p)/10≠9 ∧ (m+1)%10+5+(m+p)/10≠4 := by
  by_cases hlo : m<9
  · have hq : (m+p)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
    simp only [hq,hr,Nat.add_zero]
    constructor <;> omega
  · by_cases hmid : m=9
    · have hq : (9+p)/10=p := by omega
      simp only [hmid,hq,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
      constructor <;> omega
    · have hq : (m+p)/10=1 := by omega
      have hr : (m+1)%10=m-9 := by omega
      simp only [hq,hr]
      constructor <;> omega

theorem phase36_seven_small_tail_complete
    (B U E : List Nat) (u : Nat)
    (hB : bounded B) (hU : bounded U) (hE : bounded E)
    (hu0 : 2≤u) (hu1 : u≤5)
    (hUword : U=aligned (7::u::B) 1 1)
    (hmap : E++[4]=paddedScan U 1 0 (3+exitCarry U.reverse 0) 2) :
    ∃ M C,
      M=aligned (u::B) 0 1 ∧ bounded M ∧
      E=10::C ∧ bounded C ∧ C≠[] ∧ C.headD 0≠9 ∧
      C++[4]=paddedScan M 1 0 (5+exitCarry M.reverse 0) 2 := by
  let b := exitCarry B.reverse 1
  have hb : b≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have huq : (u+b)/10=0 := Nat.div_eq_of_lt (by omega)
  have hTail : exitCarry (u::B).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,huq,b]
  let M := aligned (u::B) 0 1
  have hUshape : U=15::M := by
    simpa only [aligned_cons,hTail,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,M] using hUword
  have hM : bounded M := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem _ hx
  have hm : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hqU : (15+exitCarry M.reverse 0)/10=1 := by omega
  have hUr : exitCarry U.reverse 0=1 := by
    simp only [hUshape,List.reverse_cons,exit_append,exitCarry,hqU]
  have hh : (E++[4]).headD 0=10 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hmap
    rw [hUr,hUshape] at he
    simpa only [padded_scan_cons,List.headD_cons,Nat.reduceAdd,
      Nat.reduceMod] using he
  obtain ⟨C,hEshape⟩ := head_before_terminal E 10 4 hh (by decide)
  have hC : bounded C := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem _ hx
  have hrem : (15+exitCarry M.reverse 0)%10=5+exitCarry M.reverse 0 := by omega
  have hCmap : C++[4]=paddedScan M 1 0 (5+exitCarry M.reverse 0) 2 := by
    have he := hmap
    rw [hUr,hUshape,hEshape] at he
    exact (List.cons.inj (by simpa only [List.cons_append,padded_scan_cons,
      hrem,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he)).2
  let D := aligned B 0 1
  let m := 2*u+b
  have hulo : u/10=0 := Nat.div_eq_of_lt (by omega)
  have hum : u%10=u := Nat.mod_eq_of_lt (by omega)
  have hubm : (u+b)%10=u+b := Nat.mod_eq_of_lt (by omega)
  have hadd : u+(u+b)=m := by dsimp [m]; omega
  have hMshape : M=m::D := by
    simp only [M,aligned_cons,Nat.add_zero,hulo,hum,hubm,hadd,b,D]
  have hD : bounded D := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem _ hx
  have hm0 : 4≤m := by dsimp [m]; omega
  have hm1 : m≤11 := by dsimp [m]; omega
  let p := exitCarry D.reverse 0
  have hp : p≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hMr : exitCarry M.reverse 0=(m+p)/10 := by
    simp only [hMshape,List.reverse_cons,exit_append,exitCarry,p]
  have hChead : (C++[4]).headD 0=(m+1)%10+5+(m+p)/10 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hCmap
    rw [hMr,hMshape] at he
    simpa only [padded_scan_cons,List.headD_cons,Nat.add_assoc] using he
  have hAvoid := four_eleven_image_not_nine m p hm0 hm1 hp
  obtain ⟨C1,hCshape⟩ := head_before_terminal C
    ((m+1)%10+5+(m+p)/10) 4 hChead hAvoid.2
  have hCne : C≠[] := by
    intro hz
    rw [hCshape] at hz
    cases hz
  have hCnine : C.headD 0≠9 := by
    simpa only [hCshape,List.headD_cons] using hAvoid.1
  exact ⟨M,C,rfl,hM,hEshape,hC,hCne,hCnine,hCmap⟩

theorem phase38_ten_suffix_complete
    (C H S : List Nat) (hC : bounded C) (hH : bounded H) (hS : bounded S)
    (hHword : H=aligned (10::C) 0 0)
    (hSword : S=paddedScan H 1 0 (5+exitCarry H.reverse 0) 8) :
    ∃ c D P,
      c=exitCarry C.reverse 0 ∧ c≤1 ∧ D=aligned C 1 0 ∧ bounded D ∧
      H=c::D ∧ exitCarry H.reverse 0=0 ∧
      P=paddedScan D 0 0 (c+exitCarry D.reverse 0) 8 ∧ bounded P ∧
      S=(6+c)::P ∧ exitCarry S.reverse 1=0 := by
  let c := exitCarry C.reverse 0
  have hc : c≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let D := aligned C 1 0
  have hmod10 : (10+c)%10=c := by omega
  have hHshape : H=c::D := by
    simpa only [aligned_cons,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,
      hmod10,Nat.zero_add,c,D] using hHword
  have hD : bounded D := by
    intro x hx
    apply hH x
    rw [hHshape]
    exact List.mem_cons_of_mem _ hx
  have hd : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hquot : (c+exitCarry D.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hHr : exitCarry H.reverse 0=0 := by
    simp only [hHshape,List.reverse_cons,exit_append,exitCarry,hquot]
  let P := paddedScan D 0 0 (c+exitCarry D.reverse 0) 8
  have hquot1 : (c+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmod1 : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
  have hmod : (c+exitCarry D.reverse 0)%10=c+exitCarry D.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hout : (c+1)+5=6+c := by omega
  have hSshape : S=(6+c)::P := by
    simpa only [hHr,hHshape,padded_scan_cons,hquot1,hmod1,hmod,hout,
      Nat.add_zero,P] using hSword
  have hP : bounded P := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem _ hx
  have hp : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hquotS : (6+c+exitCarry P.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hSr : exitCarry S.reverse 1=0 := by
    simp only [hSshape,List.reverse_cons,exit_append,exitCarry,hquotS]
  exact ⟨c,D,P,rfl,hc,rfl,hD,hHshape,hHr,rfl,hP,hSshape,hSr⟩

theorem phase40_thirteen_aligned_prefix
    (S : List Nat) (hSr : exitCarry S.reverse 1=0) :
    aligned (11::6::10::13::S) 0 1=
      2::14::1::7::aligned S 1 1 := by
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hSr,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

#print axioms four_eleven_image_not_nine
#print axioms phase36_seven_small_tail_complete
#print axioms phase38_ten_suffix_complete
#print axioms phase40_thirteen_aligned_prefix
end PhaseThirtySixSevenSmallTailSources
end UniformCapLeftTailDynamics
