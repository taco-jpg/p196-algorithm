import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtySixTenSixWordPropagation

/-! Carry consequences for the SAME complete phase36/38 residual words.
The two cases are symbolic bounded-carry arguments, not a finite census.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtyEightTenSixCarryCoupling

theorem head_before_terminal
    (A : List Nat) (b z : Nat)
    (hh : (A++[z]).headD 0=b) (hne : b≠z) :
    ∃ B, A=b::B := by
  cases A with
  | nil =>
    have hb : z=b := by
      simpa only [List.nil_append,List.headD_cons] using hh
    exact False.elim (hne hb.symm)
  | cons a B =>
    have hab : a=b := by
      simpa only [List.cons_append,List.headD_cons] using hh
    exact ⟨B,by rw [hab]⟩

theorem phase36_seven_suffix_reverse_one
    (B U E : List Nat) (hB : bounded B) (hU : bounded U) (hE : bounded E)
    (hUword : U=aligned (7::B) 1 1)
    (hmap : E++[4]=paddedScan U 1 0 (3+exitCarry U.reverse 0) 2) :
    exitCarry E.reverse 0=1 := by
  let q := exitCarry B.reverse 1
  have hq : q≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  let F := aligned B 0 1
  have hm7 : (7+q)%10=7+q := Nat.mod_eq_of_lt (by omega)
  have hadd : 8+(7+q)=15+q := by omega
  have hUshape : U=(15+q)::F := by
    simpa only [aligned_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hm7,hadd,q,F] using hUword
  have hF : bounded F := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem _ hx
  have hf : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hquot : (15+q+exitCarry F.reverse 0)/10=1 := by omega
  have hUr : exitCarry U.reverse 0=1 := by
    simp only [hUshape,List.reverse_cons,exit_append,exitCarry,hquot]
  have hm : (15+q+1)%10=6+q := by omega
  have hout : (6+q)+4=10+q := by omega
  have hh : (E++[4]).headD 0=10+q := by
    have he := congrArg (fun X : List Nat => X.headD 0) hmap
    rw [hUr,hUshape] at he
    simpa only [padded_scan_cons,List.headD_cons,Nat.reduceAdd,hm,hout] using he
  obtain ⟨C,hEshape⟩ := head_before_terminal E (10+q) 4 hh (by omega)
  have hC : bounded C := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem _ hx
  have hc : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hqE : (10+q+exitCarry C.reverse 0)/10=1 := by omega
  simp only [hEshape,List.reverse_cons,exit_append,exitCarry,hqE]

theorem phase36_fifteen_suffix_reverse_zero
    (B U E : List Nat) (hB : bounded B) (hU : bounded U) (hE : bounded E)
    (hUword : U=aligned (15::B) 1 1)
    (hmap : E++[4]=paddedScan U 1 0 (4+exitCarry U.reverse 0) 2) :
    exitCarry E.reverse 0=0 := by
  let q := exitCarry B.reverse 1
  have hq : q≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  let F := aligned B 1 1
  have hm15 : (15+q)%10=5+q := by omega
  have hadd : 6+(5+q)=11+q := by omega
  have hUshape : U=(11+q)::F := by
    simpa only [aligned_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hm15,hadd,q,F] using hUword
  have hF : bounded F := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem _ hx
  have hf : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hquot : (11+q+exitCarry F.reverse 0)/10=1 := by omega
  have hUr : exitCarry U.reverse 0=1 := by
    simp only [hUshape,List.reverse_cons,exit_append,exitCarry,hquot]
  have hm : (11+q+1)%10=2+q := by omega
  have hout : (2+q)+5=7+q := by omega
  have hh : (E++[4]).headD 0=7+q := by
    have he := congrArg (fun X : List Nat => X.headD 0) hmap
    rw [hUr,hUshape] at he
    simpa only [padded_scan_cons,List.headD_cons,Nat.reduceAdd,hm,hout] using he
  obtain ⟨C,hEshape⟩ := head_before_terminal E (7+q) 4 hh (by omega)
  have hC : bounded C := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem _ hx
  have hc : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hqE : (7+q+exitCarry C.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  simp only [hEshape,List.reverse_cons,exit_append,exitCarry,hqE]

theorem phase38_coupled_aligned_prefix
    (E : List Nat) (d : Nat) (hd : d≤1)
    (hEr : exitCarry E.reverse 0=d) :
    aligned (6::6::8::(8-d)::E) 0 0 =
      12::12::16::(16-d)::aligned E 0 0 := by
  have hadd : 8-d+d=8 := by omega
  have hq : (8-d)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8-d)%10=8-d := Nat.mod_eq_of_lt (by omega)
  have hout : (8-d)+8=16-d := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hEr,hadd,hq,hm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hout]

theorem phase38_coupled_scan_prefix
    (H : List Nat) (d : Nat) (hH : bounded H) (hd : d≤1) :
    paddedScan (12::12::16::(16-d)::H) 1 0
        (7+exitCarry (12::12::16::(16-d)::H).reverse 0) 8 =
      11::6::10::(14-d)::
        paddedScan H 1 0 (6-d+exitCarry H.reverse 0) 8 := by
  have hs : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hH a (List.mem_reverse.mp ha))
  have hq : (16-d+exitCarry H.reverse 0)/10=1 := by omega
  have hm : (16-d+exitCarry H.reverse 0)%10=6-d+exitCarry H.reverse 0 := by omega
  have hq1 : (16-d+1)/10=1 := by omega
  have hm1 : (16-d+1)%10=7-d := by omega
  have hout : (7-d)+7=14-d := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq1,hm1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hout]

#print axioms head_before_terminal
#print axioms phase36_seven_suffix_reverse_one
#print axioms phase36_fifteen_suffix_reverse_zero
#print axioms phase38_coupled_aligned_prefix
#print axioms phase38_coupled_scan_prefix
end PhaseThirtyThirtyEightTenSixCarryCoupling
end UniformCapLeftTailDynamics
