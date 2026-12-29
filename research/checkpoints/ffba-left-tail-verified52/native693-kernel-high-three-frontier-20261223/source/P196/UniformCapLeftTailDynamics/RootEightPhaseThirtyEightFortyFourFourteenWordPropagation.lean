import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCoupling
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete

/-! Complete residual maps for the zero phase32-carry case.
All suffixes and terminal markers are retained. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyEightTenSixCarryCoupling
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyEightFortyFourFourteenWordPropagation

theorem phase36_fifteen_image_head
    (B U E : List Nat) (hB : bounded B) (hU : bounded U) (hE : bounded E)
    (hUword : U=aligned (15::B) 1 1)
    (hmap : E++[4]=paddedScan U 1 0 (4+exitCarry U.reverse 0) 2) :
    ∃ (q : Nat) (C : List Nat), q≤1 ∧ bounded C ∧ E=(7+q)::C := by
  let q := exitCarry B.reverse 1
  have hq : q≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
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
  exact ⟨q,C,hq,hC,hEshape⟩

theorem phase38_fourteen_residual_reverse_one
    (C H S : List Nat) (q : Nat)
    (hC : bounded C) (hH : bounded H) (hS : bounded S) (hq : q≤1)
    (hHword : H=aligned ((7+q)::C) 0 0)
    (hSword : S=paddedScan H 1 0 (6+exitCarry H.reverse 0) 8) :
    exitCarry S.reverse 1=1 := by
  let c := exitCarry C.reverse 0
  have hc : c≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let F := aligned C 0 0
  have hq7 : (7+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm7 : (7+q)%10=7+q := Nat.mod_eq_of_lt (by omega)
  have hm7c : (7+q+c)%10=7+q+c := Nat.mod_eq_of_lt (by omega)
  have hadd : (7+q)+(7+q+c)=14+2*q+c := by omega
  have hHshape : H=(14+2*q+c)::F := by
    simpa only [aligned_cons,Nat.add_zero,hq7,hm7,hm7c,hadd,c,F] using hHword
  have hF : bounded F := by
    intro x hx
    apply hH x
    rw [hHshape]
    exact List.mem_cons_of_mem _ hx
  have hf : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hquot : (14+2*q+c+exitCarry F.reverse 0)/10=1 := by omega
  have hHr : exitCarry H.reverse 0=1 := by
    simp only [hHshape,List.reverse_cons,exit_append,exitCarry,hquot]
  have hmod : (14+2*q+c+1)%10=5+2*q+c := by omega
  have hout : (5+2*q+c)+7=12+2*q+c := by omega
  have hh : S.headD 0=12+2*q+c := by
    have he := congrArg (fun X : List Nat => X.headD 0) hSword
    rw [hHr,hHshape] at he
    simpa only [padded_scan_cons,List.headD_cons,Nat.reduceAdd,hmod,hout] using he
  cases S with
  | nil =>
    simp only [List.headD] at hh
    omega
  | cons s S1 =>
    have hs : s=12+2*q+c := by simpa only [List.headD_cons] using hh
    have hS1 : bounded S1 := by
      intro x hx
      exact hS x (List.mem_cons_of_mem _ hx)
    have hr : exitCarry S1.reverse 1≤1 := exit_bound S1.reverse 1 (by decide)
      (fun x hx => hS1 x (List.mem_reverse.mp hx))
    have hquotS : (s+exitCarry S1.reverse 1)/10=1 := by omega
    simp only [List.reverse_cons,exit_append,exitCarry,hquotS]

theorem phase40_fourteen_aligned_prefix
    (S : List Nat) (hSr : exitCarry S.reverse 1=1) :
    aligned (11::6::10::14::S) 0 1=
      2::14::1::10::aligned S 1 1 := by
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hSr,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase40_fourteen_scan_prefix
    (J : List Nat) (hJ : bounded J) :
    phase40Prefix (2::14::1::10::J)=
      10::7::6::2::paddedScan J 1 1 (exitCarry J.reverse 1) 4 := by
  have hr : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hq : (10+exitCarry J.reverse 1)/10=1 := by omega
  have hm : (10+exitCarry J.reverse 1)%10=exitCarry J.reverse 1 := by omega
  change paddedScan (2::14::1::10::J) 1 1
    (7+exitCarry (2::14::1::10::J).reverse 1) 4=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase42_fourteen_aligned_prefix
    (F : List Nat) (hF : bounded F) :
    aligned (10::7::6::2::F) 1 1=
      1::15::12::(4+exitCarry F.reverse 1)::aligned F 0 1 := by
  have hr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hq : (2+exitCarry F.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+exitCarry F.reverse 1)%10=2+exitCarry F.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hout : 2+(2+exitCarry F.reverse 1)=4+exitCarry F.reverse 1 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hout,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase42_fourteen_scan_prefix
    (G : List Nat) (f : Nat) (hG : bounded G) (hf : f≤1) :
    phase42Prefix (1::15::12::(4+f)::G)=
      6::7::9::(7+f)::
        paddedScan G 0 0 (4+f+exitCarry G.reverse 0) 2 := by
  have hr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hq : (4+f+exitCarry G.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+f+exitCarry G.reverse 0)%10=4+f+exitCarry G.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hq1 : (4+f+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm1 : (4+f+1)%10=5+f := by
    rw [Nat.mod_eq_of_lt (show 4+f+1<10 by omega)]
    omega
  have hout : (5+f)+2=7+f := by omega
  change paddedScan (1::15::12::(4+f)::G) 0 0
    (5+exitCarry (1::15::12::(4+f)::G).reverse 0) 2=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq1,hm1,hout,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase44_fourteen_aligned_prefix
    (K : List Nat) (f : Nat) (hK : bounded K) (hf : f≤1) :
    aligned (6::7::9::(7+f)::K) 0 0=
      12::14::18::(14+2*f+exitCarry K.reverse 0)::aligned K 0 0 := by
  have hr : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hq : (7+f+exitCarry K.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+f+exitCarry K.reverse 0)%10=7+f+exitCarry K.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hq0 : (7+f)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm0 : (7+f)%10=7+f := Nat.mod_eq_of_lt (by omega)
  have hout : (7+f)+(7+f+exitCarry K.reverse 0)=
      14+2*f+exitCarry K.reverse 0 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq0,hm0,hout,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase44_fourteen_scan_prefix
    (L : List Nat) (q : Nat) (hL : bounded L) (hq0 : 14≤q) (hq1 : q≤17) :
    phase44Prefix (12::14::18::q::L)=
      8::8::14::q::paddedScan L 1 0 (q-10+exitCarry L.reverse 0) 8 := by
  have hr : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (q+exitCarry L.reverse 0)/10=1 := by omega
  have hm : (q+exitCarry L.reverse 0)%10=q-10+exitCarry L.reverse 0 := by omega
  have hq2 : (q+1)/10=1 := by omega
  have hm2 : (q+1)%10=q-9 := by omega
  have hout : (q-9)+9=q := by omega
  change paddedScan (12::14::18::q::L) 1 0
    (4+exitCarry (12::14::18::q::L).reverse 0) 8=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq2,hm2,hout,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

#print axioms phase36_fifteen_image_head
#print axioms phase38_fourteen_residual_reverse_one
#print axioms phase40_fourteen_aligned_prefix
#print axioms phase40_fourteen_scan_prefix
#print axioms phase42_fourteen_aligned_prefix
#print axioms phase42_fourteen_scan_prefix
#print axioms phase44_fourteen_aligned_prefix
#print axioms phase44_fourteen_scan_prefix
end PhaseThirtyEightFortyFourFourteenWordPropagation
end UniformCapLeftTailDynamics
