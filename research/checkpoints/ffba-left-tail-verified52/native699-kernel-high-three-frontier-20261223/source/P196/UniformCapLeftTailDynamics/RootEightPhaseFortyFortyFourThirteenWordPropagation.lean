import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixSevenSmallTailSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete

/-! Complete later residual maps for the positive thirteen branch.
Every suffix and terminal marker is retained. SOURCE_ONLY_UNCOMPILED. -/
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
namespace PhaseFortyFortyFourThirteenWordPropagation

theorem positive_thirteen_aligned_suffix
    (P J : List Nat) (c : Nat) (hP : bounded P) (hJ : bounded J) (hc : c≤1)
    (hJword : J=aligned ((6+c)::P) 1 1) :
    ∃ b M, b=exitCarry P.reverse 1 ∧ b≤1 ∧
      M=aligned P 0 1 ∧ bounded M ∧
      J=(13+2*c+b)::M ∧ exitCarry J.reverse 1=1 := by
  let b := exitCarry P.reverse 1
  have hb : b≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  let M := aligned P 0 1
  have hq : (6+c+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+c+1)%10=7+c := by
    rw [Nat.mod_eq_of_lt (show 6+c+1<10 by omega)]
    omega
  have hmb : (6+c+b)%10=6+c+b := Nat.mod_eq_of_lt (by omega)
  have hadd : (7+c)+(6+c+b)=13+2*c+b := by omega
  have hJshape : J=(13+2*c+b)::M := by
    simpa only [aligned_cons,hq,hm,hmb,hadd,b,M] using hJword
  have hM : bounded M := by
    intro x hx
    apply hJ x
    rw [hJshape]
    exact List.mem_cons_of_mem _ hx
  have hr : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hquot : (13+2*c+b+exitCarry M.reverse 1)/10=1 := by omega
  have hJr : exitCarry J.reverse 1=1 := by
    simp only [hJshape,List.reverse_cons,exit_append,exitCarry,hquot]
  exact ⟨b,M,rfl,hb,rfl,hM,hJshape,hJr⟩

theorem phase40_thirteen_scan_prefix
    (J : List Nat) (hJr : exitCarry J.reverse 1=1) :
    phase40Prefix (2::14::1::7::J)=
      10::7::6::8::paddedScan J 0 1 8 4 := by
  change paddedScan (2::14::1::7::J) 1 1
    (7+exitCarry (2::14::1::7::J).reverse 1) 4=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,hJr,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase40_thirteen_image_reverse_one
    (M F : List Nat) (c b : Nat) (hF : bounded F) (hc : c≤1) (hb : b≤1)
    (hmap : F++[10]=paddedScan ((13+2*c+b)::M) 0 1 8 4) :
    ∃ F1, F=(11+2*c+b)::F1 ∧ bounded F1 ∧
      F1++[10]=paddedScan M 1 1
        ((13+2*c+b+exitCarry M.reverse 1)%10) 4 ∧
      exitCarry F.reverse 1=1 := by
  have hq : (13+2*c+b)/10=1 := by omega
  have hm : (13+2*c+b)%10=3+2*c+b := by omega
  have hadd : (3+2*c+b)+8=11+2*c+b := by omega
  have hhead : (F++[10]).headD 0=11+2*c+b := by
    have he := congrArg (fun X : List Nat => X.headD 0) hmap
    simpa only [padded_scan_cons,List.headD_cons,Nat.add_zero,hm,hadd] using he
  obtain ⟨F1,hFshape⟩ := head_before_terminal F (11+2*c+b) 10 hhead (by omega)
  have hF1 : bounded F1 := by
    intro x hx
    apply hF x
    rw [hFshape]
    exact List.mem_cons_of_mem _ hx
  have htail : F1++[10]=paddedScan M 1 1
      ((13+2*c+b+exitCarry M.reverse 1)%10) 4 := by
    have he := hmap
    rw [hFshape] at he
    exact (List.cons.inj (by simpa only [List.cons_append,padded_scan_cons,
      Nat.add_zero,hq,hm,hadd] using he)).2
  have hr : exitCarry F1.reverse 1≤1 := exit_bound F1.reverse 1 (by decide)
    (fun x hx => hF1 x (List.mem_reverse.mp hx))
  have hquot : (11+2*c+b+exitCarry F1.reverse 1)/10=1 := by omega
  have hFr : exitCarry F.reverse 1=1 := by
    simp only [hFshape,List.reverse_cons,exit_append,exitCarry,hquot]
  exact ⟨F1,hFshape,hF1,htail,hFr⟩

theorem phase42_thirteen_aligned_prefix
    (F : List Nat) (hFr : exitCarry F.reverse 1=1) :
    aligned (10::7::6::8::F) 1 1=
      1::15::12::17::aligned F 0 1 := by
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hFr,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase42_thirteen_scan_prefix
    (G : List Nat) (hG : bounded G) :
    phase42Prefix (1::15::12::17::G)=
      6::7::9::11::paddedScan G 1 0 (7+exitCarry G.reverse 0) 2 := by
  have hr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hq : (17+exitCarry G.reverse 0)/10=1 := by omega
  have hm : (17+exitCarry G.reverse 0)%10=7+exitCarry G.reverse 0 := by omega
  change paddedScan (1::15::12::17::G) 0 0
    (5+exitCarry (1::15::12::17::G).reverse 0) 2=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,hq,hm,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase44_thirteen_aligned_prefix
    (K : List Nat) (hK : bounded K) :
    aligned (6::7::9::11::K) 0 0=
      12::15::9::(2+exitCarry K.reverse 0)::aligned K 1 0 := by
  have hr : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hq : (11+exitCarry K.reverse 0)/10=1 := by omega
  have hm : (11+exitCarry K.reverse 0)%10=1+exitCarry K.reverse 0 := by omega
  have hadd : 1+(1+exitCarry K.reverse 0)=2+exitCarry K.reverse 0 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hq,hm,hadd,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase44_thirteen_scan_prefix
    (L : List Nat) (k : Nat) (hL : bounded L) (hk : k≤1) :
    phase44Prefix (12::15::9::(2+k)::L)=
      8::9::5::(12+k)::paddedScan L 0 0 (2+k+exitCarry L.reverse 0) 8 := by
  have hr : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hq : (2+k+exitCarry L.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+k+exitCarry L.reverse 0)%10=2+k+exitCarry L.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hq1 : (2+k+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm1 : (2+k+1)%10=3+k := by
    rw [Nat.mod_eq_of_lt (show 2+k+1<10 by omega)]
    omega
  have hout : (3+k)+9=12+k := by omega
  change paddedScan (12::15::9::(2+k)::L) 1 0
    (4+exitCarry (12::15::9::(2+k)::L).reverse 0) 8=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq1,hm1,hout,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

#print axioms positive_thirteen_aligned_suffix
#print axioms phase40_thirteen_scan_prefix
#print axioms phase40_thirteen_image_reverse_one
#print axioms phase42_thirteen_aligned_prefix
#print axioms phase42_thirteen_scan_prefix
#print axioms phase44_thirteen_aligned_prefix
#print axioms phase44_thirteen_scan_prefix
end PhaseFortyFortyFourThirteenWordPropagation
end UniformCapLeftTailDynamics
