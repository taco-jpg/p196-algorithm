import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixSevenSmallTailSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenLaterSources

/-! Complete reflected-one residuals for the positive-thirteen late word.
All source words and terminal-four maps remain coupled. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyEightTenSixCarryCoupling
open PhaseFortyThreeSevenLaterSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortySixFortyNineThirteenWordPropagation

theorem phase46_thirteen_complete_suffix
    (A N Z : List Nat) (k : Nat)
    (hA : bounded A) (hN : bounded N) (hZ : bounded Z) (hk : k≤1)
    (hNword : N=aligned (5::(12+k)::A) 0 1)
    (hZword : Z=sevenPhase46Residual N 1 0) :
    ∃ a M V,
      a=exitCarry A.reverse 1 ∧ a≤1 ∧ M=aligned A 1 1 ∧ bounded M ∧
      N=11::(4+2*k+a)::M ∧ exitCarry N.reverse 1=1 ∧
      V=paddedScan M 0 1 (4+2*k+a+exitCarry M.reverse 1) 4 ∧ bounded V ∧
      Z=11::(6+2*k+a)::V := by
  let a := exitCarry A.reverse 1
  have ha : a≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  let M := aligned A 1 1
  have hqa : (12+k+a)/10=1 := by omega
  have hma : (12+k+a)%10=2+k+a := by omega
  have hq : (12+k)/10=1 := by omega
  have hm : (12+k)%10=2+k := by omega
  have hadd : (2+k)+(2+k+a)=4+2*k+a := by omega
  have hNshape : N=11::(4+2*k+a)::M := by
    simpa only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
      Nat.add_zero,hqa,hma,hq,hm,hadd,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,a,M] using hNword
  have hM : bounded M := by
    intro x hx
    apply hN x
    rw [hNshape]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hr : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have htailq : (4+2*k+a+exitCarry M.reverse 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have htailm : (4+2*k+a+exitCarry M.reverse 1)%10=
      4+2*k+a+exitCarry M.reverse 1 := Nat.mod_eq_of_lt (by omega)
  have hNr : exitCarry N.reverse 1=1 := by
    simp only [hNshape,List.reverse_cons,exit_append,exitCarry,htailq,
      Nat.add_zero,Nat.reduceDiv]
  have hZmap : Z=paddedScan N 1 1 9 4 := by
    change Z=paddedScan N 1 1 (6+2*1+0+exitCarry N.reverse 1) 4 at hZword
    simpa only [hNr,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hZword
  let V := paddedScan M 0 1 (4+2*k+a+exitCarry M.reverse 1) 4
  have hlowq : (4+2*k+a+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hlowm : (4+2*k+a+1)%10=5+2*k+a := by
    rw [Nat.mod_eq_of_lt (show 4+2*k+a+1<10 by omega)]
    omega
  have hout : (5+2*k+a)+1=6+2*k+a := by omega
  have hZshape : Z=11::(6+2*k+a)::V := by
    simpa only [hNshape,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      htailq,htailm,hlowq,hlowm,hout,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,V] using hZmap
  have hV : bounded V := by
    intro x hx
    apply hZ x
    rw [hZshape]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  exact ⟨a,M,V,rfl,ha,rfl,hM,hNshape,hNr,rfl,hV,hZshape⟩

theorem phase48_thirteen_complete_head
    (V Z Y H : List Nat) (k a : Nat)
    (hV : bounded V) (hY : bounded Y) (hH : bounded H)
    (hk : k≤1) (ha : a≤1)
    (hZword : Z=11::(6+2*k+a)::V)
    (hYword : Y=aligned Z 1 1)
    (hmap : H++[4]=sevenPhase48Residual Y 14) :
    ∃ t Y1 H1,
      t=exitCarry ((6+2*k+a)::V).reverse 1 ∧ t≤1 ∧
      Y1=aligned ((6+2*k+a)::V) 1 1 ∧ bounded Y1 ∧
      Y=(3+t)::Y1 ∧ exitCarry Y.reverse 0=0 ∧
      H=(8+t)::H1 ∧ bounded H1 ∧
      H1++[4]=paddedScan Y1 0 1 (3+t+exitCarry Y1.reverse 1) 2 ∧
      (t=1 → k=1 ∧ a=1 ∧ exitCarry V.reverse 1=1) := by
  let v := exitCarry V.reverse 1
  have hv : v≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  let t := exitCarry ((6+2*k+a)::V).reverse 1
  have htdef : t=(6+2*k+a+v)/10 := by
    simp only [t,List.reverse_cons,exit_append,exitCarry,v]
  have ht : t≤1 := by omega
  let Y1 := aligned ((6+2*k+a)::V) 1 1
  have hm : (11+t)%10=1+t := by omega
  have hadd : 2+(1+t)=3+t := by omega
  have hYshape : Y=(3+t)::Y1 := by
    simpa only [hZword,aligned_cons,hm,hadd,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,t,Y1] using hYword
  have hY1 : bounded Y1 := by
    intro x hx
    apply hY x
    rw [hYshape]
    exact List.mem_cons_of_mem _ hx
  have hyr0 : exitCarry Y1.reverse 0≤1 := exit_bound Y1.reverse 0 (by decide)
    (fun x hx => hY1 x (List.mem_reverse.mp hx))
  have hqy : (3+t+exitCarry Y1.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hYr : exitCarry Y.reverse 0=0 := by
    simp only [hYshape,List.reverse_cons,exit_append,exitCarry,hqy]
  have hHmap : H++[4]=paddedScan Y 1 1 4 2 := by
    change H++[4]=paddedScan Y 1 1 ((14+exitCarry Y.reverse 0)%10) 2 at hmap
    simpa only [hYr,Nat.add_zero,Nat.reduceMod] using hmap
  have hlowq : (3+t+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hlowm : (3+t+1)%10=4+t := by
    rw [Nat.mod_eq_of_lt (show 3+t+1<10 by omega)]
    omega
  have hout : (4+t)+4=8+t := by omega
  have hHhead : (H++[4]).headD 0=8+t := by
    have he := congrArg (fun X : List Nat => X.headD 0) hHmap
    rw [hYshape] at he
    simpa only [padded_scan_cons,List.headD_cons,hlowm,hout] using he
  obtain ⟨H1,hHshape⟩ := head_before_terminal H (8+t) 4 hHhead (by omega)
  have hH1 : bounded H1 := by
    intro x hx
    apply hH x
    rw [hHshape]
    exact List.mem_cons_of_mem _ hx
  have hyr1 : exitCarry Y1.reverse 1≤1 := exit_bound Y1.reverse 1 (by decide)
    (fun x hx => hY1 x (List.mem_reverse.mp hx))
  have hrem : (3+t+exitCarry Y1.reverse 1)%10=3+t+exitCarry Y1.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have htail : H1++[4]=paddedScan Y1 0 1 (3+t+exitCarry Y1.reverse 1) 2 := by
    have he := hHmap
    rw [hYshape,hHshape] at he
    exact (List.cons.inj (by simpa only [List.cons_append,padded_scan_cons,
      hlowq,hlowm,hout,hrem] using he)).2
  have hOne : t=1 → k=1 ∧ a=1 ∧ exitCarry V.reverse 1=1 := by
    intro ht1
    have hv1 : v=1 := by omega
    exact ⟨by omega,by omega,hv1⟩
  exact ⟨t,Y1,H1,rfl,ht,rfl,hY1,hYshape,hYr,hHshape,hH1,htail,hOne⟩

#print axioms phase46_thirteen_complete_suffix
#print axioms phase48_thirteen_complete_head
end PhaseFortySixFortyNineThirteenWordPropagation
end UniformCapLeftTailDynamics
