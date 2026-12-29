import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightTenSixCarryCoupling

/-! The complete phase49--53 maps couple the SAME second-eight suffix
to its phase51 source. The physical reverse-one zero port forces both
named residual carries to one. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortySixFiftyComplete PhaseFiftyOneFiftyThreeComplete
open PhaseThirtyThirtyEightTenSixCarryCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyNineFiftyThreeSevenEightSources

theorem phase49_seven_eight_aligned_prefix
    (H : List Nat) (hH : bounded H) :
    aligned (7::8::H) 1 0=
      15::(16+exitCarry H.reverse 0)::aligned H 0 0 := by
  have hr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hq : (8+exitCarry H.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+exitCarry H.reverse 0)%10=8+exitCarry H.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hadd : 8+(8+exitCarry H.reverse 0)=16+exitCarry H.reverse 0 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hq,hm,hadd,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase50_seven_eight_scan_prefix
    (N : List Nat) (r : Nat) (hN : bounded N) (hr : r≤1) :
    phase50Prefix (15::(16+r)::N)=
      7::(13+r)::paddedScan N 1 0 (6+r+exitCarry N.reverse 0) 8 := by
  have hn : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hq : (16+r+exitCarry N.reverse 0)/10=1 := by omega
  have hm : (16+r+exitCarry N.reverse 0)%10=6+r+exitCarry N.reverse 0 := by omega
  have hqlo : (16+r+1)/10=1 := by omega
  have hmlo : (16+r+1)%10=7+r := by omega
  have hout : (7+r)+6=13+r := by omega
  change paddedScan (15::(16+r)::N) 0 0
    (1+exitCarry (15::(16+r)::N).reverse 0) 8=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,hq,hm,
    hqlo,hmlo,hout,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase51_seven_high_aligned_prefix
    (E : List Nat) (r : Nat) (hE : bounded E) (hr : r≤1) :
    aligned (7::(13+r)::E) 0 1=
      15::(6+2*r+exitCarry E.reverse 1)::aligned E 1 1 := by
  have he : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hq : (13+r+exitCarry E.reverse 1)/10=1 := by omega
  have hm : (13+r+exitCarry E.reverse 1)%10=3+r+exitCarry E.reverse 1 := by omega
  have hqlo : (13+r)/10=1 := by omega
  have hmlo : (13+r)%10=3+r := by omega
  have hadd : (3+r)+(3+r+exitCarry E.reverse 1)=6+2*r+exitCarry E.reverse 1 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hq,hm,
    hqlo,hmlo,hadd,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase52_seven_eight_scan_prefix
    (M : List Nat) (r z : Nat) (hM : bounded M) (hr : r≤1) (hz : z≤1) :
    phase52Prefix (15::(6+2*r+z)::M)=
      9::(((6+2*r+z+1)%10)+(5+(6+2*r+z+exitCarry M.reverse 1)/10))::
        paddedScan M ((6+2*r+z+1)/10) 1
          ((6+2*r+z+exitCarry M.reverse 1)%10) 4 := by
  have hm : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have htail : (6+2*r+z+exitCarry M.reverse 1)/10≤1 := by omega
  have hq : (15+(6+2*r+z+exitCarry M.reverse 1)/10)/10=1 := by omega
  have hrem : (15+(6+2*r+z+exitCarry M.reverse 1)/10)%10=
      5+(6+2*r+z+exitCarry M.reverse 1)/10 := by omega
  change paddedScan (15::(6+2*r+z)::M) 1 1
    (2+exitCarry (15::(6+2*r+z)::M).reverse 1) 4=_
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,hq,hrem,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem reverse_one_zero_terminal_head_le
    (S : List Nat) (hSr : exitCarry S.reverse 1=0) :
    (S++[10]).headD 0≤9 := by
  cases S with
  | nil =>
    have hbad : (1 : Nat)=0 := hSr
    omega
  | cons a A =>
    have hq : (a+exitCarry A.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    have ha : a≤9 := by omega
    simpa only [List.cons_append,List.headD_cons] using ha

private theorem phase52_seven_eight_scalar
    (r z s : Nat) (hr : r≤1) (hz : z≤1) (hs : s≤1)
    (hhead : (6+2*r+z+1)%10+(5+(6+2*r+z+s)/10)≤9) :
    r=1 ∧ z=1 := by
  have hb : 6+2*r+z≤9 := by omega
  by_cases hmax : 6+2*r+z=9
  · constructor <;> omega
  · have hsmall : 6+2*r+z≤8 := by omega
    have hq : (6+2*r+z+s)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (6+2*r+z+1)%10=6+2*r+z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at hhead
    omega

theorem phase52_seven_eight_carry_forced
    (M S : List Nat) (r z : Nat)
    (hM : bounded M) (hS : bounded S) (hr : r≤1) (hz : z≤1)
    (hmap : phase52Prefix (15::(6+2*r+z)::M)=(9::S)++[10])
    (hSr : exitCarry S.reverse 1=0) :
    r=1 ∧ z=1 ∧ ∃ s F,
      s=exitCarry M.reverse 1 ∧ s≤1 ∧ S=(5+s)::F ∧ bounded F ∧
      F++[10]=paddedScan M 1 1 ((9+s)%10) 4 ∧
      exitCarry ((5+s)::F).reverse 1=0 := by
  have hprefix := phase52_seven_eight_scan_prefix M r z hM hr hz
  have hcut : S++[10]=
      (((6+2*r+z+1)%10)+(5+(6+2*r+z+exitCarry M.reverse 1)/10))::
        paddedScan M ((6+2*r+z+1)/10) 1
          ((6+2*r+z+exitCarry M.reverse 1)%10) 4 := by
    have he : 9::(S++[10])=
        9::(((6+2*r+z+1)%10)+(5+(6+2*r+z+exitCarry M.reverse 1)/10))::
          paddedScan M ((6+2*r+z+1)/10) 1
            ((6+2*r+z+exitCarry M.reverse 1)%10) 4 := by
      simpa only [List.cons_append] using hmap.symm.trans hprefix
    exact (List.cons.inj he).2
  have hm : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hhead : (6+2*r+z+1)%10+(5+(6+2*r+z+exitCarry M.reverse 1)/10)≤9 := by
    have he := congrArg (fun X : List Nat => X.headD 0) hcut
    have hh : (S++[10]).headD 0=
        (6+2*r+z+1)%10+(5+(6+2*r+z+exitCarry M.reverse 1)/10) := by
      simpa only [List.headD_cons] using he
    rw [← hh]
    exact reverse_one_zero_terminal_head_le S hSr
  have hBoth : r=1 ∧ z=1 :=
    phase52_seven_eight_scalar r z (exitCarry M.reverse 1) hr hz hm hhead
  let s := exitCarry M.reverse 1
  have hs : s≤1 := hm
  have hdiv : (9+s)/10=s := by omega
  have hcutNew : S++[10]=(5+s)::paddedScan M 1 1 ((9+s)%10) 4 := by
    simpa only [hBoth.1,hBoth.2,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add,hdiv,s] using hcut
  have hheadNew : (S++[10]).headD 0=5+s := by
    simpa only [List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hcutNew
  have hne : 5+s≠10 := by omega
  have hSplit : ∃ F : List Nat, S=(5+s)::F :=
    head_before_terminal S (5+s) 10 hheadNew hne
  obtain ⟨F,hSshape⟩ := hSplit
  have hF : bounded F := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem _ hx
  have hFmap : F++[10]=paddedScan M 1 1 ((9+s)%10) 4 := by
    have he := hcutNew
    rw [hSshape] at he
    exact (List.cons.inj (by simpa only [List.cons_append] using he)).2
  have hReverse : exitCarry ((5+s)::F).reverse 1=0 := by
    simpa only [hSshape] using hSr
  exact ⟨hBoth.1,hBoth.2,s,F,rfl,hs,hSshape,hF,hFmap,hReverse⟩

#print axioms phase49_seven_eight_aligned_prefix
#print axioms phase50_seven_eight_scan_prefix
#print axioms phase51_seven_high_aligned_prefix
#print axioms phase52_seven_eight_scan_prefix
#print axioms reverse_one_zero_terminal_head_le
#print axioms phase52_seven_eight_scalar
#print axioms phase52_seven_eight_carry_forced
end PhaseFortyNineFiftyThreeSevenEightSources
end UniformCapLeftTailDynamics
