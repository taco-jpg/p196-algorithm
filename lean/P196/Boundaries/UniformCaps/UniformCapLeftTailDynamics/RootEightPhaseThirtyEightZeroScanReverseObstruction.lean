import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import Lean.PrivateName

/-! Complete phase38 scan restrictions for the o17 predecessor alternatives.
The scan keeps its final pad. These are source-only necessary conditions;
there is no original196, First228 or whole returning-orbit conclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "o17_scan_normal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_normal_step))
macro "o17_scan_head_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_lower))
macro "o17_scan_excess_ten_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_excess_ten_step))

namespace PhaseThirtyEightZeroScanReverseObstruction

theorem phase38_scan_length (A : List Nat) (i p : Nat) :
    (phase38Scan A i p).length=A.length+1 := by
  simp only [phase38Scan,List.length_zipWith,List.length_append,
    List.length_cons,List.length_nil,digits_length,List.length_reverse,
    Nat.reduceAdd,Nat.min_self]

/-- A low0/reflected0 scan cannot retain reverse outlet1 in both the
source at inlet0 and its bounded full image at inlet1. The induction
retains the same suffix and the complete final pad. -/
theorem phase38_zero_scan_reverse_one_impossible (A : List Nat) :
    bounded A → bounded (phase38Scan A 0 0) →
    exitCarry A.reverse 0=1 →
    exitCarry (phase38Scan A 0 0).reverse 1=1 → False := by
  induction A with
  | nil =>
    intro hA hImage hIn hOut
    have hbad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hIn
    exact (by decide : (0:Nat)≠1) hbad
  | cons a A ih =>
    intro hSource hImage hIn hOut
    have ha : a≤18 := hSource a List.mem_cons_self
    have hA : bounded A := fun x hx => hSource x (List.mem_cons_of_mem a hx)
    let p := exitCarry A.reverse 0
    have hp : p≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hInput : (a+p)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hIn
    let Z := phase38Scan A (a/10) ((a+p)%10)
    have hword : phase38Scan (a::A) 0 0=(a%10)::Z := by
      simpa only [Nat.add_zero] using phase38_scan_cons a A 0 0
    have hZ : bounded Z := by
      intro x hx
      apply hImage x
      rw [hword]
      exact List.mem_cons_of_mem (a%10) hx
    let q := exitCarry Z.reverse 1
    have hq : q≤1 := exit_bound Z.reverse 1 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
    have hOutput : (a%10+q)/10=1 := by
      simpa only [hword,List.reverse_cons,exit_append,exitCarry] using hOut
    have ha9 : a=9 := by omega
    have hp1 : p=1 := by omega
    have hq1 : q=1 := by omega
    have hZword : Z=phase38Scan A 0 0 := by
      simp only [Z,ha9,hp1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
    have hImageTail : bounded (phase38Scan A 0 0) := by
      simpa only [hZword] using hZ
    have hSourceTail : exitCarry A.reverse 0=1 := hp1
    have hOutTail : exitCarry (phase38Scan A 0 0).reverse 1=1 := by
      change exitCarry Z.reverse 1=1 at hq1
      simpa only [hZword] using hq1
    exact ih hA hImageTail hSourceTail hOutTail

/-- Three genuine outputs leave the exact state base8. The existing
single-cell scan theorem supplies every next inlet and reflected digit. -/
theorem phase38_eleven_six_eleven_state
    (R Z : List Nat) (hR : bounded R) (hZ : Z≠[])
    (hmap : phase8Prefix R 8=11::6::11::Z) :
    ∃ A i p, bounded A ∧ i≤1 ∧ Z=phase38Scan A i p ∧
      p+i=8+exitCarry A.reverse 0 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 := by
    omega
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::11::Z := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step R (6::11::Z) 1 (7+exitCarry R.reverse 0) 8 11
      hR (by decide) (by intro hz; cases hz) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    o17_scan_normal_step A0 (11::Z) i1 p1 3 6
      hA0 hi1 (by intro hz; cases hz) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    o17_scan_normal_step A1 Z i2 p2 3 11
      hA1 hi2 hZ hs2 (by decide) (by decide) hcut2.symm
  exact ⟨A2,(a2+i2)/10,(a2+exitCarry A2.reverse 0)%10,
    hA2,hi3,hcut3,hstate3⟩

/-- The full phase38 image11,6,11,14 requires a following head at least5.
The nonempty assumption refers to the actual remaining image. -/
theorem phase38_prefix_eleven_fourteen_following_lower
    (R Z : List Nat) (hR : bounded R) (hZ : Z≠[])
    (hmap : phase8Prefix R 8=11::6::11::14::Z) : 5≤Z.headD 0 := by
  obtain ⟨A,i,p,hA,hi,hcut,hstate⟩ :=
    phase38_eleven_six_eleven_state R (14::Z) hR
      (by intro hz; cases hz) hmap
  obtain ⟨a,B,hshape,hB,hnext,hcutB,hstateB⟩ :=
    o17_scan_normal_step A Z i p 8 14 hA hi hZ hstate
      (by decide) (by decide) hcut.symm
  have hlow := o17_scan_head_lower B ((a+i)/10)
    ((a+exitCarry B.reverse 0)%10)
  rw [←hcutB] at hlow
  omega

/-- The full phase38 image11,6,11,18 contradicts reverse outlet1 of
its same bounded remainder. The empty remainder is excluded by the
final pad and exact length, before the excess10 scan step is used. -/
theorem phase38_prefix_eleven_eighteen_reverse_impossible
    (R Z : List Nat) (hR : bounded R) (hZ : bounded Z)
    (hZr : exitCarry Z.reverse 1=1)
    (hmap : phase8Prefix R 8=11::6::11::18::Z) : False := by
  obtain ⟨A,i,p,hA,hi,hcut,hstate⟩ :=
    phase38_eleven_six_eleven_state R (18::Z) hR
      (by intro hz; cases hz) hmap
  have hZne : Z≠[] := by
    intro hz
    have hlen := congrArg List.length hcut
    rw [phase38_scan_length] at hlen
    simp only [hz,List.length_cons,List.length_nil] at hlen
    have hAlen : A.length=0 := by omega
    have hAnil : A=[] := List.length_eq_zero_iff.mp hAlen
    have hs : p+i=8 := by
      simpa only [hAnil,List.reverse_nil,exitCarry,Nat.add_zero] using hstate
    have hh := congrArg (fun W : List Nat => W.headD 0) hcut
    have he : (18:Nat)=(8+i)+p := by
      simpa only [hz,hAnil,phase38Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons] using hh
    omega
  obtain ⟨B,hB,hBr,hZword⟩ :=
    o17_scan_excess_ten_step A Z i p 8 hA hi hZne hstate hcut.symm
  have hImage : bounded (phase38Scan B 0 0) := by
    simpa only [hZword] using hZ
  have hImageReverse : exitCarry (phase38Scan B 0 0).reverse 1=1 := by
    simpa only [hZword] using hZr
  exact phase38_zero_scan_reverse_one_impossible B hB hImage hBr hImageReverse

end PhaseThirtyEightZeroScanReverseObstruction
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightZeroScanReverseObstruction.phase38_scan_length
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightZeroScanReverseObstruction.phase38_zero_scan_reverse_one_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightZeroScanReverseObstruction.phase38_eleven_six_eleven_state
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightZeroScanReverseObstruction.phase38_prefix_eleven_fourteen_following_lower
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightZeroScanReverseObstruction.phase38_prefix_eleven_eighteen_reverse_impossible
