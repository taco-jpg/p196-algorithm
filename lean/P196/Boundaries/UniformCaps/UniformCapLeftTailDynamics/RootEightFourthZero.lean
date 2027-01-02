import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningThirdLists
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ThirdTail
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightArithmetic

/-! Actual fourth-cell compatibility for the root suffix [8,6,2].
The scalar implications are supplied by RootEightArithmetic. Every inlet
below is the exit of the same actual prefix in a complete accepted row.
This source is pending compilation and official replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem eight_last_domains (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) :
    (tail0 (Q 3)=12 ∨ tail0 (Q 3)=16) ∧
    (tail0 (Q 5)=10 ∨ tail0 (Q 5)=15) := by
  have h3 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨3,by decide⟩ : Fin 228)
  have h5 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨5,by decide⟩ : Fin 228)
  have hd3 : UniformCapLeftTailDomains.admissibleLast 0 3=[12,16] := by
    decide +kernel
  have hd5 : UniformCapLeftTailDomains.admissibleLast 0 5=[10,15] := by
    decide +kernel
  change tail0 (Q 3)∈UniformCapLeftTailDomains.admissibleLast 0 3 at h3
  change tail0 (Q 5)∈UniformCapLeftTailDomains.admissibleLast 0 5 at h5
  rw [hd3] at h3
  rw [hd5] at h5
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h3 h5
  exact ⟨h3,h5⟩

/-- The same actual phase-two third coefficient cannot be nine when
the real last pair there is (8,17). -/
private theorem eight_phase2_nine_rejected (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 3≤(Q 0).length)
    (hw2 : tail2 (Q 2)=9) (hz2 : tail1 (Q 2)=8)
    (hx2 : tail0 (Q 2)=17) : False := by
  let k2 := exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn
  let z3 := tail1 (Q 3)
  let a3 := (tail2 (Q 3)+exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)/10
  let z4 := tail1 (Q 4)
  let x4 := tail0 (Q 4)
  let a4 := (tail2 (Q 4)+exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)/10
  have hp2 := returning_left_two_tail 0 Q h hw 2 (by decide)
  change TwoTailStep true false 8 (tail1 (Q 2)) (tail0 (Q 2))
    (tail2 (Q 2)) k2 z3 (tail0 (Q 3)) at hp2
  rw [hw2,hz2,hx2] at hp2
  dsimp only [TwoTailStep] at hp2
  rcases hp2 with ⟨_,_,_,_,hk2,_,_,_,hx3,hz3⟩
  have ha2 : (9+k2)/10≤1 := by omega
  have hb2 : (8+(9+k2)/10)/10=0 := by omega
  have hx3' := hx3 rfl
  change tail0 (Q 3)=(17+(8+(9+k2)/10)/10)%10+9 at hx3'
  change z3=(8+(9+k2)/10)%10+9 at hz3
  rw [hb2] at hx3'
  have hx3val : tail0 (Q 3)=16 := hx3'
  have hz3val : z3=8+(9+k2)/10+9 := by omega
  have hp3 := returning_left_two_tail 0 Q h hw 3 (by decide)
  change TwoTailStep false false 16 z3 (tail0 (Q 3))
    (tail2 (Q 3)) (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
    z4 x4 at hp3
  rw [hx3val] at hp3
  dsimp only [TwoTailStep] at hp3
  rcases hp3 with ⟨_,hz3B,_,hw3B,hk3,_,_,_,hx4,hz4⟩
  have ha3 : a3≤1 := by dsimp [a3]; omega
  have hx4' := hx4 rfl
  change x4=(16+(z3+a3)/10)%10+7 at hx4'
  change z4=(z3+a3)%10+(z3+1)%10 at hz4
  have hb3 : (z3+a3)/10≤1 := by omega
  have hhigh4 : (x4+1)/10=1 := by omega
  have hp4 := returning_left_two_tail 0 Q h hw 4 (by decide)
  change TwoTailStep true false 14 z4 x4
    (tail2 (Q 4)) (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) (tail0 (Q 5)) at hp4
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,hw4B,hk4,_,_,_,hx5,_⟩
  have ha4 : a4≤1 := by dsimp [a4]; omega
  have hx5' := hx5 rfl
  change tail0 (Q 5)=(x4+(z4+a4)/10)%10+(z4+(x4+1)/10)%10 at hx5'
  rw [hhigh4] at hx5'
  exact RootEightArithmetic.phase2_nine_obstruction
    k2 a3 a4 z3 z4 x4 (tail0 (Q 5)) hk2 ha3 ha4 hz3val hz4 hx4' hx5'
    (eight_last_domains Q h).2

private theorem eight_initial_pair (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P0 : List Nat)
    (hroot : Q 0=P0++[8,6,2]) :
    tail1 (Q 1)=14 ∧ tail0 (Q 1)=8 := by
  have hw : 3≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hp := returning_left_two_tail 0 Q h hw 0 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 0)) (tail0 (Q 0))
    (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) at hp
  have ht := opening_append_tails P0 8 6 2
  rw [hroot,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2] at hp
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,hk,_,_,_,hx,hz⟩
  have ha : (8+exitCarry P0 (tableFrame 0).lowIn)/10=0 := by omega
  have hx' := hx rfl
  rw [ha] at hx' hz
  change tail0 (Q 1)=8 at hx'
  change tail1 (Q 1)=14 at hz
  exact ⟨hz,hx'⟩

/-- The actual omitted prefix R supplies the inlet into q. The fourth
source cell is extracted only after actual width preservation proves R nonempty. -/
private theorem eight_phase1_third (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 4≤(Q 0).length)
    (R : List Nat) (q : Nat) (hrow : Q 1=R++[q,14,8]) :
    tail2 (Q 2)=(q+exitCarry R (tableFrame 1).lowIn)%10+(q+1)%10 := by
  have hwidth := returning_left_constant_width 0 Q h
  have hw1 : 4≤(Q 1).length := by rw [hwidth 1 (by decide)]; exact hw
  have hw2 : 3≤(Q 2).length := by rw [hwidth 2 (by decide)]; omega
  have hRlen : 1≤R.length := by
    have he := congrArg List.length hrow
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hRne : R≠[] := by intro he; simp [he] at hRlen
  have hRsplit := opening_split_last R hRne
  have htarget := opening_split_three (Q 2) hw2
  have hA := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hA
  rw [hrow,hRsplit,htarget] at hA
  have hA' : Accept (leftFrame (tableFrame 1) 0 4 8)
      (R.dropLast++[R.getLastD 0,q,14,8,4,4])
      (prefix3 (Q 2)++[tail2 (Q 2),tail1 (Q 2),tail0 (Q 2),8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hA
  have hf := table_shape 1 (by decide)
  have hr : ∀ a, a≤1 → (4+a)/10=0 := by intro a ha; omega
  have ht := accepted_left_third_tail
    (tableFrame 1) false false R.dropLast (prefix3 (Q 2))
    4 0 4 (R.getLastD 0) q 14 8
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2))
    hf (by decide) hr (by decide) (by decide +kernel) (by decide +kernel) hA'
  change tail2 (Q 2)=
    (q+(R.getLastD 0+exitCarry R.dropLast (tableFrame 1).lowIn)/10)%10+
      (q+1)%10 at ht
  have hc : exitCarry R (tableFrame 1).lowIn=
      (R.getLastD 0+exitCarry R.dropLast (tableFrame 1).lowIn)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A (tableFrame 1).lowIn) hRsplit
    simpa only [exit_append,exitCarry] using he
  rw [←hc] at ht
  exact ht

private theorem eight_fourth_and_next (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P : List Nat) (v : Nat)
    (hroot : Q 0=P++[v,8,6,2]) :
    v=0 ∧ ∃ R, Q 1=R++[8,14,8] := by
  have hw0 : 4≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hwidth := returning_left_constant_width 0 Q h
  have hw1 : 3≤(Q 1).length := by rw [hwidth 1 (by decide)]; omega
  have hpair := eight_initial_pair Q h (P++[v])
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)
  let R := prefix3 (Q 1)
  let q := tail2 (Q 1)
  let k0 := exitCarry P (tableFrame 0).lowIn
  let k1 := exitCarry R (tableFrame 1).lowIn
  let w2 := tail2 (Q 2)
  let k2 := exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn
  have hs1 := opening_split_three (Q 1) hw1
  have hrow1 : Q 1=R++[q,14,8] := by
    simpa only [R,q,hpair.1,hpair.2] using hs1
  have hc0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at hc0
  rw [hroot,hrow1] at hc0
  have hc0' : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[v,8,6,2,2,2]) (R++[q,14,8,4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc0
  have hv : v≤18 := hc0'.1 v (by simp)
  have hp : bounded P := by
    intro a ha
    exact hc0'.1 a (List.mem_append_left _ ha)
  have hf0 := table_shape 0 (by decide)
  have hk0 : k0≤1 := exit_bound P (tableFrame 0).lowIn hf0.lowIn hp
  have hr0 : ∀ a, a≤1 → (2+a)/10=0 := by intro a ha; omega
  have ht0 := accepted_left_third_tail
    (tableFrame 0) true false P R 2 0 2 v 8 6 2 q 14 8
    hf0 (by decide) hr0 (by decide) (by decide +kernel) (by decide +kernel) hc0'
  change q=(8+(v+k0)/10)%10+v%10 at ht0
  have hb0 : (v+k0)/10≤1 := by omega
  have hqeq : q=8+(v+k0)/10+v%10 := by omega
  have hqlo : 8≤q := by omega
  have hp1 := returning_left_two_tail 0 Q h (by omega) 1 (by decide)
  change TwoTailStep false false 4 (tail1 (Q 1)) (tail0 (Q 1))
    (tail2 (Q 1)) (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at hp1
  have htt1 := opening_append_tails R q 14 8
  rw [hrow1,htt1.1,htt1.2.1,htt1.2.2.1,htt1.2.2.2] at hp1
  change TwoTailStep false false 4 14 8 q k1 (tail1 (Q 2)) (tail0 (Q 2)) at hp1
  dsimp only [TwoTailStep] at hp1
  rcases hp1 with ⟨_,_,_,hqB,hk1,_,_,_,hx2,hz2⟩
  have ha1 : (q+k1)/10≤1 := by omega
  have hb1 : (14+(q+k1)/10)/10=1 := by omega
  have hx2' := hx2 rfl
  change tail0 (Q 2)=(8+(14+(q+k1)/10)/10)%10+8 at hx2'
  change tail1 (Q 2)=(14+(q+k1)/10)%10+4 at hz2
  have hx2val : tail0 (Q 2)=17 := by omega
  have hz2val : tail1 (Q 2)=8+(q+k1)/10 := by omega
  have hp2 := returning_left_two_tail 0 Q h (by omega) 2 (by decide)
  change TwoTailStep true false 8 (tail1 (Q 2)) (tail0 (Q 2))
    w2 k2 (tail1 (Q 3)) (tail0 (Q 3)) at hp2
  rw [hz2val,hx2val] at hp2
  dsimp only [TwoTailStep] at hp2
  rcases hp2 with ⟨_,_,_,hw2,hk2,_,_,_,hx3,_⟩
  have ha2 : (w2+k2)/10≤1 := by omega
  have hb2 : (8+(q+k1)/10+(w2+k2)/10)/10≤1 := by omega
  have hx3' := hx3 rfl
  change tail0 (Q 3)=(17+(8+(q+k1)/10+(w2+k2)/10)/10)%10+
    (8+(q+k1)/10+1)%10 at hx3'
  have hx3scalar : tail0 (Q 3)=
      7+(8+(q+k1)/10+(w2+k2)/10)/10+(9+(q+k1)/10)%10 := by omega
  have ha1zero := RootEightArithmetic.next_inlet_zero
    q k1 w2 k2 (tail0 (Q 3)) hqB hk1 hw2 hk2 hx3scalar
    (eight_last_domains Q h).1
  have hqhi : q≤9 := by omega
  have hqcases : q=8 ∨ q=9 := by omega
  have hq8 : q=8 := by
    rcases hqcases with he | he
    · exact he
    · have hk1zero : k1=0 := by omega
      have ht1 := eight_phase1_third Q h hw0 R q hrow1
      change tail2 (Q 2)=(q+k1)%10+(q+1)%10 at ht1
      have hw2nine : tail2 (Q 2)=9 := by omega
      have hz2eight : tail1 (Q 2)=8 := by omega
      exact False.elim (eight_phase2_nine_rejected Q h (by omega)
        hw2nine hz2eight hx2val)
  have hv0 : v=0 := RootEightArithmetic.fourth_zero v k0 hv hk0 (by omega)
  refine ⟨hv0,R,?_⟩
  simpa only [hq8] using hrow1

/-- At actual width at least four, root suffix [8,6,2] forces its real
fourth coefficient to zero and the same next row to end [8,14,8].
The width premise makes P0.getLastD an actual cell, not a default value. -/
theorem returning_left_root_eight_fourth_zero (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 4≤(Q 0).length)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    P0.getLastD 0=0 ∧
      ∃ P R, Q 0=P++[0,8,6,2] ∧ Q 1=R++[8,14,8] := by
  have hP0len : 1≤P0.length := by
    rw [hroot] at hw
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  have hP0ne : P0≠[] := by intro he; simp [he] at hP0len
  have hs := opening_split_last P0 hP0ne
  have hroot4 : Q 0=P0.dropLast++[P0.getLastD 0,8,6,2] := by
    calc
      Q 0=P0++[8,6,2] := hroot
      _=(P0.dropLast++[P0.getLastD 0])++[8,6,2] :=
        congrArg (fun A : List Nat => A++[8,6,2]) hs
      _=P0.dropLast++[P0.getLastD 0,8,6,2] := by
        simp only [List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨hv,R,hr⟩ := eight_fourth_and_next Q h P0.dropLast (P0.getLastD 0) hroot4
  refine ⟨hv,P0.dropLast,R,?_,hr⟩
  simpa only [hv] using hroot4

theorem checked_left_root_eight_fourth_zero (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (hw : 4≤(rowFn rows 0).length)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    P0.getLastD 0=0 ∧
      ∃ P R, rowFn rows 0=P++[0,8,6,2] ∧ rowFn rows 1=R++[8,14,8] := by
  exact returning_left_root_eight_fourth_zero (rowFn rows)
    (returning_left_of_checked 0 rows h) hw P0 hroot

#print axioms returning_left_root_eight_fourth_zero
#print axioms checked_left_root_eight_fourth_zero
end UniformCapLeftTailDynamics
