import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import Lean.PrivateName

/-! Necessary phase39 prefix filters from the complete accepted phase38 map.
The final border is kept in every residual, including empty suffixes. These
filters explain particular failed finite inverse candidates; they do not
assert that the finite search exhausts all widths or the whole t16 branch.
This source is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "phase39_prefix_reverse_digits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

namespace PhaseThirtyNinePrefixFilters

def phase38Scan (R : List Nat) (i p : Nat) : List Nat :=
  List.zipWith (·+·) (digits R i++[8+exitCarry R i])
    (p::(digits R.reverse 0).reverse)

private theorem carry_bit (a i : Nat) (ha : a≤18) (hi : i≤1) :
    (a+i)/10≤1 := by omega

private theorem start_state (r : Nat) : (7+r)+1=8+r := by omega

/-- The state relation uses the actual reverse quotient of the same cell.
The normal output interval excludes the two quotient-change boundary cases. -/
private theorem normal_cell_state
    (a i s p b y : Nat) (ha : a≤18) (hi : i≤1) (hs : s≤1)
    (hstate : p+i=b+(a+s)/10)
    (hhead : (a+i)%10+p=y) (hlo : b≤y) (hhi : y≤b+9) :
    (a+s)%10+(a+i)/10=(y-b)+s := by
  omega

private theorem excess_ten_cell
    (a i s p b : Nat) (ha : a≤18) (hi : i≤1) (hs : s≤1)
    (hstate : p+i=b+(a+s)/10)
    (hhead : (a+i)%10+p=b+10) :
    a=9 ∧ i=0 ∧ s=1 := by
  have hreverse : (a+s)/10≤1 := carry_bit a s ha hs
  have hforward : (a+i)/10≤1 := carry_bit a i ha hi
  have hrCases : (a+s)/10=0 ∨ (a+s)/10=1 := by omega
  have hfCases : (a+i)/10=0 ∨ (a+i)/10=1 := by omega
  cases hrCases with
  | inl hr =>
    cases hfCases with
    | inl hf => omega
    | inr hf => omega
  | inr hr =>
    cases hfCases with
    | inl hf =>
      have ha9 : a=9 := by omega
      refine ⟨ha9,?_,?_⟩ <;> omega
    | inr hf => omega

private theorem eighteen_cell
    (a s : Nat) (ha : a≤18) (hs : s≤1)
    (hrev : (a+s)/10=1) (hhead : a%10=8) : a=18 := by
  omega

private theorem eighteen_remainder (s : Nat) (hs : s≤1) :
    (18+s)%10=8+s := by omega

private theorem digit_head_upper
    (i p b r d : Nat) (hr : r≤1) (hd : d<10)
    (hstate : p+i=b+r) : d+p≤b+10 := by omega

private theorem empty_head_upper
    (i p b : Nat) (hstate : p+i=b) : (8+i)+p≤b+10 := by omega

private theorem pad_head_lower (p d : Nat) : p≤d+p := by omega

private theorem eight_lower_trans (s z : Nat) (h : 8+s≤z) : 8≤z := by omega

/-- One exact cons step. The new low inlet and reflected pad are explicit. -/
theorem phase38_scan_cons (a : Nat) (A : List Nat) (i p : Nat) :
    phase38Scan (a::A) i p=
      ((a+i)%10+p)::phase38Scan A ((a+i)/10)
        ((a+exitCarry A.reverse 0)%10) := by
  simp only [phase38Scan,digits,exitCarry,List.cons_append,
    phase39_prefix_reverse_digits,List.zipWith_cons_cons]

private theorem scan_nonterminal_step
    (R Z : List Nat) (i p y : Nat) (hR : bounded R) (hi : i≤1)
    (hZ : Z≠[]) (hmap : phase38Scan R i p=y::Z) :
    ∃ a A, R=a::A ∧ a≤18 ∧ bounded A ∧ (a+i)/10≤1 ∧
      exitCarry A.reverse 0≤1 ∧ y=(a+i)%10+p ∧
      Z=phase38Scan A ((a+i)/10) ((a+exitCarry A.reverse 0)%10) := by
  cases R with
  | nil =>
    have ht := congrArg List.tail hmap
    have hz : Z=[] := by
      simpa only [phase38Scan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.tail_cons,List.tail_nil]
        using ht.symm
    exact False.elim (hZ hz)
  | cons a A =>
    have ha : a≤18 := hR a List.mem_cons_self
    have hA : bounded A := fun x hx => hR x (List.mem_cons_of_mem a hx)
    have hs : exitCarry A.reverse 0≤1 :=
      exit_bound A.reverse 0 (by decide) (by simpa only [bounded,List.mem_reverse] using hA)
    have he := List.cons.inj ((phase38_scan_cons a A i p).symm.trans hmap)
    exact ⟨a,A,rfl,ha,hA,carry_bit a i ha hi,hs,he.1.symm,he.2.symm⟩

private theorem scan_normal_step
    (R Z : List Nat) (i p b y : Nat) (hR : bounded R) (hi : i≤1)
    (hZ : Z≠[]) (hstate : p+i=b+exitCarry R.reverse 0)
    (hlo : b≤y) (hhi : y≤b+9) (hmap : phase38Scan R i p=y::Z) :
    ∃ a A, R=a::A ∧ bounded A ∧ (a+i)/10≤1 ∧
      Z=phase38Scan A ((a+i)/10) ((a+exitCarry A.reverse 0)%10) ∧
      (a+exitCarry A.reverse 0)%10+(a+i)/10=(y-b)+exitCarry A.reverse 0 := by
  obtain ⟨a,A,hshape,ha,hA,hnext,hs,hy,hcut⟩ :=
    scan_nonterminal_step R Z i p y hR hi hZ hmap
  have hstate' : p+i=b+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hshape,List.reverse_cons,exit_append,exitCarry] using hstate
  exact ⟨a,A,hshape,hA,hnext,hcut,
    normal_cell_state a i (exitCarry A.reverse 0) p b y ha hi hs
      hstate' hy.symm hlo hhi⟩

private theorem four_prefix_state
    (R Z : List Nat) (hR : bounded R) (hZ : Z≠[])
    (hmap : phase8Prefix R 8=11::6::11::13::Z) :
    ∃ A i p, bounded A ∧ i≤1 ∧ Z=phase38Scan A i p ∧
      p+i=5+exitCarry A.reverse 0 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    start_state (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::11::13::Z := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    scan_normal_step R (6::11::13::Z) 1 (7+exitCarry R.reverse 0) 8 11
      hR (by decide) (by intro hz; cases hz) hstart (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    scan_normal_step A0 (11::13::Z) i1 p1 3 6
      hA0 hi1 (by intro hz; cases hz) hs1 (by decide) (by decide) hcut1.symm
  let i2 := (a1+i1)/10
  let p2 := (a1+exitCarry A1.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry A1.reverse 0 := hstate2
  obtain ⟨a2,A2,hR2,hA2,hi3,hcut3,hstate3⟩ :=
    scan_normal_step A1 (13::Z) i2 p2 3 11
      hA1 hi2 (by intro hz; cases hz) hs2 (by decide) (by decide) hcut2.symm
  let i3 := (a2+i2)/10
  let p3 := (a2+exitCarry A2.reverse 0)%10
  have hs3 : p3+i3=8+exitCarry A2.reverse 0 := hstate3
  obtain ⟨a3,A3,hR3,hA3,hi4,hcut4,hstate4⟩ :=
    scan_normal_step A2 Z i3 p3 8 13
      hA2 hi3 hZ hs3 (by decide) (by decide) hcut3.symm
  exact ⟨A3,(a3+i3)/10,(a3+exitCarry A3.reverse 0)%10,hA3,hi4,hcut4,hstate4⟩

private theorem scan_head_upper
    (R : List Nat) (i p b : Nat) (hR : bounded R)
    (hstate : p+i=b+exitCarry R.reverse 0) :
    (phase38Scan R i p).headD 0≤b+10 := by
  cases R with
  | nil =>
    have hs : p+i=b := by simpa only [List.reverse_nil,exitCarry,Nat.add_zero] using hstate
    have hh : (phase38Scan [] i p).headD 0=(8+i)+p := rfl
    exact hh.symm ▸ empty_head_upper i p b hs
  | cons a A =>
    have hr : exitCarry (a::A).reverse 0≤1 :=
      exit_bound (a::A).reverse 0 (by decide)
        (by simpa only [bounded,List.mem_reverse] using hR)
    have hu := digit_head_upper i p b (exitCarry (a::A).reverse 0) ((a+i)%10)
      hr (Nat.mod_lt _ (by decide)) hstate
    simpa only [phase38_scan_cons,List.headD_cons] using hu

private theorem scan_head_lower (R : List Nat) (i p : Nat) :
    p≤(phase38Scan R i p).headD 0 := by
  cases R with
  | nil => exact pad_head_lower p (8+i)
  | cons a A =>
    simpa only [phase38_scan_cons,List.headD_cons] using pad_head_lower p ((a+i)%10)

private theorem scan_excess_ten_step
    (R Z : List Nat) (i p b : Nat) (hR : bounded R) (hi : i≤1)
    (hZ : Z≠[]) (hstate : p+i=b+exitCarry R.reverse 0)
    (hmap : phase38Scan R i p=(b+10)::Z) :
    ∃ A, bounded A ∧ exitCarry A.reverse 0=1 ∧ Z=phase38Scan A 0 0 := by
  obtain ⟨a,A,hshape,ha,hA,hnext,hs,hy,hcut⟩ :=
    scan_nonterminal_step R Z i p (b+10) hR hi hZ hmap
  have hstate' : p+i=b+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hshape,List.reverse_cons,exit_append,exitCarry] using hstate
  have he := excess_ten_cell a i (exitCarry A.reverse 0) p b ha hi hs hstate' hy.symm
  refine ⟨A,hA,he.2.2,?_⟩
  simpa only [he.1,he.2.1,he.2.2] using hcut

private theorem scan_eight_reverse_one_lower
    (R Z : List Nat) (hR : bounded R) (hr : exitCarry R.reverse 0=1)
    (hZ : Z≠[]) (hmap : phase38Scan R 0 0=8::Z) : 8≤Z.headD 0 := by
  obtain ⟨a,A,hshape,ha,hA,hnext,hs,hy,hcut⟩ :=
    scan_nonterminal_step R Z 0 0 8 hR (by decide) hZ hmap
  have hr' : (a+exitCarry A.reverse 0)/10=1 := by
    simpa only [hshape,List.reverse_cons,exit_append,exitCarry] using hr
  have hy' : a%10=8 := by simpa only [Nat.add_zero] using hy.symm
  have ha18 := eighteen_cell a (exitCarry A.reverse 0) ha hs hr' hy'
  have hc : Z=phase38Scan A 1 (8+exitCarry A.reverse 0) := by
    simpa only [ha18,Nat.add_zero,eighteen_remainder _ hs] using hcut
  have hl : 8+exitCarry A.reverse 0≤Z.headD 0 := by
    rw [hc]
    exact scan_head_lower A 1 (8+exitCarry A.reverse 0)
  exact eight_lower_trans (exitCarry A.reverse 0) (Z.headD 0) hl

/-- The complete same-word phase38 map bounds the sixth target coefficient.
The residual after that coefficient still contains its terminal border. -/
theorem phase38_prefix_ten_upper
    (R Z : List Nat) (z : Nat) (hR : bounded R)
    (hmap : phase8Prefix R 8=11::6::11::13::10::z::Z) :
    phase8Prefix R 8=11::6::11::13::10::z::Z ∧ z≤15 := by
  obtain ⟨A,i,p,hA,hi,hcut,hstate⟩ :=
    four_prefix_state R (10::z::Z) hR (by intro hz; cases hz) hmap
  obtain ⟨a,B,hshape,hB,hnext,hcut2,hstate2⟩ :=
    scan_normal_step A (z::Z) i p 5 10 hA hi (by intro hz; cases hz)
      hstate (by decide) (by decide) hcut.symm
  have hs : (a+exitCarry B.reverse 0)%10+(a+i)/10=5+exitCarry B.reverse 0 := hstate2
  have hu := scan_head_upper B ((a+i)/10) ((a+exitCarry B.reverse 0)%10) 5 hB hs
  have hz : z≤15 := by
    simpa only [←hcut2,List.headD_cons] using hu
  exact ⟨hmap,hz⟩

/-- The exceptional output15 fixes the next low0/high0 residual. The actual
following output8 then forces the next target coefficient to be at least8. -/
theorem phase38_prefix_fifteen_eight_lower
    (R Z : List Nat) (z : Nat) (hR : bounded R)
    (hmap : phase8Prefix R 8=11::6::11::13::15::8::z::Z) :
    phase8Prefix R 8=11::6::11::13::15::8::z::Z ∧ 8≤z := by
  obtain ⟨A,i,p,hA,hi,hcut,hstate⟩ :=
    four_prefix_state R (15::8::z::Z) hR (by intro hz; cases hz) hmap
  obtain ⟨B,hB,hr,hcut2⟩ :=
    scan_excess_ten_step A (8::z::Z) i p 5 hA hi
      (by intro hz; cases hz) hstate hcut.symm
  have hl := scan_eight_reverse_one_lower B (z::Z) hB hr
    (by intro hz; cases hz) hcut2.symm
  exact ⟨hmap,by simpa only [List.headD_cons] using hl⟩

theorem phase38_prefix_ten_eighteen_impossible
    (R Z : List Nat) (hR : bounded R)
    (hmap : phase8Prefix R 8=11::6::11::13::10::18::Z) : False := by
  have hbad := (phase38_prefix_ten_upper R Z 18 hR hmap).2
  exact (by decide : ¬((18 : Nat)≤15)) hbad

theorem phase38_prefix_fifteen_eight_four_impossible
    (R Z : List Nat) (hR : bounded R)
    (hmap : phase8Prefix R 8=11::6::11::13::15::8::4::Z) : False := by
  have hbad := (phase38_prefix_fifteen_eight_lower R Z 4 hR hmap).2
  exact (by decide : ¬((8 : Nat)≤4)) hbad

/-- The complete accepted earlier producer is retained literally. -/
theorem returning_phase39_prefix_ten_upper
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (Z : List Nat) (z : Nat)
    (hword : Q 39=11::6::11::13::10::z::Z) :
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧ z≤15 := by
  have hkeep := returning_phase37_forty_terminal_trace Q h
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLword,hL,h39,hrest⟩ := hkeep.2
  have hmap : phase8Prefix R 8=11::6::11::13::10::z::Z :=
    hLword.symm.trans (h39.symm.trans hword)
  exact ⟨hkeep,(phase38_prefix_ten_upper R Z z hR hmap).2⟩

theorem returning_phase39_prefix_fifteen_eight_lower
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (Z : List Nat) (z : Nat)
    (hword : Q 39=11::6::11::13::15::8::z::Z) :
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧ 8≤z := by
  have hkeep := returning_phase37_forty_terminal_trace Q h
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLword,hL,h39,hrest⟩ := hkeep.2
  have hmap : phase8Prefix R 8=11::6::11::13::15::8::z::Z :=
    hLword.symm.trans (h39.symm.trans hword)
  exact ⟨hkeep,(phase38_prefix_fifteen_eight_lower R Z z hR hmap).2⟩

end PhaseThirtyNinePrefixFilters
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.phase38_scan_cons
#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.phase38_prefix_ten_upper
#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.phase38_prefix_fifteen_eight_lower
#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.phase38_prefix_ten_eighteen_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.phase38_prefix_fifteen_eight_four_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.returning_phase39_prefix_ten_upper
#print axioms UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.returning_phase39_prefix_fifteen_eight_lower
