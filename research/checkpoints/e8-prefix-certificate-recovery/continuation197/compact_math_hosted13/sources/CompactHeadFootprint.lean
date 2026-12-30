import CompactFiveFlagBoundary
import CompactPositiveRows
import CompactDonorGeometry
import CompactDeletingHeadMatch
import CompactExceptionalFlagWindows
import Lean.PrivateName

/-! Original nondeleting head transport. All rows and carry inlets belong
to the same absolute-time compactRun. No return or free-port premise. -/
namespace Rec0Rotation.CompactHeadFootprint
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

macro "footInletBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.inlet_bound))

macro "footOutgoing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.outgoing_at_head))

macro "footPairHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.normalized_pair_head))

macro "footAppendHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.normalized_append_head))

private theorem donor_lo_bit (u t : Nat) :
    (donorPort u t).lo ≤ 1 := by
  have hb : Bounded periodicDonor := by
    unfold periodicDonor
    exact frame_bounded 4 (by intro a ha; cases ha)
  have hr : Bounded (run periodicDonor (t%8)) :=
    (run_aligned hb (t%8) (by omega)).2.1
  have hc : lowCarry (phaseIter 0 (t%8)) ≤ 1 :=
    (finite_phase_identities _).1
  exact norm_carry_le_one 10 (by decide)
    ((run periodicDonor (t%8)).take (place (t/8+1) (t%8)+u))
    (lowCarry (phaseIter 0 (t%8)))
    (fun a ha => hr a (List.mem_of_mem_take ha)) hc

private theorem flag_of_prefix (u : Nat) (C : List Nat) (N t : Nat)
    (hf : (compactRun u C N).2 = true) (ht : t < N) :
    compactOK t (donorPort u t) (compactRun u C t).1 = true := by
  apply (compactOK_iff u t _).mpr
  simpa only [compactRun_fst] using (compactRun_snd u C N).mp hf t ht

private theorem original_next (u t : Nat) (C : List Nat) :
    (compactRun u C (t+1)).1 =
      compactStep t (donorPort u t) (compactRun u C t).1 := rfl

/-- Three nondeleting steps between consecutive deleting phases retain
the exact actual prefinal carries, original outgoing flags, and heads.
The nonempty hypothesis is only on the first of these three actual rows. -/
theorem compact_nondeleting_three_step
    (u t N : Nat) (C : List Nat) (ht : t%4 = 0)
    (hl : 0 < (compactRun u C (t+1)).1.length)
    (hf : (compactRun u C N).2 = true) (hN : t+3 < N) :
    let C1 := (compactRun u C (t+1)).1
    let C2 := (compactRun u C (t+2)).1
    let C3 := (compactRun u C (t+3)).1
    let C4 := (compactRun u C (t+4)).1
    let p1 := donorPort u (t+1)
    let p2 := donorPort u (t+2)
    let p3 := donorPort u (t+3)
    let r := entering p1.lo C1 (C1.length-1)
    let q := entering p2.lo C2 (C2.length-1)
    let s := entering p3.lo C3 (C3.length-1)
    r ≤ 1 ∧ q ≤ 1 ∧ s ≤ 1 ∧
    digitAt C2 0 = (digitAt C1 0+p1.lo)%10+(digitAt C1 0+r)%10 ∧
    digitAt C3 0 = (digitAt C2 0+p2.lo)%10+p2.delay ∧
    digitAt C4 0 = (digitAt C3 0+p3.lo)%10+(digitAt C3 0+s)%10 ∧
    (digitAt C1 0+r)/10 = p1.hi ∧
    (digitAt C2 0+q)/10 = p2.hi ∧
    (digitAt C3 0+s)/10 = p3.hi := by
  let C1 := (compactRun u C (t+1)).1
  let C2 := (compactRun u C (t+2)).1
  let C3 := (compactRun u C (t+3)).1
  let C4 := (compactRun u C (t+4)).1
  let p1 := donorPort u (t+1)
  let p2 := donorPort u (t+2)
  let p3 := donorPort u (t+3)
  have h41 : (t+1)%4 ≠ 0 := by omega
  have h21 : (t+1)%2 ≠ 0 := by omega
  have h42 : (t+2)%4 ≠ 0 := by omega
  have h22 : (t+2)%2 = 0 := by omega
  have h43 : (t+3)%4 ≠ 0 := by omega
  have h23 : (t+3)%2 ≠ 0 := by omega
  have e1 : C2 = pairs (norm 10 C1 p1.lo).1 := by
    have h := original_next u (t+1) C
    simpa only [Nat.add_assoc, compactStep, if_neg h41, if_neg h21] using h
  have e2 : C3 = pairs ((norm 10 C2 p2.lo).1 ++ [p2.delay]) := by
    have h := original_next u (t+2) C
    simpa only [Nat.add_assoc, compactStep, if_neg h42, if_pos h22] using h
  have e3 : C4 = pairs (norm 10 C3 p3.lo).1 := by
    have h := original_next u (t+3) C
    simpa only [Nat.add_assoc, compactStep, if_neg h43, if_neg h23] using h
  have hrows1 := CompactPositiveRows.compactRun_positive_rows u C t
  have hrows2 := CompactPositiveRows.compactRun_positive_rows u C (t+1)
  have hrows3 := CompactPositiveRows.compactRun_positive_rows u C (t+2)
  have hb1 : Bounded C1 := hrows1.1
  have hs1 : C1.reverse = C1 := hrows1.2
  have hb2 : Bounded C2 := by
    simpa only [Nat.add_assoc] using hrows2.1
  have hs2 : C2.reverse = C2 := by
    simpa only [Nat.add_assoc] using hrows2.2
  have hb3 : Bounded C3 := by
    simpa only [Nat.add_assoc] using hrows3.1
  have hs3 : C3.reverse = C3 := by
    simpa only [Nat.add_assoc] using hrows3.2
  have hl1 : 0 < C1.length := hl
  have hl2 : 0 < C2.length := by
    rw [e1, length_pairs, norm_length]
    exact hl1
  have hl3 : 0 < C3.length := by
    rw [e2, length_pairs, List.length_append, norm_length,
      List.length_singleton]
    omega
  have f1 := flag_of_prefix u C N (t+1) hf (by omega)
  have f2 := flag_of_prefix u C N (t+2) hf (by omega)
  have f3 := flag_of_prefix u C N (t+3) hf hN
  have o1 : (norm 10 C1 p1.lo).2 = p1.hi := by
    simpa only [compactOK, if_neg h41, Bool.and_true,
      decide_eq_true_eq] using f1
  have o2 : (norm 10 C2 p2.lo).2 = p2.hi := by
    simpa only [compactOK, if_neg h42, Bool.and_true,
      decide_eq_true_eq] using f2
  have o3 : (norm 10 C3 p3.lo).2 = p3.hi := by
    simpa only [compactOK, if_neg h43, Bool.and_true,
      decide_eq_true_eq] using f3
  refine ⟨footInletBound C1 p1.lo _ hb1 (donor_lo_bit u (t+1)),
    footInletBound C2 p2.lo _ hb2 (donor_lo_bit u (t+2)),
    footInletBound C3 p3.lo _ hb3 (donor_lo_bit u (t+3)), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (congrArg (fun D : List Nat => digitAt D 0) e1).trans
      (footPairHead C1 p1.lo hs1 hl1)
  · exact (congrArg (fun D : List Nat => digitAt D 0) e2).trans
      (footAppendHead C2 p2.lo p2.delay hl2)
  · exact (congrArg (fun D : List Nat => digitAt D 0) e3).trans
      (footPairHead C3 p3.lo hs3 hl3)
  · exact (footOutgoing C1 p1.lo hs1 hl1).symm.trans o1
  · exact (footOutgoing C2 p2.lo hs2 hl2).symm.trans o2
  · exact (footOutgoing C3 p3.lo hs3 hl3).symm.trans o3


private structure HeadData where
  lo1 : Nat
  hi1 : Nat
  lo2 : Nat
  hi2 : Nat
  delay2 : Nat
  lo3 : Nat
  hi3 : Nat
  x : Nat
  y : Nat
  z : Nat
  w : Nat

private def blockData (k : Fin 20) : HeadData :=
  match k.val with
  | 0 => ⟨1,1,0,0,6,1,1,11,3,9,0⟩
  | 1 => ⟨0,0,0,1,5,1,1,7,15,10,1⟩
  | 2 => ⟨0,0,0,1,0,1,0,5,11,1,3⟩
  | 3 => ⟨1,0,0,1,1,0,0,8,17,8,17⟩
  | 4 => ⟨1,1,0,0,5,0,0,10,1,6,12⟩
  | 5 => ⟨0,0,1,1,7,1,1,9,18,16,14⟩
  | 6 => ⟨0,0,1,1,6,0,1,8,17,14,9⟩
  | 7 => ⟨0,1,1,1,2,1,0,17,15,8,18⟩
  | 8 => ⟨1,1,0,0,5,1,0,10,1,6,13⟩
  | 9 => ⟨1,1,0,0,4,1,1,12,6,10,2⟩
  | 10 => ⟨0,0,0,0,7,0,1,2,4,11,3⟩
  | 11 => ⟨1,0,0,1,4,1,1,4,9,13,7⟩
  | 12 => ⟨0,1,1,0,5,1,0,10,0,6,13⟩
  | 13 => ⟨0,1,1,0,1,0,0,12,5,7,14⟩
  | 14 => ⟨0,0,1,1,8,0,1,8,16,15,11⟩
  | 15 => ⟨1,0,0,1,2,0,0,7,15,7,15⟩
  | 16 => ⟨0,0,1,1,9,1,1,5,11,11,3⟩
  | 17 => ⟨0,1,1,0,7,1,1,12,5,13,7⟩
  | 18 => ⟨1,1,1,0,5,0,1,11,4,10,1⟩
  | _ => ⟨1,0,0,0,1,0,0,3,7,8,17⟩

private def donorHead (t : Nat) : Nat :=
  digitAt (run periodicDonor (t%8)) (place (t/8+1) (t%8))

private theorem donor_head_lattice (t : Nat) :
    donorHead t =
      digitAt (rp (tile (phaseIter 0 (t%8))) 4)
        (place (t/8+1) (t%8)) := by
  have hlen : (rp (tile (phaseIter 0 (t%8))) 4).length = 80 := by
    simp only [length_rp, (phase_bounds (phaseIter 0 (t%8))).2.1]
  have hp : place (t/8+1) (t%8) <
      (rp (tile (phaseIter 0 (t%8))) 4).length := by
    rw [hlen]
    unfold place offset
    omega
  unfold donorHead
  rw [CompactDonorGeometry.periodicDonor_phase_factorization (t%8) (by omega)]
  simpa only [List.append_assoc] using
    (digitAt_append hp (run [] (t%8) ++
      rp (tile (phaseIter 0 (t%8))).reverse 4))

private def HeadBinding (k : Fin 20) : Prop :=
  donorHead (4*k.val+1) = (blockData k).x ∧
  donorHead (4*k.val+2) = (blockData k).y ∧
  donorHead (4*k.val+3) = (blockData k).z ∧
  donorHead (4*k.val+4) = (blockData k).w

private theorem heads_all (k : Fin 20) : HeadBinding k := by
  have h : ∀ j : Fin 20,
      digitAt (rp (tile (phaseIter 0 ((4*j.val+1)%8))) 4)
        (place ((4*j.val+1)/8+1) ((4*j.val+1)%8)) = (blockData j).x ∧
      digitAt (rp (tile (phaseIter 0 ((4*j.val+2)%8))) 4)
        (place ((4*j.val+2)/8+1) ((4*j.val+2)%8)) = (blockData j).y ∧
      digitAt (rp (tile (phaseIter 0 ((4*j.val+3)%8))) 4)
        (place ((4*j.val+3)/8+1) ((4*j.val+3)%8)) = (blockData j).z ∧
      digitAt (rp (tile (phaseIter 0 ((4*j.val+4)%8))) 4)
        (place ((4*j.val+4)/8+1) ((4*j.val+4)%8)) = (blockData j).w := by
    decide +kernel
  simpa only [HeadBinding, donor_head_lattice] using h k

private def PortBinding (k : Fin 20) : Prop :=
  donorPort 0 (4*k.val+1) =
    ({lo := (blockData k).lo1, hi := (blockData k).hi1,
      delay := 0} : W20Spatial.Port) ∧
  donorPort 0 (4*k.val+2) =
    ({lo := (blockData k).lo2, hi := (blockData k).hi2,
      delay := (blockData k).delay2} : W20Spatial.Port) ∧
  donorPort 0 (4*k.val+3) =
    ({lo := (blockData k).lo3, hi := (blockData k).hi3,
      delay := 0} : W20Spatial.Port)

macro "footPort1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_one))

macro "footPort2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_two))

macro "footPort3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_three))

macro "footPort25" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_25))

macro "footPort26" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_26))

macro "footPort27" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_27))

macro "footPort45" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_45))

macro "footPort46" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_46))

macro "footPort47" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_47))

private theorem ports_00 :
    PortBinding ⟨0, by decide⟩ := by
  exact ⟨footPort1, footPort2, footPort3⟩

private theorem ports_01 :
    PortBinding ⟨1, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_02 :
    PortBinding ⟨2, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_03 :
    PortBinding ⟨3, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_04 :
    PortBinding ⟨4, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_05 :
    PortBinding ⟨5, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_06 :
    PortBinding ⟨6, by decide⟩ := by
  exact ⟨footPort25, footPort26, footPort27⟩

private theorem ports_07 :
    PortBinding ⟨7, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_08 :
    PortBinding ⟨8, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_09 :
    PortBinding ⟨9, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_10 :
    PortBinding ⟨10, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_11 :
    PortBinding ⟨11, by decide⟩ := by
  exact ⟨footPort45, footPort46, footPort47⟩

private theorem ports_12 :
    PortBinding ⟨12, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_13 :
    PortBinding ⟨13, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_14 :
    PortBinding ⟨14, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_15 :
    PortBinding ⟨15, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_16 :
    PortBinding ⟨16, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_17 :
    PortBinding ⟨17, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_18 :
    PortBinding ⟨18, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_19 :
    PortBinding ⟨19, by decide⟩ := by
  unfold PortBinding
  decide +kernel

private theorem ports_all : ∀ k : Fin 20, PortBinding k :=
  (Fin.cases ports_00 (Fin.cases ports_01 (Fin.cases ports_02 (Fin.cases ports_03 (Fin.cases ports_04 (Fin.cases ports_05 (Fin.cases ports_06 (Fin.cases ports_07 (Fin.cases ports_08 (Fin.cases ports_09 (Fin.cases ports_10 (Fin.cases ports_11 (Fin.cases ports_12 (Fin.cases ports_13 (Fin.cases ports_14 (Fin.cases ports_15 (Fin.cases ports_16 (Fin.cases ports_17 (Fin.cases ports_18 (Fin.cases ports_19 (fun i => Fin.elim0 i)))))))))))))))))))))

private theorem pair_arithmetic (x lo r hi y : Nat)
    (hx : x ≤ 18) (hl : lo ≤ 1)
    (hy : y = (x+lo)%10+(x+r)%10) (ho : (x+r)/10 = hi) :
    ∃ a : Nat, a ≤ 1 ∧
      10*a ≤ x+lo ∧ x+lo ≤ 10*a+9 ∧
      10*hi ≤ x+r ∧ x+r ≤ 10*hi+9 ∧
      y+10*a+10*hi = 2*x+lo+r := by
  have hma := Nat.mod_add_div (x+lo) 10
  have hmr := Nat.mod_add_div (x+r) 10
  have hra : (x+lo)%10 < 10 := Nat.mod_lt _ (by decide)
  have hrr : (x+r)%10 < 10 := Nat.mod_lt _ (by decide)
  rw [ho] at hmr
  refine ⟨(x+lo)/10, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem append_arithmetic (y lo q hi delay z : Nat)
    (hy : y ≤ 18) (hl : lo ≤ 1)
    (hz : z = (y+lo)%10+delay) (ho : (y+q)/10 = hi) :
    ∃ b : Nat, b ≤ 1 ∧
      10*b ≤ y+lo ∧ y+lo ≤ 10*b+9 ∧
      10*hi ≤ y+q ∧ y+q ≤ 10*hi+9 ∧
      z+10*b = y+lo+delay := by
  have hma := Nat.mod_add_div (y+lo) 10
  have hmq := Nat.mod_add_div (y+q) 10
  have hra : (y+lo)%10 < 10 := Nat.mod_lt _ (by decide)
  have hrq : (y+q)%10 < 10 := Nat.mod_lt _ (by decide)
  rw [ho] at hmq
  refine ⟨(y+lo)/10, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private def ScalarCompatible (d : HeadData)
    (x y z r q s a b c : Nat) : Prop :=
  x ≤ 18 ∧ y ≤ 18 ∧ z ≤ 18 ∧
  r ≤ 1 ∧ q ≤ 1 ∧ s ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
  10*a ≤ x+d.lo1 ∧ x+d.lo1 ≤ 10*a+9 ∧
  10*d.hi1 ≤ x+r ∧ x+r ≤ 10*d.hi1+9 ∧
  y+10*a+10*d.hi1 = 2*x+d.lo1+r ∧
  10*b ≤ y+d.lo2 ∧ y+d.lo2 ≤ 10*b+9 ∧
  10*d.hi2 ≤ y+q ∧ y+q ≤ 10*d.hi2+9 ∧
  z+10*b = y+d.lo2+d.delay2 ∧
  10*c ≤ z+d.lo3 ∧ z+d.lo3 ≤ 10*c+9 ∧
  10*d.hi3 ≤ z+s ∧ z+s ≤ 10*d.hi3+9 ∧
  d.w+10*c+10*d.hi3 = 2*z+d.lo3+s

private def ScalarGood (d : HeadData) : Prop :=
  ∀ x y z r q s a b c : Nat,
    ScalarCompatible d x y z r q s a b c →
      x = d.x ∧ y = d.y ∧ z = d.z

private theorem scalar_00 :
    ScalarGood (blockData ⟨0, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_01 :
    ScalarGood (blockData ⟨1, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_02 :
    ScalarGood (blockData ⟨2, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_03 :
    ScalarGood (blockData ⟨3, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_04 :
    ScalarGood (blockData ⟨4, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_05 :
    ScalarGood (blockData ⟨5, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_07 :
    ScalarGood (blockData ⟨7, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_08 :
    ScalarGood (blockData ⟨8, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_09 :
    ScalarGood (blockData ⟨9, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_10 :
    ScalarGood (blockData ⟨10, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_12 :
    ScalarGood (blockData ⟨12, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_13 :
    ScalarGood (blockData ⟨13, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_14 :
    ScalarGood (blockData ⟨14, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_15 :
    ScalarGood (blockData ⟨15, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_16 :
    ScalarGood (blockData ⟨16, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_17 :
    ScalarGood (blockData ⟨17, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_18 :
    ScalarGood (blockData ⟨18, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_19 :
    ScalarGood (blockData ⟨19, by decide⟩) := by
  dsimp only [ScalarGood, ScalarCompatible, blockData]
  intro x y z r q s a b c h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,he1,
    hbL,hbU,hqL,hqU,he2,hcL,hcU,hsL,hsU,he3⟩
  omega

private theorem scalar_all :
    ∀ k : Fin 20, k.val ≠ 6 → k.val ≠ 11 → ScalarGood (blockData k) :=
  (Fin.cases (fun _ _ => scalar_00) (Fin.cases (fun _ _ => scalar_01) (Fin.cases (fun _ _ => scalar_02) (Fin.cases (fun _ _ => scalar_03) (Fin.cases (fun _ _ => scalar_04) (Fin.cases (fun _ _ => scalar_05) (Fin.cases (fun h _ => False.elim (h rfl)) (Fin.cases (fun _ _ => scalar_07) (Fin.cases (fun _ _ => scalar_08) (Fin.cases (fun _ _ => scalar_09) (Fin.cases (fun _ _ => scalar_10) (Fin.cases (fun _ h => False.elim (h rfl)) (Fin.cases (fun _ _ => scalar_12) (Fin.cases (fun _ _ => scalar_13) (Fin.cases (fun _ _ => scalar_14) (Fin.cases (fun _ _ => scalar_15) (Fin.cases (fun _ _ => scalar_16) (Fin.cases (fun _ _ => scalar_17) (Fin.cases (fun _ _ => scalar_18) (Fin.cases (fun _ _ => scalar_19) (fun i => Fin.elim0 i)))))))))))))))))))))

private theorem run_prefix_true (u : Nat) (C : List Nat) (N M : Nat)
    (hf : (compactRun u C N).2 = true) (hMN : M ≤ N) :
    (compactRun u C M).2 = true := by
  apply (compactRun_snd u C M).mpr
  intro j hj
  exact (compactRun_snd u C N).mp hf j (by omega)

private theorem row_length_lower (C : List Nat) (hl : 4 ≤ C.length) (t : Nat) :
    3 ≤ (compactRun 0 C t).1.length := by
  have h := CompactDonorGeometry.compactRun_length_schedule 0 C (by omega) t
  by_cases hc : t%4=1 ∨ t%4=2
  · rw [if_pos hc] at h
    omega
  · rw [if_neg hc] at h
    omega

private theorem deleting_length (C : List Nat) (hl : 4 ≤ C.length)
    (t : Nat) (ht : t%4 = 0) :
    4 ≤ (compactRun 0 C t).1.length := by
  have h := CompactDonorGeometry.compactRun_length_schedule 0 C (by omega) t
  have hc : ¬ (t%4=1 ∨ t%4=2) := by omega
  rw [if_neg hc] at h
  omega

private theorem deleting_anchor (C : List Nat)
    (hb : Bounded C) (hs : C.reverse = C)
    (hf : (compactRun 0 C 81).2 = true)
    (t : Nat) (ht : t ≤ 80) (hphase : t%4 = 0) :
    digitAt (compactRun 0 C t).1 0 = donorHead t := by
  have hrows : Bounded (compactRun 0 C t).1 ∧
      ((compactRun 0 C t).1).reverse = (compactRun 0 C t).1 := by
    cases t with
    | zero => exact ⟨hb,hs⟩
    | succ j => exact CompactPositiveRows.compactRun_positive_rows 0 C j
  have h := CompactDeletingHeadMatch.compactOK_deleting_head_matches_donor
    0 t (compactRun 0 C t).1 (by decide) hphase hrows.2 hrows.1
    (flag_of_prefix 0 C 81 t hf (by omega))
  simpa only [donorHead, Nat.add_zero] using h

private theorem block_time_bounds (k : Fin 20) :
    (4*k.val)%4 = 0 ∧ 4*k.val+3 < 81 ∧
    4*k.val+4 ≤ 80 ∧ (4*k.val+4)%4 = 0 := by
  have hk : k.val < 20 := k.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem ordinary_block (C : List Nat)
    (hb : Bounded C) (hs : C.reverse = C) (hl : 4 ≤ C.length)
    (hf : (compactRun 0 C 81).2 = true)
    (k : Fin 20) (h6 : k.val ≠ 6) (h11 : k.val ≠ 11) :
    digitAt (compactRun 0 C (4*k.val+1)).1 0 = donorHead (4*k.val+1) ∧
    digitAt (compactRun 0 C (4*k.val+2)).1 0 = donorHead (4*k.val+2) ∧
    digitAt (compactRun 0 C (4*k.val+3)).1 0 = donorHead (4*k.val+3) := by
  let d := blockData k
  let C1 := (compactRun 0 C (4*k.val+1)).1
  let C2 := (compactRun 0 C (4*k.val+2)).1
  let C3 := (compactRun 0 C (4*k.val+3)).1
  let C4 := (compactRun 0 C (4*k.val+4)).1
  let x := digitAt C1 0
  let y := digitAt C2 0
  let z := digitAt C3 0
  let r := entering d.lo1 C1 (C1.length-1)
  let q := entering d.lo2 C2 (C2.length-1)
  let s := entering d.lo3 C3 (C3.length-1)
  have hp1 := (ports_all k).1
  have hp2 := (ports_all k).2.1
  have hp3 := (ports_all k).2.2
  have hstart : 0 < C1.length := by
    have h := row_length_lower C hl (4*k.val+1)
    exact Nat.lt_of_lt_of_le (by decide : 0 < 3) h
  have ht := block_time_bounds k
  have hstep0 := compact_nondeleting_three_step 0 (4*k.val) 81 C
    ht.1 hstart hf ht.2.1
  have hstep :
      r ≤ 1 ∧ q ≤ 1 ∧ s ≤ 1 ∧
      y = (x+d.lo1)%10+(x+r)%10 ∧
      z = (y+d.lo2)%10+d.delay2 ∧
      digitAt C4 0 = (z+d.lo3)%10+(z+s)%10 ∧
      (x+r)/10 = d.hi1 ∧ (y+q)/10 = d.hi2 ∧ (z+s)/10 = d.hi3 := by
    simpa only [hp1,hp2,hp3] using hstep0
  rcases hstep with ⟨hr,hq,hsr,he1,he2,he3,ho1,ho2,ho3⟩
  have hx : x ≤ 18 :=
    digitAt_bound (CompactPositiveRows.compactRun_positive_rows 0 C (4*k.val)).1 0
  have hy : y ≤ 18 := by
    have h := digitAt_bound
      (CompactPositiveRows.compactRun_positive_rows 0 C (4*k.val+1)).1 0
    simpa only [Nat.add_assoc] using h
  have hz : z ≤ 18 := by
    have h := digitAt_bound
      (CompactPositiveRows.compactRun_positive_rows 0 C (4*k.val+2)).1 0
    simpa only [Nat.add_assoc] using h
  have hlo1 : d.lo1 ≤ 1 := by
    have h := donor_lo_bit 0 (4*k.val+1)
    rw [hp1] at h
    exact h
  have hlo2 : d.lo2 ≤ 1 := by
    have h := donor_lo_bit 0 (4*k.val+2)
    rw [hp2] at h
    exact h
  have hlo3 : d.lo3 ≤ 1 := by
    have h := donor_lo_bit 0 (4*k.val+3)
    rw [hp3] at h
    exact h
  have hw : digitAt C4 0 = d.w :=
    (deleting_anchor C hb hs hf (4*k.val+4)
      ht.2.2.1 ht.2.2.2).trans (heads_all k).2.2.2
  rw [hw] at he3
  obtain ⟨a,ha,haL,haU,hrL,hrU,hae⟩ :=
    pair_arithmetic x d.lo1 r d.hi1 y hx hlo1 he1 ho1
  obtain ⟨b,hbq,hbL,hbU,hqL,hqU,hbe⟩ :=
    append_arithmetic y d.lo2 q d.hi2 d.delay2 z hy hlo2 he2 ho2
  obtain ⟨c,hc,hcL,hcU,hsL,hsU,hce⟩ :=
    pair_arithmetic z d.lo3 s d.hi3 d.w hz hlo3 he3 ho3
  have hcompat : ScalarCompatible d x y z r q s a b c :=
    ⟨hx,hy,hz,hr,hq,hsr,ha,hbq,hc,haL,haU,hrL,hrU,hae,
      hbL,hbU,hqL,hqU,hbe,hcL,hcU,hsL,hsU,hce⟩
  have hout := scalar_all k h6 h11 x y z r q s a b c hcompat
  exact ⟨hout.1.trans (heads_all k).1.symm,
    hout.2.1.trans (heads_all k).2.1.symm,
    hout.2.2.trans (heads_all k).2.2.1.symm⟩

private def Allowed (t x : Nat) : Prop :=
  x = donorHead t ∨
    (t = 25 ∧ x = 6) ∨ (t = 26 ∧ x = 12) ∨
    (t = 27 ∧ x = 9) ∨ (t = 45 ∧ x = 9)

private theorem middle_three
    {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (h : [a0,a1,a2,a3,a4] = [b0,b1,b2,b3,b4]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have h1 := (List.cons.inj h).2
  have h2 := (List.cons.inj h1).2
  exact ⟨(List.cons.inj h1).1, (List.cons.inj h2).1,
    (List.cons.inj (List.cons.inj h2).2).1⟩

private theorem block_twenty_four (C : List Nat)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 81).2 = true) :
    Allowed 25 (digitAt (compactRun 0 C 25).1 0) ∧
    Allowed 26 (digitAt (compactRun 0 C 26).1 0) ∧
    Allowed 27 (digitAt (compactRun 0 C 27).1 0) := by
  have hd : donorHead 25 = 8 ∧ donorHead 26 = 17 ∧
      donorHead 27 = 14 ∧ donorHead 28 = 9 := by
    simpa only [HeadBinding, blockData] using
      (heads_all (⟨6, by decide⟩ : Fin 20))
  have hw := CompactExceptionalFlagWindows.compact_zero_window_twenty_four C
    (deleting_length C hl 24 (by decide))
    (run_prefix_true 0 C 81 29 hf (by decide))
  rcases hw.1 with h | h
  · have hc := middle_three h.1
    exact ⟨Or.inr (Or.inl ⟨rfl,hc.1⟩),
      Or.inr (Or.inr (Or.inl ⟨rfl,hc.2.1⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hc.2.2⟩)))⟩
  · have hc := middle_three h.1
    exact ⟨Or.inl (hc.1.trans hd.1.symm),
      Or.inl (hc.2.1.trans hd.2.1.symm),
      Or.inl (hc.2.2.trans hd.2.2.1.symm)⟩

private theorem block_forty_four (C : List Nat)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 81).2 = true) :
    Allowed 45 (digitAt (compactRun 0 C 45).1 0) ∧
    Allowed 46 (digitAt (compactRun 0 C 46).1 0) ∧
    Allowed 47 (digitAt (compactRun 0 C 47).1 0) := by
  have hd : donorHead 45 = 4 ∧ donorHead 46 = 9 ∧
      donorHead 47 = 13 ∧ donorHead 48 = 7 := by
    simpa only [HeadBinding, blockData] using
      (heads_all (⟨11, by decide⟩ : Fin 20))
  have hw := CompactExceptionalFlagWindows.compact_zero_window_forty_four C
    (deleting_length C hl 44 (by decide))
    (run_prefix_true 0 C 81 49 hf (by decide))
  rcases hw.1 with h | h
  · have hc := middle_three h.1
    exact ⟨Or.inl (hc.1.trans hd.1.symm),
      Or.inl (hc.2.1.trans hd.2.1.symm),
      Or.inl (hc.2.2.trans hd.2.2.1.symm)⟩
  · have hc := middle_three h.1
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hc.1⟩))),
      Or.inl (hc.2.1.trans hd.2.1.symm),
      Or.inl (hc.2.2.trans hd.2.2.1.symm)⟩

private theorem all_blocks (C : List Nat)
    (hb : Bounded C) (hs : C.reverse = C) (hl : 4 ≤ C.length)
    (hf : (compactRun 0 C 81).2 = true) (k : Fin 20) :
    Allowed (4*k.val+1) (digitAt (compactRun 0 C (4*k.val+1)).1 0) ∧
    Allowed (4*k.val+2) (digitAt (compactRun 0 C (4*k.val+2)).1 0) ∧
    Allowed (4*k.val+3) (digitAt (compactRun 0 C (4*k.val+3)).1 0) := by
  by_cases h6 : k.val = 6
  · simpa only [h6] using block_twenty_four C hl hf
  · by_cases h11 : k.val = 11
    · simpa only [h11] using block_forty_four C hl hf
    · have h := ordinary_block C hb hs hl hf k h6 h11
      exact ⟨Or.inl h.1, Or.inl h.2.1, Or.inl h.2.2⟩

/-- The first eighty heads of the SAME original zero-cut history agree
with its moving donor cut, except for the four exact listed alternatives.
The eighty-first flag supplies the deleting anchor at time eighty.
No full return or realization of an exceptional alternative is asserted. -/
theorem compact_zero_head_footprint
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 81).2 = true) :
    ∀ t : Nat, t < 80 →
      digitAt (compactRun 0 C t).1 0 =
        digitAt (run periodicDonor (t%8)) (place (t/8+1) (t%8)) ∨
      (t = 25 ∧ digitAt (compactRun 0 C t).1 0 = 6) ∨
      (t = 26 ∧ digitAt (compactRun 0 C t).1 0 = 12) ∨
      (t = 27 ∧ digitAt (compactRun 0 C t).1 0 = 9) ∨
      (t = 45 ∧ digitAt (compactRun 0 C t).1 0 = 9) := by
  intro t ht
  by_cases hp : t%4 = 0
  · exact Or.inl (deleting_anchor C hb hs hf t (by omega) hp)
  · let k : Fin 20 := ⟨t/4, by omega⟩
    have h := all_blocks C hb hs hl hf k
    have he : t = 4*k.val+t%4 := by
      dsimp only [k]
      omega
    have hr : t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
    rcases hr with hr | hr | hr
    · have hj : t = 4*k.val+1 := by omega
      simpa only [← hj, Allowed, donorHead] using h.1
    · have hj : t = 4*k.val+2 := by omega
      simpa only [← hj, Allowed, donorHead] using h.2.1
    · have hj : t = 4*k.val+3 := by omega
      simpa only [← hj, Allowed, donorHead] using h.2.2

#print axioms compact_nondeleting_three_step
#print axioms compact_zero_head_footprint
end Rec0Rotation.CompactHeadFootprint
