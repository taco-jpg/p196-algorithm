import CompactPeriodicHeadFootprint
import CompactRootPredecessor
import CompactFreeOddRootBridge
import Lean.PrivateName

/-! Actual finite spatial chains from an original eighty-step Compact
certificate. The carry interfaces are defined by the same normalized rows.
Their eighty-periodicity is derived from the original return equality.
No fixed center or terminal profile is inferred. -/
namespace Rec0Rotation.CompactCapExtraction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

macro "capExtractPeriodicRun" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.periodic_run))
macro "capExtractDonorPeriod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.donor_port_periodic))
macro "capExtractRowsBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.same_row_bounds))
macro "capExtractStepRows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPositiveRows
    `Rec0Rotation.CompactPositiveRows.step_rows_of_delay))
macro "capExtractStepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

def coreRow (u : Nat) (C : List Nat) (t : Nat) : List Nat :=
  (compactRun u C t).1

/-- The actual two normalization carries at a spatial cut. -/
def cutPort (t : Nat) (p : Port) (C : List Nat) (r : Nat) : Port :=
  let D := (norm 10 C p.lo).1
  ⟨entering p.lo C r, entering p.lo C (C.length-r),
    if t%4=0 then digitAt D r
    else if t%2=0 then
      if r=0 then p.delay else digitAt D (C.length-r)
    else 0⟩

def actualPort (C : List Nat) (r t : Nat) : Port :=
  cutPort t (donorPort 0 t) (coreRow 0 C t) r

def actualColumn (C : List Nat) (r t : Nat) : Nat :=
  digitAt (coreRow 0 C t) r

def profileEighty (C : List Nat) (r : Nat) : Time80 → Port :=
  fun t => actualPort C r t.val

def columnEighty (C : List Nat) (r : Nat) : Time80 → Nat :=
  fun t => actualColumn C r t.val

private theorem normalized_digit_bound (C : List Nat) (c r : Nat) :
    digitAt (norm 10 C c).1 r ≤ 9 := by
  unfold digitAt
  cases h : (norm 10 C c).1[r]? with
  | none => simp
  | some a =>
    have ha := norm_digit_lt 10 (by decide) C c a (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega

private theorem cut_valid (t : Nat) (p : Port) (C : List Nat) (r : Nat)
    (hp : Valid t p) (hb : Bounded C) :
    Valid t (cutPort t p C r) := by
  have hc (j : Nat) : entering p.lo C j ≤ 1 :=
    norm_carry_le_one 10 (by decide) (C.take j) p.lo
      (fun a ha => hb a (List.mem_of_mem_take ha)) hp.1
  refine ⟨hc r,hc (C.length-r),?_,?_⟩
  · change (if t%4=0 then digitAt (norm 10 C p.lo).1 r
      else if t%2=0 then
        if r=0 then p.delay else digitAt (norm 10 C p.lo).1 (C.length-r)
      else 0) ≤ 9
    by_cases h4 : t%4=0
    · simp only [if_pos h4]
      exact normalized_digit_bound C p.lo r
    · simp only [if_neg h4]
      by_cases h2 : t%2=0
      · simp only [if_pos h2]
        by_cases hr : r=0
        · simpa only [if_pos hr] using hp.2.2.1
        · simpa only [if_neg hr] using normalized_digit_bound C p.lo (C.length-r)
      · simp only [if_neg h2]
        omega
  · intro hg
    have h2 : t%2 ≠ 0 := by
      unfold W20ScalarT240.clock at hg
      split at hg <;> omega
    have h4 : t%4 ≠ 0 := by omega
    simp only [cutPort,if_neg h4,if_neg h2]

private theorem append_last_digit (D : List Nat) (d : Nat) :
    digitAt (D++[d]) D.length = d := by
  simp only [digitAt,List.getElem?_append_right (Nat.le_refl D.length),
    Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]

private theorem step_digit (t : Nat) (p : Port) (C : List Nat) (r : Nat)
    (hr : r+1 < C.length) :
    let D := (norm 10 C p.lo).1
    digitAt (compactStep t p C) r =
      if t%4=0 then digitAt D (r+1)+digitAt D (C.length-1-r)
      else if t%2=0 then
        digitAt D r+(if r=0 then p.delay else digitAt D (C.length-r))
      else digitAt D r+digitAt D (C.length-1-r) := by
  let D := (norm 10 C p.lo).1
  have hD : D.length=C.length := norm_length _ _ _
  change digitAt (compactStep t p C) r =
    (if t%4=0 then digitAt D (r+1)+digitAt D (C.length-1-r)
    else if t%2=0 then
      digitAt D r+(if r=0 then p.delay else digitAt D (C.length-r))
    else digitAt D r+digitAt D (C.length-1-r))
  by_cases h4 : t%4=0
  · simp only [compactStep,if_pos h4]
    change digitAt (pairs D.tail) r =
      digitAt D (r+1)+digitAt D (C.length-1-r)
    have htail : r < D.tail.length := by rw [List.length_tail,hD]; omega
    have hi : (D.tail.length-1-r)+1 = C.length-1-r := by
      rw [List.length_tail,hD]
      omega
    rw [digitAt_pairs (Z:=D.tail) (p:=r) htail]
    simp only [digitAt,List.getElem?_tail]
    rw [hi]
  · by_cases h2 : t%2=0
    · simp only [compactStep,if_neg h4,if_pos h2]
      change digitAt (pairs (D++[p.delay])) r =
        digitAt D r+(if r=0 then p.delay else digitAt D (C.length-r))
      have he : r < (D++[p.delay]).length := by
        rw [List.length_append,List.length_singleton,hD]
        omega
      have hi : (D++[p.delay]).length-1-r = C.length-r := by
        rw [List.length_append,List.length_singleton,hD]
        omega
      rw [digitAt_pairs (Z:=D++[p.delay]) (p:=r) he,hi,
        digitAt_append (Z:=D) (p:=r) (by rw [hD]; omega) [p.delay]]
      by_cases hz : r=0
      · subst r
        simp only [if_pos rfl,Nat.sub_zero,ite_true]
        rw [← hD,append_last_digit]
      · simp only [if_neg hz]
        rw [digitAt_append (Z:=D) (p:=C.length-r) (by rw [hD]; omega) [p.delay]]
    · simp only [compactStep,if_neg h4,if_neg h2]
      change digitAt (pairs D) r = digitAt D r+digitAt D (C.length-1-r)
      rw [digitAt_pairs (Z:=D) (p:=r) (by rw [hD]; omega),hD]

private theorem compact_column_step
    (t : Nat) (p : Port) (C : List Nat) (r : Nat)
    (hp : Valid t p) (hb : Bounded C) (hs : C.reverse=C)
    (hr : r+1 < C.length) :
    Step t (cutPort t p C r) (digitAt C r)
      (digitAt (compactStep t p C) r) (cutPort t p C (r+1)) := by
  let a := C.length-(r+1)
  have ha : a < C.length := by dsimp only [a]; omega
  have ha1 : a+1=C.length-r := by dsimp only [a]; omega
  have ha2 : a=C.length-1-r := by dsimp only [a]; omega
  have href : digitAt C.reverse r = digitAt C a := by
    unfold digitAt a
    rw [List.getElem?_reverse (by omega),
      show C.length-1-r=C.length-(r+1) by omega]
  rw [hs] at href
  have low := cell_carry (X:=C) p.lo (p:=r) (by omega)
  have high := cell_carry (X:=C) p.lo (p:=a) ha
  rw [← href,ha1] at high
  have hn := capExtractStepRows t p C hp.2.2.1
  refine ⟨cut_valid t p C r hp hb,digitAt_bound hb r,
    digitAt_bound hn.1 r,low.1,high.1,?_⟩
  change Emit t (cutPort t p C r).delay
      ((digitAt C r+entering p.lo C r)%10)
      ((digitAt C r+entering p.lo C a)%10)
      (digitAt (compactStep t p C) r) ∧
    W20Spatial.Bind t ((digitAt C r+entering p.lo C a)%10)
      (digitAt (compactStep t p C) r) (cutPort t p C (r+1)).delay
  rw [low.2,high.2,ha2,step_digit t p C r hr]
  have hi : C.length-(r+1)=C.length-1-r := by omega
  have hnz : r+1 ≠ 0 := by omega
  by_cases h4 : t%4=0
  · have h2 : t%2=0 := by omega
    simp [Emit,W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,
      cutPort,h4,h2,hi,Nat.add_comm]
  · by_cases h2 : t%2=0
    · simp [Emit,W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,
        cutPort,h4,h2,hnz,hi]
    · simp [Emit,W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,
        cutPort,h4,h2,hi]

private theorem head_digit {D : List Nat} {d : Nat}
    (h : D.head?=some d) : digitAt D 0=d := by
  cases D with
  | nil => simp at h
  | cons a D =>
    simp only [List.head?_cons,Option.some.injEq] at h
    simpa only [digitAt,List.getElem?_cons_zero,Option.getD_some] using h

private theorem cut_zero (t : Nat) (p : Port) (C : List Nat)
    (hp : Valid t p) (hf : compactOK t p C=true) :
    cutPort t p C 0=p := by
  have hc : (norm 10 C p.lo).2=p.hi := by
    have h := hf
    simp only [compactOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have hd (h4 : t%4=0) : digitAt (norm 10 C p.lo).1 0=p.delay := by
    apply head_digit
    have h := hf
    simp only [compactOK,if_pos h4,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2
  cases p with
  | mk lo hi delay =>
    simp only [cutPort,Port.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · simp only [entering,List.take_zero,norm_nil]
    · simpa only [entering,Nat.sub_zero,List.take_length] using hc
    · by_cases h4 : t%4=0
      · simpa only [if_pos h4] using hd h4
      · simp only [if_neg h4]
        by_cases h2 : t%2=0
        · simp only [if_pos h2,if_pos rfl,ite_true]
        · have hg : W20ScalarT240.clock t=0 := by
            simp only [W20ScalarT240.clock,if_neg h2]
          simpa only [if_neg h2] using (hp.2.2.2 hg).symm

private theorem donor_valid (u t : Nat) : Valid t (donorPort u t) := by
  have hb : Bounded periodicDonor := by
    unfold periodicDonor
    exact frame_bounded 4 (by intro a ha; cases ha)
  have hr : Bounded (run periodicDonor (t%8)) :=
    (run_aligned hb (t%8) (by omega)).2.1
  exact record_valid t (t%8) (place (t/8+1) (t%8)+u) rfl hr

private theorem check_parts (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) :
    (compactRun u C 80).2=true ∧ (compactRun u C 80).1=C := by
  simpa only [compactCheck,Bool.and_eq_true,decide_eq_true_eq] using h

/-- The original fixed return forces the entire row to repeat after80. -/
theorem compact_check_rows_periodic (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) (t : Nat) :
    coreRow u C (80+t)=coreRow u C t := by
  have hr := (check_parts u C h).2
  have he := congrArg (fun r : List Nat × Bool => r.1)
    (capExtractPeriodicRun u 1 t C)
  simpa only [coreRow,Nat.mul_one,hr] using he

private theorem rows_multiple (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) (j t : Nat) :
    coreRow u C (80*j+t)=coreRow u C t := by
  induction j with
  | zero => simp only [Nat.mul_zero,Nat.zero_add]
  | succ j ih =>
    rw [show 80*(j+1)+t=80+(80*j+t) by omega,
      compact_check_rows_periodic u C h (80*j+t),ih]

private theorem row_mod (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) (n : Nat) :
    coreRow u C n=coreRow u C (n%80) := by
  have he : 80*(n/80)+n%80=n := by omega
  simpa only [he] using rows_multiple u C h (n/80) (n%80)

private theorem donor_mod (u n : Nat) :
    donorPort u n=donorPort u (n%80) := by
  have he : 80*(n/80)+n%80=n := by omega
  simpa only [he] using capExtractDonorPeriod u (n/80) (n%80)

private theorem actual_port_mod (C : List Nat)
    (h : compactCheck 0 C=true) (r n : Nat) :
    actualPort C r n=actualPort C r (n%80) := by
  have h4 : (n%80)%4=n%4 := by omega
  have h2 : (n%80)%2=n%2 := by omega
  unfold actualPort
  rw [row_mod 0 C h n,donor_mod 0 n]
  simp only [cutPort,h4,h2]

/-- Every interface and column is the eighty-periodic lift of its actual
first80 entries. Periodicity is a consequence, not an extra cap premise. -/
theorem compact_check_profiles_are_lifts (C : List Nat)
    (h : compactCheck 0 C=true) (r : Nat) :
    liftEighty (profileEighty C r)=(fun i : Time => actualPort C r i.val) ∧
      liftEighty (columnEighty C r)=(fun i : Time => actualColumn C r i.val) := by
  constructor
  · funext i
    exact (actual_port_mod C h r i.val).symm
  · funext i
    change digitAt (coreRow 0 C (i.val%80)) r=digitAt (coreRow 0 C i.val) r
    rw [row_mod 0 C h i.val]

private theorem local_flag (C : List Nat) (h : compactCheck 0 C=true)
    (t : Nat) (ht : t<80) :
    compactOK t (donorPort 0 t) (coreRow 0 C t)=true := by
  apply (compactOK_iff 0 t _).mpr
  have hf := (compactRun_snd 0 C 80).mp (check_parts 0 C h).1 t ht
  simpa only [coreRow,compactRun_fst] using hf

/-- A finite chain of actual adjacent spatial columns, including the
time239-to0 seam. The terminal profile remains the computed interface;
any fixed-root identification must be supplied separately. -/
theorem compact_check_cap_links (C : List Nat) (hb : Bounded C)
    (hs : C.reverse=C) (h : compactCheck 0 C=true)
    (k : Nat) (hk : k+2 ≤ C.length) :
    liftEighty (profileEighty C 0)=zeroDonorProfile ∧
      ∀ r : Nat, r<k →
        Link (liftEighty (profileEighty C r))
          (liftEighty (columnEighty C r))
          (liftEighty (profileEighty C (r+1))) := by
  constructor
  · funext i
    change cutPort (i.val%80) (donorPort 0 (i.val%80))
      (coreRow 0 C (i.val%80)) 0=donorPort 0 i.val
    rw [cut_zero _ _ _ (donor_valid 0 (i.val%80))
      (local_flag C h (i.val%80) (Nat.mod_lt _ (by decide)))]
    exact (donor_mod 0 i.val).symm
  · intro r hr i
    let t := i.val%80
    have ht : t<80 := Nat.mod_lt _ (by decide)
    have htick : (tick i).val%80=(t+1)%80 := by
      dsimp only [tick,t]
      omega
    have hrow := capExtractRowsBounds 0 C hb hs t
    have hp : r+1 < (coreRow 0 C t).length := by
      have hC : 0<C.length := by omega
      have he := CompactDonorGeometry.compactRun_length_schedule 0 C hC t
      change (coreRow 0 C t).length =
        (if t%4=1 ∨ t%4=2 then C.length-1 else C.length) at he
      split at he <;> omega
    have he := compact_column_step t (donorPort 0 t) (coreRow 0 C t) r
      (donor_valid 0 t) hrow.1 hrow.2 hp
    have hnext : compactStep t (donorPort 0 t) (coreRow 0 C t)=
        coreRow 0 C (t+1) := rfl
    rw [hnext,row_mod 0 C h (t+1)] at he
    change Step i.val (actualPort C r t) (actualColumn C r t)
      (actualColumn C r ((tick i).val%80)) (actualPort C (r+1) t)
    rw [htick]
    have hphase : i.val%4=t%4 := by dsimp only [t]; omega
    apply (capExtractStepPhase i.val _ _ _ _).mpr
    rw [hphase]
    exact (capExtractStepPhase t _ _ _ _).mp he

#print axioms compact_check_rows_periodic
#print axioms compact_check_profiles_are_lifts
#print axioms compact_check_cap_links
end Rec0Rotation.CompactCapExtraction
