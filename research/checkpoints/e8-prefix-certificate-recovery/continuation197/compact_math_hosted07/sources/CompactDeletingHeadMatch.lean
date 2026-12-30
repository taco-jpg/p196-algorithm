import CompactCheck

/-! Exact original head agreement at a deleting phase. This does not assert
head agreement at nondeleting phases or existence of a compact return. -/
namespace Rec0Rotation.CompactDeletingHeadMatch
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem scalar_head_unique (h k c z w : Nat)
    (hh : h ≤ 18) (hk : k ≤ 18) (hc : c ≤ 1)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hd : (h+c)%10 = (k+c)%10)
    (ho : (h+z)/10 = (k+w)/10) : h = k := by
  omega

private theorem entering_bit (X : List Nat) (c p : Nat)
    (hb : ∀ a ∈ X, a ≤ 18) (hc : c ≤ 1) :
    entering c X p ≤ 1 :=
  norm_carry_le_one 10 (by decide) (X.take p) c
    (fun a ha => hb a (List.mem_of_mem_take ha)) hc

private theorem mirror_digit (X : List Nat) (hs : X.reverse = X)
    (p : Nat) (hp : p < X.length) :
    digitAt X (X.length-1-p) = digitAt X p := by
  have h : digitAt X.reverse p = digitAt X (X.length-1-p) := by
    simpa only [digitAt, gv] using gv_reverse X p hp
  rw [hs] at h
  exact h.symm

private theorem normalized_head (D : List Nat) (a : Nat)
    (h : D.head? = some a) : digitAt D 0 = a := by
  cases D with
  | nil => cases h
  | cons d T =>
    simpa only [List.head?_cons, Option.some.injEq, digitAt,
      List.getElem?_cons_zero, Option.getD_some] using h

private theorem head_outgoing (X : List Nat) (c : Nat)
    (hs : X.reverse = X) (hl : 0 < X.length) :
    (digitAt X 0 + entering c X (X.length-1))/10 = (norm 10 X c).2 := by
  have h := (cell_carry (X := X) c (p := X.length-1) (by omega)).1
  have he : X.length-1+1 = X.length := by omega
  have hm : digitAt X (X.length-1) = digitAt X 0 := by
    simpa only [Nat.sub_zero] using mirror_digit X hs 0 hl
  have hend : entering c X X.length = (norm 10 X c).2 := by
    simp only [entering, List.take_length]
  simpa only [he, hm, hend] using h

private theorem donor_bounded (t : Nat) :
    ∀ a ∈ run periodicDonor (t%8), a ≤ 18 := by
  have hb : Bounded periodicDonor := by
    unfold periodicDonor
    exact frame_bounded 4 (by intro a ha; cases ha)
  exact (run_aligned hb (t%8) (by omega)).2.1

private theorem donor_symmetric (i : Nat) :
    (run periodicDonor i).reverse = run periodicDonor i := by
  cases i with
  | zero =>
    simp only [run, periodicDonor, frame, reverse_rp, List.reverse_append,
      List.reverse_reverse, List.reverse_nil, List.append_nil,
      List.nil_append, List.append_assoc]
  | succ j => exact pairs_reverse _

private theorem donor_cut_fit (u t : Nat) (hu : u ≤ 19) :
    place (t/8+1) (t%8)+u < (run periodicDonor (t%8)).length := by
  rw [run_length, periodicDonor, frame_length]
  unfold place offset
  simp only [List.length_nil]
  omega

/-- A successful original deleting-phase flag forces the core head to be
the SAME donor coefficient at the SAME moving cut. No nondeleting phase
agreement, complete return, or additional port-matching premise is used. -/
theorem compactOK_deleting_head_matches_donor
    (u t : Nat) (C : List Nat) (hu : u ≤ 19) (ht : t%4 = 0)
    (hs : C.reverse = C) (hb : ∀ a ∈ C, a ≤ 18)
    (hf : compactOK t (donorPort u t) C = true) :
    digitAt C 0 =
      digitAt (run periodicDonor (t%8)) (place (t/8+1) (t%8)+u) := by
  let D := run periodicDonor (t%8)
  let p := place (t/8+1) (t%8)+u
  let c := lowCarry (phaseIter 0 (t%8))
  let r := donorPort u t
  have hD : ∀ a ∈ D, a ≤ 18 := donor_bounded t
  have hsD : D.reverse = D := donor_symmetric (t%8)
  have hp : p < D.length := donor_cut_fit u t hu
  have hc : c ≤ 1 := (finite_phase_identities _).1
  have hrlo : r.lo = entering c D p := rfl
  have hrhi : r.hi = entering c D (D.length-p) := rfl
  have hlo : r.lo ≤ 1 := by
    rw [hrlo]
    exact entering_bit D c p hD hc
  have hf' : (norm 10 C r.lo).2 = r.hi ∧
      (norm 10 C r.lo).1.head? = some r.delay := by
    simpa only [r, compactOK, ht, if_true, Bool.and_eq_true,
      decide_eq_true_eq] using hf
  have hl : 0 < C.length := by
    cases C with
    | nil => cases hf'.2
    | cons a T => exact Nat.zero_lt_succ _
  let z := entering r.lo C (C.length-1)
  let w := entering c D (D.length-1-p)
  have hz : z ≤ 1 := entering_bit C r.lo _ hb hlo
  have hw : w ≤ 1 := entering_bit D c _ hD hc
  have houtC : (digitAt C 0+z)/10 = r.hi :=
    (head_outgoing C r.lo hs hl).trans hf'.1
  have hdC : (digitAt C 0+r.lo)%10 = r.delay :=
    (cell_carry (X := C) r.lo (p := 0) hl).2.trans
      (normalized_head _ r.delay hf'.2)
  have h4 : (t%8)%4 = 0 := by omega
  have h2 : (t%8)%2 = 0 := by omega
  have hrdelay : r.delay = digitAt (norm 10 D c).1 p := by
    simp only [r, donorPort, record, lag, D, p, c, h2, h4, if_true]
  have hdD : (digitAt D p+r.lo)%10 = r.delay := by
    have h := (cell_carry (X := D) c (p := p) hp).2
    rw [← hrlo, ← hrdelay] at h
    exact h
  have houtD : (digitAt D p+w)/10 = r.hi := by
    have h := (cell_carry (X := D) c
      (p := D.length-1-p) (by omega)).1
    have he : D.length-1-p+1 = D.length-p := by omega
    have hm := mirror_digit D hsD p hp
    rw [he, hm, ← hrhi] at h
    exact h
  exact scalar_head_unique (digitAt C 0) (digitAt D p) r.lo z w
    (digitAt_bound hb 0) (digitAt_bound hD p) hlo hz hw
    (hdC.trans hdD.symm) (houtC.trans houtD.symm)

#print axioms compactOK_deleting_head_matches_donor
end Rec0Rotation.CompactDeletingHeadMatch
