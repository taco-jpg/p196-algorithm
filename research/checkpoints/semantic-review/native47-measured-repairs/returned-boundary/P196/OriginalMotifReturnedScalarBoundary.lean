import P196.OriginalMotifScalarCoreBoundary

/-!
Finite original scalar return gives a complete finite legal boundary calendar.
Caps are extracted from the SAME original scalarCore value at exponent one,
with one common width S. Their return is literal numeric equality.
The chosen growth at the last edge uses the initial outgoing edge transported
across the actual Frame return. No arbitrary schedule or safety transfer.
The local scalar-target and repunit proofs are credited literal adapters from
the already reviewed CoreBoundary and BoundaryForward sources.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifReturnedScalarBoundary
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarCoreBoundary
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem repunit_succ (L : Nat) :
    scalarRepunit (L+1)=scalarRepunit L+10^L := by
  simp only [scalarRepunit,value,Nat.one_mul]

private theorem repunit_nine (L : Nat) : 9*scalarRepunit L+1=10^L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [repunit_succ,Nat.pow_succ,Nat.mul_add]
    omega

private def edge_source_transport {a b a' : Frame}
    (e : MotifEdge a b) (h : a = a') : MotifEdge a' b := by
  cases h
  exact e

private def edge_transport {a b a' b' : Frame}
    (e : MotifEdge a b) (ha : a = a') (hb : b = b') : MotifEdge a' b' := by
  cases ha
  cases hb
  exact e

private theorem edge_transport_overflow {a b a' b' : Frame}
    (e : MotifEdge a b) (ha : a = a') (hb : b = b') :
    (edge_transport e ha hb).overflow = e.overflow := by
  cases ha
  cases hb
  rfl

private theorem edge_source_transport_overflow {a b a' : Frame}
    (e : MotifEdge a b) (h : a = a') :
    (edge_source_transport e h).overflow = e.overflow := by
  cases h
  rfl

private theorem packed_caps
    (S L x y d n : Nat)
    (hx : x < 10^S) (hd : d ≤ 9)
    (hw : decimalLength n = 2*S+L)
    (hn : n = scalarPacked S L x y d) :
    n % 10^S = x ∧ n / 10^(decimalLength n-S) = y := by
  have hH : 0 < 10^S := Nat.pow_pos (by decide)
  have hP : 0 < 10^L := Nat.pow_pos (by decide)
  have hr := repunit_nine L
  have hm := Nat.mul_le_mul_right (scalarRepunit L) hd
  have hmid : d*scalarRepunit L < 10^L := by omega
  have hp : n = x+10^S*(d*scalarRepunit L+10^L*y) := hn
  have hlo : n % 10^S = x := by
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hdiv : n/10^S = d*scalarRepunit L+10^L*y := by
    rw [hp, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hpow : 10^(decimalLength n-S) = 10^S*10^L := by
    have he : decimalLength n-S = S+L := by omega
    rw [he, Nat.pow_add]
  refine ⟨hlo, ?_⟩
  rw [hpow, ← Nat.div_div_eq_div_mul, hdiv,
    Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hmid, Nat.zero_add]

/-- A finite full original scalar return supplies a legal cap return.
Every cap is the canonical quotient or remainder of the same projected
original row. The positive period supplies the outgoing edge at the seam. -/
theorem returned_scalar_core_legal_calendar_with_growth
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    let S := (f 0).left.length+1
    let n := fun j => V ((scalarCore (f j)).word 1)
    let x := fun j => n j % 10^S
    let y := fun j => n j / 10^(decimalLength (n j)-S)
    let d := fun j =>
      (f j).motif.getD 0 0-9*((f j).motif.getD 0 0/10)
    0 < S ∧
      x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
      ∃ grow : Nat → Nat,
        (∀ j (hj : j < p),
          grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow) ∧
        ∀ j, j < p →
          LegalScalarBoundary S (x j) (y j) (d j)
            (x (j+1)) (y (j+1)) (d (j+1)) (grow j) := by
  classical
  let S := (f 0).left.length+1
  let n := fun j => V ((scalarCore (f j)).word 1)
  let x := fun j => n j % 10^S
  let y := fun j => n j / 10^(decimalLength (n j)-S)
  let d := fun j =>
    (f j).motif.getD 0 0-9*((f j).motif.getD 0 0/10)
  change 0 < S ∧ x p=x 0 ∧ y p=y 0 ∧ d p=d 0 ∧
    ∃ grow : Nat → Nat,
      (∀ j (hj : j < p),
        grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow) ∧
      ∀ j, j < p → LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (grow j)
  have hlen : ∀ j, j ≤ p → (f j).left.length = (f 0).left.length := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      have hs := (returning_cycle_rigid_left p f e hreturn j (by omega)).1
      exact hs.trans (ih (by omega))
  have hscalar : ∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact fun _ => hinitial
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h6 | h12
      · exact Or.inr (edge_scalar_target (e j (by omega)) 6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j (by omega)) 12 (Or.inr rfl) h12)
  obtain ⟨c, v, hc, hcore, hfields⟩ :=
    returned_scalar_core_projection p f e hreturn hinitial
  let ve : ∀ j, j < p →
      MotifEdge (scalarCore (f j)) (scalarCore (f (j+1))) :=
    fun j hj => edge_transport (v j hj) (hcore j) (hcore (j+1))
  have hve : ∀ j (hj : j < p), (ve j hj).overflow = (e j hj).overflow := by
    intro j hj
    exact (edge_transport_overflow (v j hj) (hcore j)
      (hcore (j+1))).trans (hfields j hj).1
  let next : ∀ j, j < p →
      Σ b : Frame, MotifEdge (scalarCore (f (j+1))) b :=
    fun j hj =>
      if hnext : j+1 < p then
        ⟨scalarCore (f ((j+1)+1)), ve (j+1) hnext⟩
      else
        ⟨scalarCore (f 1), edge_source_transport (ve 0 hp) (by
          have heq : j+1=p := by omega
          rw [heq, hreturn])⟩
  let grow : Nat → Nat := fun j =>
    if hj : j < p then (next j hj).2.overflow else 0
  have hnreturn : n p = n 0 := by
    dsimp only [n]
    rw [hreturn]
  refine ⟨by dsimp only [S]; omega, ?_, ?_, ?_, grow, ?_, ?_⟩
  · exact congrArg (fun z : Nat => z % 10^S) hnreturn
  · exact congrArg (fun z : Nat => z / 10^(decimalLength z-S)) hnreturn
  · dsimp only [d]
    rw [hreturn]
  · intro j hj
    have hgr : grow j=(next j hj).2.overflow := by
      simp only [grow, dif_pos hj]
    rw [hgr]
    have overflow_index (i i' : Nat) (hi : i < p) (hi' : i' < p)
        (hii : i = i') : (e i hi).overflow = (e i' hi').overflow := by
      cases hii
      rfl
    by_cases hn : j+1 < p
    · have hmod : (j+1)%p=j+1 := Nat.mod_eq_of_lt hn
      have hnext : next j hj =
          ⟨scalarCore (f ((j+1)+1)), ve (j+1) hn⟩ := dif_pos hn
      have he := congrArg
        (fun z : Σ b : Frame, MotifEdge (scalarCore (f (j+1))) b =>
          z.2.overflow) hnext
      exact he.trans ((hve (j+1) hn).trans
        (overflow_index ((j+1)%p) (j+1) (Nat.mod_lt (j+1) hp) hn hmod).symm)
    · have heq : j+1=p := by omega
      have hmod : (j+1)%p=0 := by rw [heq, Nat.mod_self]
      have hs : scalarCore (f 0) = scalarCore (f (j+1)) := by
        rw [heq, hreturn]
      have hnext : next j hj =
          ⟨scalarCore (f 1), edge_source_transport (ve 0 hp) hs⟩ := dif_neg hn
      have he := congrArg
        (fun z : Σ b : Frame, MotifEdge (scalarCore (f (j+1))) b =>
          z.2.overflow) hnext
      exact he.trans ((edge_source_transport_overflow (ve 0 hp) hs).trans
        ((hve 0 hp).trans
          (overflow_index ((j+1)%p) 0 (Nat.mod_lt (j+1) hp) hp hmod).symm))
  · intro j hj
    let q := (f j).motif.getD 0 0
    have hq : q=6 ∨ q=12 := by
      rcases hscalar j (by omega) with h6 | h12
      · exact Or.inl (by dsimp only [q]; rw [h6] <;> rfl)
      · exact Or.inr (by dsimp only [q]; rw [h12] <;> rfl)
    have hm : (f j).motif = [q] := by
      rcases hscalar j (by omega) with h6 | h12
      · dsimp only [q]
        rw [h6] <;> rfl
      · dsimp only [q]
        rw [h12] <;> rfl
    have ht : (f (j+1)).motif = [18-q] :=
      edge_scalar_target (e j hj) q hq hm
    have hqt : (f (j+1)).motif.getD 0 0 = 18-q := by
      rw [ht] <;> rfl
    have hl : (f (j+1)).left.length = (f j).left.length :=
      (returning_cycle_rigid_left p f e hreturn j hj).1
    obtain ⟨Sj, X, Y, D, X', Y', D', hSj, hD, hD', legal, packs⟩ :=
      scalar_core_edge_legal (ve j hj) (next j hj).2 q hq hm hl
    have hSjS : Sj = S := by
      dsimp only [S]
      rw [hSj, hlen j (by omega)]
    rw [hSjS] at legal packs
    have bounds := legal
    dsimp only [LegalScalarBoundary] at bounds
    obtain ⟨hX, hYl, hYu, hX', hYl', hYu', hDig, hFlip, hg,
      hLow, hFlat, hGrowth⟩ := bounds
    have hD9 : D ≤ 9 := by rcases hDig with h | h <;> omega
    have hD9' : D' ≤ 9 := by omega
    have pp := packs 1
    have caps := packed_caps S
      (2*1+(scalarCore (f j)).center.toList.length+(ve j hj).overflow)
      X Y D (n j) hX hD9 pp.1 pp.2.1
    have caps' := packed_caps S
      (2*1+(scalarCore (f (j+1))).center.toList.length+(next j hj).2.overflow)
      X' Y' D' (n (j+1)) hX' hD9' pp.2.2.1 pp.2.2.2
    have hx : x j=X := caps.1
    have hy : y j=Y := caps.2
    have hx' : x (j+1)=X' := caps'.1
    have hy' : y (j+1)=Y' := caps'.2
    have hd : d j=D := hD.symm
    have hd' : d (j+1)=D' := by
      dsimp only [d]
      rw [hqt]
      exact hD'.symm
    have hgrow : grow j=(next j hj).2.overflow := by
      simp only [grow, dif_pos hj]
    rw [← hx, ← hy, ← hx', ← hy', ← hd, ← hd', ← hgrow] at legal
    exact legal

/-- The cap-return projection of the full growth-aware correspondence. -/
theorem returned_scalar_core_legal_calendar
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    let S := (f 0).left.length+1
    let n := fun j => V ((scalarCore (f j)).word 1)
    let x := fun j => n j % 10^S
    let y := fun j => n j / 10^(decimalLength (n j)-S)
    let d := fun j =>
      (f j).motif.getD 0 0-9*((f j).motif.getD 0 0/10)
    0 < S ∧
      x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
      ∃ grow : Nat → Nat,
        ∀ j, j < p →
          LegalScalarBoundary S (x j) (y j) (d j)
            (x (j+1)) (y (j+1)) (d (j+1)) (grow j) := by
  have h := returned_scalar_core_legal_calendar_with_growth
    p hp f e hreturn hinitial
  dsimp only at h ⊢
  obtain ⟨hS, hx, hy, hd, grow, hGrow, hLegal⟩ := h
  exact ⟨hS, hx, hy, hd, grow, hLegal⟩
end P196.OriginalMotifReturnedScalarBoundary

#print axioms P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar_with_growth
#print axioms P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar
