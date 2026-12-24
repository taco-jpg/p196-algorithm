import P196.Actual196NongrowthAdjacency.Profiles

/-!
Exact full-width two-layer paths. Both physical exterior states are zero;
every original column, including an odd midpoint, belongs to the same path.
The old forward/backward carry uniqueness theorems supply the converse.
-/
namespace P196.Actual196NongrowthAdjacency.FullWordPath
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- One entire physical word, with one shared product state at every cut. -/
def IsClosedPath (q : Nat → Nat) (L : Nat) (v : Nat → ProductState) : Prop :=
  v 0 = 0 ∧ v L = 0 ∧
    ∀ i, i < L → ∃ x : Symbol,
      x.val = q i ∧ edgeB x (v i) (v (i+1)) = true

def ClosedPath (q : Nat → Nat) (L : Nat) : Prop :=
  ∃ v : Nat → ProductState, IsClosedPath q L v

/-- The existing carry uniqueness lemmas force both sides of a full scan.
No even-width assumption or independently selected midpoint is used. -/
theorem closed_carry_trace (q : Nat → Nat) (L : Nat) (v : Nat → State)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hzero : v 0 = 0) (hlast : v L = 0)
    (hlow : ∀ i, i < L → (q i + low (v i))/10 = low (v (i+1)))
    (hhigh : ∀ i, i < L → (q i + high (v (i+1)))/10 = high (v i)) :
    carry q L = 0 ∧
      (∀ i, i ≤ L → low (v i) = carry q i) ∧
      (∀ i, i ≤ L → high (v i) = carry q (L-i)) := by
  have ha := forward_trace_unique q (fun i => low (v i)) L
    (by change low (v 0) = 0; rw [hzero]; rfl) (fun i hi => (hlow i hi).symm)
  have hb := backward_trace_unique q (fun i => high (v i)) L L
    (Nat.le_refl L) hs (fun i hi => (hhigh i hi).symm)
    (by change high (v L) = carry q (L-L); rw [hlast]; simp [high, carry])
  have hcarry : carry q L = 0 := by
    rw [← ha L (Nat.le_refl L)]
    change low (v L) = 0
    rw [hlast]
    rfl
  exact ⟨hcarry, ha, hb⟩

/-- With the forced actual carries, the local output is the literal next row. -/
theorem trace_output_eq_next (q : Nat → Nat) (L : Nat) (v : Nat → State)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hc : carry q L = 0)
    (ha : ∀ i, i ≤ L → low (v i) = carry q i)
    (hb : ∀ i, i ≤ L → high (v i) = carry q (L-i))
    (i : Nat) (hi : i < L) :
    P196.Actual196NongrowthAdjacency.output (q i) (v i) (v (i+1)) =
      nextColumns q L i := by
  unfold P196.Actual196NongrowthAdjacency.output
  rw [ha i (by omega), hb (i+1) (by omega)]
  have hm : L-(i+1) = L-1-i := by omega
  rw [hm]
  simp only [nextColumns, hc, if_true, columnSum, reflected, DecimalDigits.output]
  rw [← hs i hi]

/-- Full-word sufficiency, keeping the same intermediate row at every cut. -/
theorem closed_path_sound (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hpath : ClosedPath q L) :
    carry q L = 0 ∧ carry (nextColumns q L) L = 0 ∧
      ∀ i, i < L → nextColumns (nextColumns q L) L i ≤ 9 := by
  obtain ⟨v, hv0, hvL, he⟩ := hpath
  have hg (i : Nat) (hi : i < L) :
      (q i + low (first (v i)))/10 = low (first (v (i+1))) ∧
      (q i + high (first (v (i+1))))/10 = high (first (v i)) ∧
      (P196.Actual196NongrowthAdjacency.output (q i)
        (first (v i)) (first (v (i+1))) + low (second (v i)))/10 =
          low (second (v (i+1))) ∧
      (P196.Actual196NongrowthAdjacency.output (q i)
        (first (v i)) (first (v (i+1))) + high (second (v (i+1))))/10 =
          high (second (v i)) ∧
      P196.Actual196NongrowthAdjacency.output
        (P196.Actual196NongrowthAdjacency.output (q i)
          (first (v i)) (first (v (i+1))))
        (second (v i)) (second (v (i+1))) ≤ 9 := by
    obtain ⟨x, hx, hedge⟩ := he i hi
    simpa only [edgeB, decide_eq_true_eq, hx] using hedge
  obtain ⟨hc0, ha0, hb0⟩ := closed_carry_trace q L (fun i => first (v i))
    hs (by change first (v 0) = 0; rw [hv0]; rfl)
    (by change first (v L) = 0; rw [hvL]; rfl)
    (fun i hi => (hg i hi).1) (fun i hi => (hg i hi).2.1)
  have hout (i : Nat) (hi : i < L) :
      P196.Actual196NongrowthAdjacency.output (q i)
        (first (v i)) (first (v (i+1))) = nextColumns q L i :=
    trace_output_eq_next q L (fun i => first (v i)) hs hc0 ha0 hb0 i hi
  have hs1 : ∀ i, i < L →
      nextColumns q L i = nextColumns q L (L-1-i) := by
    intro i hi
    simp only [nextColumns, hc0, if_true]
    exact columnSum_symmetric (DecimalDigits.output q) L i hi
  have hl1 (i : Nat) (hi : i < L) :
      (nextColumns q L i + low (second (v i)))/10 =
        low (second (v (i+1))) := by
    rw [← hout i hi]
    exact (hg i hi).2.2.1
  have hh1 (i : Nat) (hi : i < L) :
      (nextColumns q L i + high (second (v (i+1))))/10 =
        high (second (v i)) := by
    rw [← hout i hi]
    exact (hg i hi).2.2.2.1
  obtain ⟨hc1, ha1, hb1⟩ := closed_carry_trace (nextColumns q L) L
    (fun i => second (v i)) hs1
    (by change second (v 0) = 0; rw [hv0]; rfl)
    (by change second (v L) = 0; rw [hvL]; rfl) hl1 hh1
  refine ⟨hc0, hc1, ?_⟩
  intro i hi
  have hz := (hg i hi).2.2.2.2
  rw [hout i hi, trace_output_eq_next (nextColumns q L) L
    (fun j => second (v j)) hs1 hc1 ha1 hb1 i hi] at hz
  exact hz

/-- The actual pair of scans supplies the complete closed path. -/
theorem closed_path_complete (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ i, i < L → nextColumns (nextColumns q L) L i ≤ 9) :
    ClosedPath q L := by
  let v (i : Nat) : ProductState :=
    if h : i ≤ L then profileState q L hq hc0 i h else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · simp [v, profileState, carryState, pack, mkState, hc0, hc1, carry]
  · simp [v, profileState, carryState, pack, mkState, hc0, hc1, carry]
  · intro i hi
    refine ⟨⟨q i, by have := hq i hi; omega⟩, rfl, ?_⟩
    have hedge := profile_edgeB q L hq hs hc0 hc1 i hi (hsmall i hi)
    simpa only [v, dif_pos (show i ≤ L by omega),
      dif_pos (show i+1 ≤ L by omega)] using hedge

theorem closed_path_iff (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18)
    (hs : ∀ i, i < L → q i = q (L-1-i)) :
    ClosedPath q L ↔
      carry q L = 0 ∧ carry (nextColumns q L) L = 0 ∧
        ∀ i, i < L → nextColumns (nextColumns q L) L i ≤ 9 :=
  ⟨closed_path_sound q L hs,
    fun h => closed_path_complete q L hq hs h.1 h.2.1 h.2.2⟩

/-- Exact ordinary criterion for three zero-carry steps ending at a palindrome.
Earlier palindromes are allowed; first-hit minimality is not invented. -/
theorem canonical_three_zero_iff (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) :
    ClosedPath (columnSum d L) L ↔
      carry (columnSum d L) L = 0 ∧
      carry (nextColumns (columnSum d L) L) L = 0 ∧
      carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
      Palindrome (step (step (step n))) := by
  constructor
  · intro hp
    obtain ⟨hc0, hc1, hsmall⟩ :=
      closed_path_sound (columnSum d L) L (columnSum_symmetric d L) hp
    let d1 := DecimalDigits.output (columnSum d L)
    have hcan1 : Canonical (step n) d1 L :=
      canonical_next_no_overflow n d L hcan hc0
    have hq1 : nextColumns (columnSum d L) L = columnSum d1 L := by
      funext i
      simp only [nextColumns, hc0, if_true, d1]
    have hz1 : carry (columnSum d1 L) L = 0 := by
      rw [← hq1]
      exact hc1
    let d2 := DecimalDigits.output (columnSum d1 L)
    have hcan2 : Canonical (step (step n)) d2 L :=
      canonical_next_no_overflow (step n) d1 L hcan1 hz1
    have hq2 : nextColumns (nextColumns (columnSum d L) L) L =
        columnSum d2 L := by
      rw [hq1]
      funext i
      simp only [nextColumns, hz1, if_true, d2]
    have hs2 : ∀ i, i < L → columnSum d2 L i ≤ 9 := by
      rw [← hq2]
      exact hsmall
    have hz2 : carry (columnSum d2 L) L = 0 :=
      ((no_overflow_palindrome_iff d2 L hcan2.1 hcan2.2.1).mpr hs2).1
    have hpal : Palindrome (step (step (step n))) := by
      have h := (step_palindrome_iff_no_overflow d2 L hcan2.1
        hcan2.2.1 hcan2.2.2.1 hz2).mpr hs2
      rw [hcan2.2.2.2] at h
      exact h
    refine ⟨hc0, hc1, ?_, hpal⟩
    rw [hq2]
    exact hz2
  · rintro ⟨hc0, hc1, hc2, hpal⟩
    exact closed_path_complete (columnSum d L) L
      (columnSum_bounded d L hcan.2.1) (columnSum_symmetric d L) hc0 hc1
      (canonical_three_nongrowth_small n d L hcan hc0 hc1 hc2 hpal)

/-- Pullback through the same actual overflowing predecessor. -/
theorem canonical_incoming1000_iff (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hg : carry (columnSum d L) L = 1) :
    ClosedPath (nextColumns (columnSum d L) L) (L+1) ↔
      carry (nextColumns (columnSum d L) L) (L+1) = 0 ∧
      carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0 ∧
      carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
        (L+1)) (L+1)) (L+1) = 0 ∧
      Palindrome (step (step (step (step n)))) := by
  have hc := canonical_next_overflow n d L hcan hg
  have hq : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have h := canonical_three_zero_iff (step n)
    (extended (columnSum d L) L) (L+1) hc
  rw [← hq] at h
  exact h

/-- Exact all-width actual196 criterion, retaining every literal carry. -/
theorem actual196_incoming1000_iff (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hg : carry (columnSum d L) L = 1) :
    ClosedPath (nextColumns (columnSum d L) L) (L+1) ↔
      carry (nextColumns (columnSum d L) L) (L+1) = 0 ∧
      carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0 ∧
      carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
        (L+1)) (L+1)) (L+1) = 0 ∧
      Palindrome (orbit 196 (t+4)) := by
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using
    canonical_incoming1000_iff (orbit 196 t) d L hcan hg

#print axioms closed_carry_trace
#print axioms trace_output_eq_next
#print axioms closed_path_sound
#print axioms closed_path_complete
#print axioms closed_path_iff
#print axioms canonical_three_zero_iff
#print axioms canonical_incoming1000_iff
#print axioms actual196_incoming1000_iff

end P196.Actual196NongrowthAdjacency.FullWordPath

