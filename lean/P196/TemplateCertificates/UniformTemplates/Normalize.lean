import P196.TemplateCertificates.UniformTemplates.Segments
import P196.AffineReturnDynamics.ActualWords.Normalization.AffineNormalize
import P196.Foundations.PrefixSemantics

/-! A computed normalization of positive multivariate affine segments.
Every segment keeps its first emitted digit separately from its stabilized
remainder. The output is proved equal to the original decimal scan, including
the original terminal carry; a zero-length remainder is retained literally. -/

namespace PaperUniformTemplates

def Positive {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat) : Prop :=
  ∀ r, r ∈ rs → 0 < r.length.eval x

def SymbolBound {d : Nat} (rs : List (Segment d)) (b : Nat) : Prop :=
  ∀ r, r ∈ rs → r.symbol ≤ b

def fixedSegment {d : Nat} (r : Segment d) (e : Nat) : List (Segment d) :=
  [⟨(r.symbol + e) % 10, Affine.const d 1⟩,
    ⟨(r.symbol + (r.symbol + e) / 10) % 10,
      r.length.sub (Affine.const d 1)⟩]

def scanSegments {d : Nat} : List (Segment d) → Nat → List (Segment d) × Nat
  | [], e => ([], e)
  | r :: rs, e =>
      let tail := scanSegments rs ((r.symbol + e) / 10)
      (fixedSegment r e ++ tail.1, tail.2)

def normalizeSegments {d : Nat} (rs : List (Segment d)) (e : Nat) : List (Segment d) :=
  let out := scanSegments rs e
  out.1 ++ if out.2 = 0 then [] else [⟨out.2, Affine.const d 1⟩]

theorem positive_nonnegative {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (h : Positive rs x) : Nonnegative rs x := by
  intro r hr
  exact Int.le_of_lt (h r hr)

theorem expand_symbolBound {d : Nat} (rs : List (Segment d)) (x : Fin d → Nat)
    (b : Nat) (h : SymbolBound rs b) : Agent8.Bounded (expand rs x) b := by
  induction rs with
  | nil => intro a ha; simp at ha
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun s hs => h s (by simp [hs]))
    intro a ha
    rw [expand_cons] at ha
    rcases List.mem_append.mp ha with ha | ha
    · have he := (List.mem_replicate.mp ha).2
      simpa only [he] using hr
    · exact ht a ha

theorem fixedSegment_bound {d : Nat} (r : Segment d) (e : Nat) :
    SymbolBound (fixedSegment r e) 9 := by
  intro s hs
  simp only [fixedSegment, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> dsimp <;> omega

theorem fixedSegment_nonnegative {d : Nat} (r : Segment d) (e : Nat)
    (x : Fin d → Nat) (hpos : 0 < r.length.eval x) :
    Nonnegative (fixedSegment r e) x := by
  intro s hs
  simp only [fixedSegment, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp only [Affine.eval_const, Affine.eval_sub] <;> omega

/-- The only carry calculation used by the symbolic scan is the proved
positive constant-run calculation for the actual decimal operations. -/
theorem fixedSegment_spec {d : Nat} (r : Segment d) (e : Nat) (x : Fin d → Nat)
    (hr : r.symbol ≤ 18) (he : e ≤ 1) (hpos : 0 < r.length.eval x) :
    Agent8.fixedDigits (List.replicate (r.length.eval x).toNat r.symbol) e =
        expand (fixedSegment r e) x ∧
      Agent8.terminalCarry (List.replicate (r.length.eval x).toNat r.symbol) e =
        (r.symbol + e) / 10 := by
  let n := (r.length.eval x).toNat - 1
  have hn : n + 1 = (r.length.eval x).toNat := by dsimp [n]; omega
  have ht : ((r.length.sub (Affine.const d 1)).eval x).toNat = n := by
    simp only [Affine.eval_sub, Affine.eval_const]
    dsimp [n]
    omega
  have hd := Agent105.AffineNormalize.fixedDigits_replicate_succ r.symbol e n hr he
  have hc := Agent105.AffineNormalize.terminalCarry_replicate_succ r.symbol e n hr he
  rw [hn] at hd hc
  refine ⟨?_, hc⟩
  rw [hd]
  simp only [fixedSegment, expand_cons, expand_nil, ht, Affine.eval_const]
  simp

theorem scanSegments_bound {d : Nat} (rs : List (Segment d)) (e : Nat) :
    SymbolBound (scanSegments rs e).1 9 := by
  induction rs generalizing e with
  | nil => intro r hr; simp [scanSegments] at hr
  | cons r rs ih =>
    intro s hs
    change s ∈ fixedSegment r e ++ (scanSegments rs ((r.symbol + e) / 10)).1 at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact fixedSegment_bound r e s hs
    · exact ih _ s hs

theorem scanSegments_carry_bound {d : Nat} (rs : List (Segment d)) (e : Nat)
    (hrs : SymbolBound rs 18) (he : e ≤ 1) : (scanSegments rs e).2 ≤ 1 := by
  induction rs generalizing e with
  | nil => exact he
  | cons r rs ih =>
    have hr := hrs r (by simp)
    exact ih ((r.symbol + e) / 10) (fun s hs => hrs s (by simp [hs])) (by omega)

theorem scanSegments_nonnegative {d : Nat} (rs : List (Segment d)) (e : Nat)
    (x : Fin d → Nat) (hpos : Positive rs x) : Nonnegative (scanSegments rs e).1 x := by
  induction rs generalizing e with
  | nil => intro r hr; simp [scanSegments] at hr
  | cons r rs ih =>
    intro s hs
    change s ∈ fixedSegment r e ++ (scanSegments rs ((r.symbol + e) / 10)).1 at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact fixedSegment_nonnegative r e x (hpos r (by simp)) s hs
    · exact ih _ (fun t ht => hpos t (by simp [ht])) s hs

theorem scanSegments_length {d : Nat} (rs : List (Segment d)) (e : Nat) :
    (scanSegments rs e).1.length = 2 * rs.length := by
  induction rs generalizing e with
  | nil => rfl
  | cons r rs ih =>
    change (fixedSegment r e ++ (scanSegments rs ((r.symbol + e) / 10)).1).length = _
    rw [List.length_append, ih]
    simp only [fixedSegment, List.length_cons, List.length_nil]
    omega

/-- Exact fixed digits and terminal carry, for every positive parameter
assignment, with no assumed normalization or carry recurrence. -/
theorem scanSegments_spec {d : Nat} (rs : List (Segment d)) (e : Nat)
    (x : Fin d → Nat) (hrs : SymbolBound rs 18) (he : e ≤ 1) (hpos : Positive rs x) :
    Agent8.fixedDigits (expand rs x) e = expand (scanSegments rs e).1 x ∧
      Agent8.terminalCarry (expand rs x) e = (scanSegments rs e).2 := by
  induction rs generalizing e with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have hc : (r.symbol + e) / 10 ≤ 1 := by omega
    have hp := fixedSegment_spec r e x hr he (hpos r (by simp))
    have ht := ih ((r.symbol + e) / 10)
      (fun s hs => hrs s (by simp [hs])) hc (fun s hs => hpos s (by simp [hs]))
    change Agent8.fixedDigits (expand (r :: rs) x) e =
        expand (fixedSegment r e ++ (scanSegments rs ((r.symbol + e) / 10)).1) x ∧
      Agent8.terminalCarry (expand (r :: rs) x) e =
        (scanSegments rs ((r.symbol + e) / 10)).2
    rw [expand_cons, Agent8.fixedDigits_append, Agent8.terminalCarry_append,
      hp.1, hp.2, ht.1, ht.2, expand_append]
    exact ⟨rfl, rfl⟩

theorem normalizeSegments_bound {d : Nat} (rs : List (Segment d)) (e : Nat)
    (hrs : SymbolBound rs 18) (he : e ≤ 1) : SymbolBound (normalizeSegments rs e) 9 := by
  have hc := scanSegments_carry_bound rs e hrs he
  intro r hr
  simp only [normalizeSegments] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact scanSegments_bound rs e r hr
  · split at hr
    · simp at hr
    · simp only [List.mem_singleton] at hr
      subst r
      dsimp
      omega

theorem normalizeSegments_nonnegative {d : Nat} (rs : List (Segment d)) (e : Nat)
    (x : Fin d → Nat) (hpos : Positive rs x) : Nonnegative (normalizeSegments rs e) x := by
  intro r hr
  simp only [normalizeSegments] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact scanSegments_nonnegative rs e x hpos r hr
  · split at hr
    · simp at hr
    · simp only [List.mem_singleton] at hr
      subst r
      simp only [Affine.eval_const]
      omega

theorem normalizeSegments_length {d : Nat} (rs : List (Segment d)) (e : Nat) :
    (normalizeSegments rs e).length ≤ 2 * rs.length + 1 := by
  simp only [normalizeSegments, List.length_append, scanSegments_length]
  split <;> simp <;> omega

/-- The appended segment is exactly the terminal carry of the original
normalizer, so the statement includes overflow and the empty input list. -/
theorem normalizeSegments_spec {d : Nat} (rs : List (Segment d)) (e : Nat)
    (x : Fin d → Nat) (hrs : SymbolBound rs 18) (he : e ≤ 1) (hpos : Positive rs x) :
    Agent8.normalize (expand rs x) e = expand (normalizeSegments rs e) x := by
  obtain ⟨hd, hc⟩ := scanSegments_spec rs e x hrs he hpos
  rw [Agent8.normalize_decompose, hd, hc]
  simp only [normalizeSegments, expand_append]
  split <;> simp

/-- The decimal width grows by precisely the computed overflow bit. -/
theorem normalizeSegments_expand_length {d : Nat} (rs : List (Segment d)) (e : Nat)
    (x : Fin d → Nat) (hrs : SymbolBound rs 18) (he : e ≤ 1) (hpos : Positive rs x) :
    (expand (normalizeSegments rs e) x).length =
      (expand rs x).length + (scanSegments rs e).2 := by
  rw [←normalizeSegments_spec rs e x hrs he hpos]
  rw [Agent8.normalize_length _ _ (expand_symbolBound rs x 18 hrs) he,
    (scanSegments_spec rs e x hrs he hpos).2]

theorem normalizeSegments_width {d : Nat} (rs : List (Segment d)) (e : Nat)
    (x : Fin d → Nat) (hrs : SymbolBound rs 18) (he : e ≤ 1) (hpos : Positive rs x) :
    (width (normalizeSegments rs e)).eval x =
      (width rs).eval x + ((scanSegments rs e).2 : Int) := by
  rw [width_eval _ _ (normalizeSegments_nonnegative rs e x hpos),
    width_eval _ _ (positive_nonnegative rs x hpos),
    normalizeSegments_expand_length rs e x hrs he hpos, Int.natCast_add]

/-- One computed list and one computed carry work uniformly on every
parameter assignment. No parameter-dependent digit or carry is selected. -/
theorem uniform_normalization {d : Nat} (rs : List (Segment d)) (e : Nat)
    (hrs : SymbolBound rs 18) (he : e ≤ 1) (hpos : ∀ x, Positive rs x) :
    SymbolBound (normalizeSegments rs e) 9 ∧
      (normalizeSegments rs e).length ≤ 2 * rs.length + 1 ∧
      (scanSegments rs e).2 ≤ 1 ∧
      ∀ x, Nonnegative (normalizeSegments rs e) x ∧
        Agent8.normalize (expand rs x) e = expand (normalizeSegments rs e) x ∧
        Agent8.terminalCarry (expand rs x) e = (scanSegments rs e).2 := by
  refine ⟨normalizeSegments_bound rs e hrs he, normalizeSegments_length rs e,
    scanSegments_carry_bound rs e hrs he, ?_⟩
  intro x
  exact ⟨normalizeSegments_nonnegative rs e x (hpos x),
    normalizeSegments_spec rs e x hrs he (hpos x),
    (scanSegments_spec rs e x hrs he (hpos x)).2⟩

#print axioms PaperUniformTemplates.fixedSegment_spec
#print axioms PaperUniformTemplates.scanSegments_spec
#print axioms PaperUniformTemplates.normalizeSegments_spec
#print axioms PaperUniformTemplates.normalizeSegments_width
#print axioms PaperUniformTemplates.uniform_normalization

end PaperUniformTemplates
