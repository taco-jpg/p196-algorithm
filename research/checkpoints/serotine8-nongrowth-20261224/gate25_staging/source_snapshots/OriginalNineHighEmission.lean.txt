import P196.Direct196Nongrowth.MixedGrammar

/-!
# Exact original-coefficient emissions for a nine-high overflowing source

INACTIVE SOURCE DRAFT: source-reviewed, not compiled or kernel-replayed.

The complete source is the same admissible `q` throughout. The only carry
assumption is its actual terminal carry `carry q L = 1`; the emission
relation itself contains no carries, independently chosen ports, recursive
carry surrogate, successor grammar, or orbit-entry assumption.

The physical positions `0, 1, L-1, L` are handled explicitly. Every remaining
position either touches two nonnine coefficients or lies at a boundary or
inside an actual maximal source nine-run. This includes width three, when
there are no remaining positions and the two source guards coincide.

Deduplication: reset-pair emission, nine-run propagation, flank carries,
integer boundary values, and maximal-run existence are imported unchanged.
`ThirdCoefficient.lean` already has a private `third_prefix_data` first-neighbor
formula under a successor-grammar assumption; the public edge lemma here
requires only the original nine-high prefix and actual overflow.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The four physical edge positions, using the actual original carry.
Width one contradicts overflow; width two contradicts source symmetry. -/
theorem nine_high_overflow_edges (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hhead : q 0 = 9) (hone : 10 ≤ q 1) :
    3 ≤ L ∧ nextColumns q L 0 = 10 ∧ nextColumns q L L = 10 ∧
      nextColumns q L 1 = q 1 - 10 ∧
      nextColumns q L (L - 1) = q 1 - 10 := by
  have hc1 : carry q 1 = 0 := by
    simp [carry, hhead]
  have hpositive := ha.1
  have hnotOne : L ≠ 1 := by
    intro he
    rw [he] at hg
    omega
  have hnotTwo : L ≠ 2 := by
    intro he
    have hs := ha.2.2.2.1 0 ha.1
    rw [show L - 1 - 0 = 1 by omega] at hs
    omega
  have hwide : 3 ≤ L := by omega
  have hbound := ha.2.2.1 1 (by omega)
  have htop := carry_top q L ha
  have htopBit := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  rw [hg, hhead] at htop
  have hcTop : carry q (L - 1) = 1 := by omega
  have hfirst : nextColumns q L 1 = q 1 - 10 := by
    have hemit := next_overflow_pos q L 1 ha hg (by omega) (by omega)
    simp only [Nat.reduceSub] at hemit
    rw [hc1, hcTop, hhead] at hemit
    omega
  have hzero : nextColumns q L 0 = 10 := by
    simpa [hhead] using next_overflow_zero q L ha hg
  have hlast : nextColumns q L L = 10 := by
    simpa [hhead] using next_overflow_top q L ha hg
  have hmirror := columnSum_symmetric (extended q L) (L + 1) 1 (by omega)
  rw [show L + 1 - 1 - 1 = L - 1 by omega] at hmirror
  have hsym : nextColumns q L 1 = nextColumns q L (L - 1) := by
    simpa only [nextColumns, hg, Nat.one_ne_zero, if_false] using hmirror
  exact ⟨hwide, hzero, hlast, hfirst, hsym.symm.trans hfirst⟩

/-- Natural-valued versions of the existing exact run and boundary laws.
The flank classes are computed from the two coefficients of the same `q`.
Singleton runs have an empty interior and retain both boundary equations. -/
theorem nine_run_original_overflow_emission (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 9 a b)
    (hal : 0 < a) (hbr : b < L) (hg : carry q L = 1) :
    (∀ i, a < i → i < b → nextColumns q L i =
      18 - 9 * (kap (q (a - 1)) + kap (q b))) ∧
    nextColumns q L a =
      (9 + kap (q (a - 1))) % 10 + (q (a - 1) + kap (q b)) % 10 ∧
    nextColumns q L b =
      (9 + kap (q b)) % 10 + (q b + kap (q (a - 1))) % 10 := by
  have hab := hr.1
  have hbL := hr.2.1
  have hp : q (a - 1) ≠ 9 := hr.2.2.2.1.resolve_left (by omega)
  have ht : q b ≠ 9 := hr.2.2.2.2.resolve_left (by omega)
  have hkp := kap_bit (q (a - 1))
  have hkt := kap_bit (q b)
  obtain ⟨hleftCarry, hrightCarry⟩ := nine_flank_carries q L a b ha hr hal hbr
  have hband := nine_run_overflow q L a b ha hab hbL hr.2.2.1 hg
  rw [hleftCarry, hrightCarry] at hband
  obtain ⟨hleft, hright⟩ := nine_overflow_boundaries q L a b ha hr hal hbr hg
  have hleftScalar := nine_boundary_scalar (q (a - 1)) (kap (q b))
    (ha.2.2.1 (a - 1) (by omega)) hp hkt
  have hrightScalar := nine_boundary_scalar (q b) (kap (q (a - 1)))
    (ha.2.2.1 b hbr) ht hkp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hj
    have hemit := hband i (by omega) hj
    omega
  · simpa only [Int.ofNat_inj] using hleft.trans hleftScalar.symm
  · simpa only [Int.ofNat_inj] using hright.trans hrightScalar.symm

/-- The high coefficient at position one and its actual mirror keep every
nine-run meeting the inner source strip strictly behind both source guards. -/
private theorem nine_high_run_internal (q : Nat → Nat) (L j a b : Nat)
    (ha : Admissible L q) (hone : 10 ≤ q 1)
    (hr : MaximalRun q L 9 a b)
    (hjlo : 1 ≤ j) (hjhi : j < L - 1) (haj : a ≤ j) (hjb : j < b) :
    1 < a ∧ b < L - 1 := by
  have hs := ha.2.2.2.1 1 (by omega)
  rw [show L - 1 - 1 = L - 2 by omega] at hs
  constructor
  · apply Classical.byContradiction
    intro hn
    have hvalue := hr.2.2.1 1 (by omega) (by omega)
    omega
  · apply Classical.byContradiction
    intro hn
    have hvalue := hr.2.2.1 (L - 2) (by omega) (by omega)
    omega

/-- Every physical position not among the four edge positions is covered
by an existing reset-pair law or an actual maximal source nine-run law. -/
private theorem nine_high_original_position_cover (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hone : 10 ≤ q 1)
    (hi : 1 < i) (hj : i < L - 1) :
    (q (i - 1) ≠ 9 ∧ q i ≠ 9) ∨
      ∃ a b, MaximalRun q L 9 a b ∧ 1 < a ∧ b < L - 1 ∧ a ≤ i ∧ i ≤ b := by
  by_cases hcur : q i = 9
  · obtain ⟨a, b, hr, hai, hib⟩ :=
      maximal_run_exists q L 9 i (by omega) hcur
    obtain ⟨hal, hbr⟩ := nine_high_run_internal q L i a b ha hone hr
      (by omega) hj hai hib
    exact Or.inr ⟨a, b, hr, hal, hbr, hai, by omega⟩
  · by_cases hprev : q (i - 1) = 9
    · obtain ⟨a, b, hr, hai, hib⟩ :=
        maximal_run_exists q L 9 (i - 1) (by omega) hprev
      obtain ⟨hal, hbr⟩ := nine_high_run_internal q L (i - 1) a b ha hone hr
        (by omega) (by omega) hai hib
      exact Or.inr ⟨a, b, hr, hal, hbr, by omega, by omega⟩
    · exact Or.inl ⟨hprev, hcur⟩

/-- Pointwise emission described entirely by original coefficients and
actual maximal original runs. The variable `v` is the emitted coefficient;
no physical entering carry is a free input to this relation. -/
def OriginalNineHighEmission (q : Nat → Nat) (L i v : Nat) : Prop :=
  ((i = 0 ∨ i = L) ∧ v = 10) ∨
  ((i = 1 ∨ i = L - 1) ∧ v = q 1 - 10) ∨
  (1 < i ∧ i < L - 1 ∧
    ((q (i - 1) ≠ 9 ∧ q i ≠ 9 ∧ v = base (q (i - 1)) + base (q i)) ∨
      ∃ a b, MaximalRun q L 9 a b ∧ 1 < a ∧ b < L - 1 ∧
        ((i = a ∧ v =
          (9 + kap (q (a - 1))) % 10 + (q (a - 1) + kap (q b)) % 10) ∨
         (a < i ∧ i < b ∧ v = 18 - 9 * (kap (q (a - 1)) + kap (q b))) ∨
         (i = b ∧ v =
          (9 + kap (q b)) % 10 + (q b + kap (q (a - 1))) % 10))))

/-- Exact emission at every physical output position. The arithmetic and
all source-run witnesses refer to the original complete word `q`. -/
theorem original_nine_high_emission_iff (q : Nat → Nat) (L i v : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hhead : q 0 = 9) (hone : 10 ≤ q 1) (hi : i ≤ L) :
    OriginalNineHighEmission q L i v ↔ nextColumns q L i = v := by
  obtain ⟨hwide, hzero, htop, hfirst, hlast⟩ :=
    nine_high_overflow_edges q L ha hg hhead hone
  unfold OriginalNineHighEmission
  constructor
  · intro h
    rcases h with h | h | h
    · rcases h with ⟨hpos, hv⟩
      rcases hpos with hpos | hpos
      · exact (congrArg (nextColumns q L) hpos).trans (hzero.trans hv.symm)
      · exact (congrArg (nextColumns q L) hpos).trans (htop.trans hv.symm)
    · rcases h with ⟨hpos, hv⟩
      rcases hpos with hpos | hpos
      · exact (congrArg (nextColumns q L) hpos).trans (hfirst.trans hv.symm)
      · exact (congrArg (nextColumns q L) hpos).trans (hlast.trans hv.symm)
    · rcases h with ⟨hlo, hhi, hcase⟩
      rcases hcase with ⟨hprev, hcur, hv⟩ | ⟨a, b, hr, hal, hbr, hcase⟩
      · exact (overflow_reset_pair q L i ha hg (by omega) (by omega) hprev hcur).trans hv.symm
      · have hdata := nine_run_original_overflow_emission q L a b ha hr
          (by omega) (by omega) hg
        rcases hcase with ⟨hia, hv⟩ | ⟨hai, hib, hv⟩ | ⟨hib, hv⟩
        · exact (congrArg (nextColumns q L) hia).trans (hdata.2.1.trans hv.symm)
        · exact (hdata.1 i hai hib).trans hv.symm
        · exact (congrArg (nextColumns q L) hib).trans (hdata.2.2.trans hv.symm)
  · intro heq
    by_cases hzeroPos : i = 0
    · exact Or.inl ⟨Or.inl hzeroPos,
        heq.symm.trans ((congrArg (nextColumns q L) hzeroPos).trans hzero)⟩
    · by_cases htopPos : i = L
      · exact Or.inl ⟨Or.inr htopPos,
          heq.symm.trans ((congrArg (nextColumns q L) htopPos).trans htop)⟩
      · by_cases hfirstPos : i = 1
        · exact Or.inr (Or.inl ⟨Or.inl hfirstPos,
            heq.symm.trans ((congrArg (nextColumns q L) hfirstPos).trans hfirst)⟩)
        · by_cases hlastPos : i = L - 1
          · exact Or.inr (Or.inl ⟨Or.inr hlastPos,
              heq.symm.trans ((congrArg (nextColumns q L) hlastPos).trans hlast)⟩)
          · have hlo : 1 < i := by omega
            have hhi : i < L - 1 := by omega
            refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
            rcases nine_high_original_position_cover q L i ha hone hlo hhi with
              ⟨hprev, hcur⟩ | ⟨a, b, hr, hal, hbr, hai, hib⟩
            · exact Or.inl ⟨hprev, hcur,
                heq.symm.trans (overflow_reset_pair q L i ha hg
                  (by omega) (by omega) hprev hcur)⟩
            · have hdata := nine_run_original_overflow_emission q L a b ha hr
                (by omega) (by omega) hg
              refine Or.inr ⟨a, b, hr, hal, hbr, ?_⟩
              by_cases hleft : i = a
              · exact Or.inl ⟨hleft,
                  heq.symm.trans ((congrArg (nextColumns q L) hleft).trans hdata.2.1)⟩
              · by_cases hright : i = b
                · exact Or.inr (Or.inr ⟨hright,
                    heq.symm.trans ((congrArg (nextColumns q L) hright).trans hdata.2.2)⟩)
                · exact Or.inr (Or.inl ⟨by omega, by omega,
                    heq.symm.trans (hdata.1 i (by omega) (by omega))⟩)

/-- A complete finite output word, specified solely by original source
coefficients. Values outside its physical width `L+1` are not constrained. -/
def OriginalNineHighWord (q r : Nat → Nat) (L : Nat) : Prop :=
  ∀ i, i ≤ L → OriginalNineHighEmission q L i (r i)

/-- The original-coefficient relation determines the entire actual
successor word, including both physical endpoints and width-three overlap. -/
theorem original_nine_high_word_iff (q r : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hhead : q 0 = 9) (hone : 10 ≤ q 1) :
    OriginalNineHighWord q r L ↔
      ∀ i, i ≤ L → r i = nextColumns q L i := by
  unfold OriginalNineHighWord
  constructor
  · intro h i hi
    exact ((original_nine_high_emission_iff q L i (r i) ha hg hhead hone hi).1
      (h i hi)).symm
  · intro h i hi
    exact (original_nine_high_emission_iff q L i (r i) ha hg hhead hone hi).2
      (h i hi).symm

#print axioms nine_high_overflow_edges
#print axioms nine_run_original_overflow_emission
#print axioms original_nine_high_emission_iff
#print axioms original_nine_high_word_iff

end Direct196Nongrowth
