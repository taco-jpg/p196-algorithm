import P196.AdjacentDigitStatistics.ModularCounts.Labels

/-! Complete actual-return form of REPORT_205 Theorem A. The original
literal path derives all residues, gains, clocks and ordinary budgets. -/

namespace PaperAdjacentModuli

open Agent109 PaperMultiBand PaperSuffixBudgets OverflowCarryNormalization

theorem first_label_mem (S : Config) : (S.first.symbol:Int)∈S.labels := by
  simp [Config.labels,PaperMultiBand.labels]

theorem path_six_period {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : Six ((S 0).first.symbol:Int)) : m%6=0 := by
  by_cases hz : m=0
  · simp [hz]
  have hu : Nat.gcd (S 0).first.symbol 9=1 := by simpa using six_unit _ hs
  have hv:=(valid_tail (S 0).first (S 0).rest (h.valid 0 (by omega)).1).1
  obtain ⟨hi,hthree⟩:=unit_label_interior _ hv.2.1 hu
  have hp:=h.outer_bulk_return gs hr
  have hper : PaperBulkArithmetic.Periodic 10 (S 0).first.symbol:=⟨m,by omega,hp⟩
  have hd:=(PaperBulkArithmetic.decimal_all_returns _ m hi hper).1.mp hp
  rw [if_neg hthree] at hd
  exact Nat.mod_eq_zero_of_dvd hd

theorem path_sum_nine {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : Six ((S 0).first.symbol:Int)) : gs.sum%9=0 := by
  have hc:=h.suffix_residues (path_six_period h gs hr hs) gs hr
  have hh : (((S 0).first.symbol:Int)*gs.sum)%9=0 := by
    cases gs with
    | nil => simp
    | cons g gs => exact hc.1
  exact cancel_coprime_mod9 _ _ (six_unit _ hs) hh

theorem path_return_arithmetic {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : Six ((S 0).first.symbol:Int)) :
    m%6=0 ∧ 18∣clockSum S m ∧ (clockSum S m:Int)=2*gs.sum ∧
      GainDivisibility (gainModuli (S 0).labels) gs := by
  have hm:=path_six_period h gs hr hs
  have hsum:=path_sum_nine h gs hr hs
  have hg:=h.overflow_gain gs hr
  refine ⟨hm,Nat.dvd_of_mod_eq_zero (by omega),hg,?_⟩
  exact residues_gain_divisibility _ _ (h.suffix_residues hm gs hr)

theorem path_overflow_budget {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n=(S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) : 2*clockSum S m≤m := by
  have hf:=h.folded m (Nat.le_refl m)
  have ho : (iterPairs (column (S 0).word) (S 0).word.length m).2 0=
      column (S 0).word 0 :=
    (hf.2 0 (Config.word_positive (S m))).trans (closed_outer _ _ gs hr)
  have hb:=actual_closed_outer_width_budget _ _ _ (h.initial_admissible n hn) ho
  rw [hf.1] at hb
  have hw:=h.width m (Nat.le_refl m)
  omega

theorem path_growth_clock {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : Six ((S 0).first.symbol:Int)) (hp : ∀ g∈gs,0<g) :
    18*ceilingNinth (gainModuli (S 0).labels).sum≤clockSum S m := by
  have hh:=path_return_arithmetic h gs hr hs
  have hd:=divisible_positive_sum _ _ hh.2.2.2 hp
  have hb:=rounded_sum_bound _ gs.sum (path_sum_nine h gs hr hs) hd
  have hg:=hh.2.2.1
  omega

theorem path_growth_period {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n=(S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : Six ((S 0).first.symbol:Int)) (hp : ∀ g∈gs,0<g) :
    36*ceilingNinth (gainModuli (S 0).labels).sum≤m := by
  have hg:=path_growth_clock h gs hr hs hp
  have hb:=path_overflow_budget h n hn gs hr
  omega

theorem source_theorem {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : ∀ a∈(S 0).labels,Six a) (hne : DistinctNeighbors (S 0).labels) :
    m%6=0 ∧ 18∣clockSum S m ∧ (clockSum S m:Int)=2*gs.sum ∧
      GainDivisibility (gainModuli (S 0).labels) gs ∧
      (∀ d∈gainModuli (S 0).labels,ThreeOrNine d) := by
  have hh:=path_return_arithmetic h gs hr (hs _ (first_label_mem _))
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,gain_moduli_classes _ hs hne⟩

theorem source_each_gain_three {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : ∀ a∈(S 0).labels,Six a) (hne : DistinctNeighbors (S 0).labels) :
    ∀ g∈gs,(3:Int)∣g := by
  have hh:=source_theorem h gs hr hs hne
  apply gain_common_divisor _ _ hh.2.2.2.1 3
  intro d hd
  rcases hh.2.2.2.2 d hd with rfl|rfl <;> decide

theorem source_weak_period {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n=(S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : ∀ a∈(S 0).labels,Six a) (hne : DistinctNeighbors (S 0).labels)
    (hp : ∀ g∈gs,0<g) : 36*(((S 0).labels.length+2)/3)≤m := by
  have hg:=path_growth_period h n hn gs hr (hs _ (first_label_mem _)) hp
  have hd:=classes_sum_lower _ (gain_moduli_classes _ hs hne)
  rw [gainModuli_length] at hd
  unfold ceilingNinth at hg
  omega

theorem source_alternating_growth {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n=(S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hs : ∀ a∈(S 0).labels,Six a) (ha : AlternatingResidues (S 0).labels)
    (hp : ∀ g∈gs,0<g) :
    gainModuli (S 0).labels=List.replicate (S 0).labels.length 9 ∧
      (∀ g∈gs,(9:Int)∣g ∧ 9≤g) ∧
      18*(S 0).labels.length≤clockSum S m ∧ 36*(S 0).labels.length≤m := by
  have hu:=alternating_unit_charges _ hs ha
  refine ⟨alternating_gain_moduli _ hs ha,?_,h.unit_overflow_bound gs hr hu hp,
    h.unit_period_bound n hn gs hr hu hp⟩
  intro g hg
  have hh:=h.unit_growth gs hr hu hp g hg
  exact ⟨Int.dvd_iff_emod_eq_zero.mpr hh.1,hh.2⟩

theorem complementary_labels (a : Int) (ha : Six a) :
    (∀ x∈[a,18-a],Six x) ∧ AlternatingResidues [a,18-a] := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Six,AlternatingResidues]

theorem source_complementary_two {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n=(S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (a : Int) (ha : Six a) (hl : (S 0).labels=[a,18-a]) (hp : ∀ g∈gs,0<g) : 72≤m := by
  have hc:=complementary_labels a ha
  have hh:=source_alternating_growth h n hn gs hr (by rw [hl]; exact hc.1) (by rw [hl]; exact hc.2) hp
  have hb:=hh.2.2.2
  simpa only [hl,List.length_cons,List.length_nil] using hb

end PaperAdjacentModuli

#print axioms PaperAdjacentModuli.path_six_period
#print axioms PaperAdjacentModuli.path_return_arithmetic
#print axioms PaperAdjacentModuli.path_overflow_budget
#print axioms PaperAdjacentModuli.path_growth_clock
#print axioms PaperAdjacentModuli.path_growth_period
#print axioms PaperAdjacentModuli.source_theorem
#print axioms PaperAdjacentModuli.source_each_gain_three
#print axioms PaperAdjacentModuli.source_weak_period
#print axioms PaperAdjacentModuli.source_alternating_growth
#print axioms PaperAdjacentModuli.source_complementary_two
