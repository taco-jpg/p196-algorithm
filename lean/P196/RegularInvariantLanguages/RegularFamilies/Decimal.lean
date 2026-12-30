import P196.RegularInvariantLanguages.RegularFamilies.Overshoot

/-! The all-width fifth decimal step and the source's explicit
terminating counterexample to the naive decimal transplant. -/

namespace PaperRegularFamily

open Agent120.Neutral

theorem decimal_not_power_two : ¬ ∃ ell,1≤ell ∧ 10=2^ell := by
  rintro ⟨ell,_,he⟩
  by_cases hl : ell≤3
  · have hp := Nat.pow_le_pow_right (by decide : 0<2) hl
    rw [← he] at hp
    change 10≤8 at hp
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤ell by omega)
    rw [← he] at hp
    change 16≤10 at hp
    omega

theorem decimal_threshold : threshold 10=4 := by
  have hs := PaperPureProfiles.ceilingLog2_spec 10 (by decide)
  have hle : threshold 10≤4 := by
    by_cases ht : threshold 10≤4
    · exact ht
    · have hh := hs.2 4 (by change 4<threshold 10; omega)
      change 16<10 at hh
      omega
  have hge : 4≤threshold 10 := by
    by_cases ht : 4≤threshold 10
    · exact ht
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show threshold 10≤3 by omega)
      change 2^threshold 10≤8 at hp
      have hlo : 10≤2^threshold 10 := hs.1
      omega
  omega

theorem decimal_fifth_iterate (r : Nat) :
    orbit 10 (val 10 (W 10 (r+2))) 5=val 10 (pOvershoot 10 8 r) := by
  have hh := (nonpower_first_overshoot 10 r (by decide) decimal_not_power_two).1
  simpa only [decimal_threshold] using hh

theorem decimal_fifth_digits (r : Nat) :
    digits 10 (orbit 10 (val 10 (W 10 (r+2))) 5)=
      [6,6] ++ (List.replicate r 0 ++ ([4,2,2,3] ++
        (List.replicate r 9 ++ [5,7,1]))) := by
  rw [decimal_fifth_iterate,digits_val 10 (by decide) _
    (pOvershoot_canonical 10 8 r (by decide) (by decide) (by decide))]
  rfl

theorem decimal_fifth_nonregular (r : Nat) :
    ¬ RegularInteger 10 (orbit 10 (val 10 (W 10 (r+2))) 5) := by
  have hh := (nonpower_first_overshoot 10 r (by decide) decimal_not_power_two).2
  simpa only [decimal_threshold] using hh

theorem decimal_k8_fifth :
    orbit 10 (val 10 (W 10 8)) 5=175999999322400000066 := by
  rw [show 8=6+2 by rfl,decimal_fifth_iterate]
  decide +kernel

theorem decimal_regular_counterexample :
    val 10 (W 10 2)=10998900 ∧
    (List.range 11).map (orbit 10 10998900)=
      [10998900,11988801,22877712,44655534,88211178,175322466,
        839546037,1570191975,7362102726,13634115363,49985258994] ∧
    (∀ t : Fin 10,¬ IsPal 10 (orbit 10 10998900 t.val)) ∧
    IsPal 10 (orbit 10 10998900 10) := by decide +kernel

theorem W_positive (b k : Nat) (hb : 2≤b) : 0<val b (W b k) := by
  have hne : W b k≠[] := by
    intro he
    have hl := W_last b k
    rw [he] at hl
    contradiction
  exact val_pos_of_canonical b hb _ hne (W_canonical b k hb)

theorem exists_lychrel_power_two (ell : Nat) (hell : 1≤ell) :
    ∃ n,0<n ∧ Lychrel (2^ell) n :=
  ⟨val (2^ell) (W (2^ell) 2),W_positive _ _ (power_two_base ell hell),
    power_two_lychrel ell 2 hell (by decide)⟩

end PaperRegularFamily

#print axioms PaperRegularFamily.W_canonical
#print axioms PaperRegularFamily.Wt_canonical
#print axioms PaperRegularFamily.P_canonical
#print axioms PaperRegularFamily.Q_canonical
#print axioms PaperRegularFamily.pairs_W
#print axioms PaperRegularFamily.pairs_Wt
#print axioms PaperRegularFamily.pairs_P
#print axioms PaperRegularFamily.pairs_Q_low
#print axioms PaperRegularFamily.pairs_Q_high
#print axioms PaperRegularFamily.ordinary_step
#print axioms PaperRegularFamily.norm_W
#print axioms PaperRegularFamily.norm_Wt
#print axioms PaperRegularFamily.norm_P_low
#print axioms PaperRegularFamily.norm_P_reset
#print axioms PaperRegularFamily.norm_P_overshoot
#print axioms PaperRegularFamily.norm_Q_low
#print axioms PaperRegularFamily.norm_Q_reset
#print axioms PaperRegularFamily.norm_Q_overshoot
#print axioms PaperRegularFamily.ordinary_W
#print axioms PaperRegularFamily.ordinary_Wt
#print axioms PaperRegularFamily.ordinary_P_low
#print axioms PaperRegularFamily.ordinary_P_reset
#print axioms PaperRegularFamily.ordinary_P_overshoot
#print axioms PaperRegularFamily.ordinary_Q_low
#print axioms PaperRegularFamily.ordinary_Q_reset
#print axioms PaperRegularFamily.ordinary_Q_overshoot
#print axioms PaperRegularFamily.W_nonpal
#print axioms PaperRegularFamily.Wt_nonpal
#print axioms PaperRegularFamily.P_nonpal
#print axioms PaperRegularFamily.Q_nonpal
#print axioms PaperRegularFamily.first_phase
#print axioms PaperRegularFamily.second_phase
#print axioms PaperRegularFamily.cycle_return
#print axioms PaperRegularFamily.cycle_prefix_nonpal
#print axioms PaperRegularFamily.cycle_rounds
#print axioms PaperRegularFamily.power_two_return
#print axioms PaperRegularFamily.power_two_lychrel
#print axioms PaperRegularFamily.exists_lychrel_power_two
#print axioms PaperRegularFamily.ordinary_P_reset_iff
#print axioms PaperRegularFamily.ordinary_Q_reset_iff
#print axioms PaperRegularFamily.ordinary_P_overshoot_nonregular
#print axioms PaperRegularFamily.ordinary_Q_overshoot_nonregular
#print axioms PaperRegularFamily.clean_reset_iff_power_two
#print axioms PaperRegularFamily.threshold_data
#print axioms PaperRegularFamily.nonpower_first_overshoot
#print axioms PaperRegularFamily.regular_prefix_before_threshold
#print axioms PaperRegularFamily.decimal_fifth_iterate
#print axioms PaperRegularFamily.decimal_fifth_digits
#print axioms PaperRegularFamily.decimal_fifth_nonregular
#print axioms PaperRegularFamily.decimal_k8_fifth
#print axioms PaperRegularFamily.decimal_regular_counterexample
