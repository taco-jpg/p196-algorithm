import P196.Periodic.Centres.CentreEndpointDensity.Phases

/-! Equality in the ordinary lower-width potential forces the exact 0001
clock, including arbitrary temporal repetitions and every cyclic rotation. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization

def lowerRank (q : Nat) : Nat :=
  if q = 11 ∨ q = 3 then 0 else
  if q = 4 then 2 else
  if q = 8 ∨ q = 9 then 3 else
  if q = 16 ∨ q = 17 ∨ q = 18 then 4 else
  if q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 then 2 else 1

def outerPhase (q : Nat) : Nat :=
  if q = 1 then 0 else if q = 2 then 1 else if q = 5 then 2 else 3

def rootNext (q c : Nat) : Nat :=
  q % 10 + if (q+c)/10 = 0 then (q+c)%10 else 1

private theorem finite_lower_clock :
    ∀ q ∈ List.range 19, ∀ c ∈ List.range 2, 0 < q →
      let y := rootNext q c
      let g := (q+c)/10
      lowerPotential y + 1 ≤ lowerPotential q + 4*g ∧
      (lowerPotential y + 1 = lowerPotential q + 4*g →
        lowerRank q ≤ lowerRank y ∧
        (lowerRank q = lowerRank y →
          (q=1 ∨ q=2 ∨ q=5 ∨ q=10) ∧
          outerPhase y = (outerPhase q + 1)%4 ∧
          g = if outerPhase q = 3 then 1 else 0)) := by decide

private theorem cyclic_down (p : Nat) (f : Nat → Int)
    (hs : ∀ t, t < p → f (t+1) ≤ f t) (hc : f p = f 0)
    (t : Nat) (ht : t < p) : f (t+1) = f t := by
  have hm (a b : Nat) (hab : a ≤ b) (hb : b ≤ p) : f b ≤ f a := by
    induction b generalizing a with
    | zero =>
      have : a = 0 := by omega
      subst a
      exact Int.le_refl _
    | succ b ih =>
      by_cases hh : a ≤ b
      · exact Int.le_trans (hs b (by omega)) (ih a hh (by omega))
      · have : a = b+1 := by omega
        subst a
        exact Int.le_refl _
  have h0 := hm 0 t (by omega) (by omega)
  have hp := hm (t+1) p (by omega) (Nat.le_refl _)
  have hstep := hs t ht
  omega

private theorem outerPhase_bound (q : Nat) : outerPhase q ≤ 3 := by
  unfold outerPhase
  split <;> (try split) <;> (try split) <;> omega

/-- The equality clock follows from exact outer-column arithmetic. -/
theorem quarter_clock_of_outer (p : Nat) (q c g G : Nat → Nat)
    (hp : 0 < p) (hqb : ∀ t, 0 < q t ∧ q t ≤ 18)
    (hcb : ∀ t, c t ≤ 1)
    (hg : ∀ t, g t = (q t+c t)/10)
    (hn : ∀ t, q (t+1) = rootNext (q t) (c t))
    (hqmod : ∀ t, q t = q (t%p)) (hgmod : ∀ t, g t = g (t%p))
    (hG0 : G 0 = 0) (hG : ∀ t, G (t+1) = G t + g t)
    (hsat : p = 4*G p) :
    p%4=0 ∧ ∃ k, k≤3 ∧ ∀ t, g (k+t) = if t%4=3 then 1 else 0 := by
  have hqclose : q p = q 0 := by simpa only [Nat.mod_self] using hqmod p
  have hf (t : Nat) :
      lowerPotential (q (t+1))+1 ≤ lowerPotential (q t)+4*g t ∧
      (lowerPotential (q (t+1))+1 = lowerPotential (q t)+4*g t →
        lowerRank (q t) ≤ lowerRank (q (t+1)) ∧
        (lowerRank (q t) = lowerRank (q (t+1)) →
          (q t=1 ∨ q t=2 ∨ q t=5 ∨ q t=10) ∧
          outerPhase (q (t+1)) = (outerPhase (q t)+1)%4 ∧
          g t = if outerPhase (q t)=3 then 1 else 0)) := by
    have h := finite_lower_clock (q t) (List.mem_range.mpr (by have := (hqb t).2; omega))
      (c t) (List.mem_range.mpr (by have := hcb t; omega)) (hqb t).1
    rw [←hn t, ←hg t] at h
    exact h
  let f := fun t => (lowerPotential (q t) : Int) + (t : Int) - 4*(G t : Int)
  have hfs (t : Nat) (ht : t < p) : f (t+1) ≤ f t := by
    have h := (hf t).1
    have hcount := hG t
    dsimp [f]
    omega
  have hfc : f p = f 0 := by dsimp [f]; rw [hqclose,hG0]; omega
  have heq (t : Nat) (ht : t < p) :
      lowerPotential (q (t+1))+1 = lowerPotential (q t)+4*g t := by
    have h := cyclic_down p f hfs hfc t ht
    have hcount := hG t
    dsimp [f] at h
    omega
  have hrs (t : Nat) (ht : t < p) : lowerRank (q t) ≤ lowerRank (q (t+1)) :=
    ((hf t).2 (heq t ht)).1
  have hrc : lowerRank (q p) = lowerRank (q 0) := congrArg lowerRank hqclose
  have hre (t : Nat) (ht : t < p) : lowerRank (q t) = lowerRank (q (t+1)) := by
    have h := cyclic_down p (fun i => -(lowerRank (q i) : Int))
      (fun i hi => by dsimp only; have hh := hrs i hi; omega)
      (by dsimp only; rw [hrc]) t ht
    dsimp only at h
    omega
  have hcritical (t : Nat) (ht : t < p) := ((hf t).2 (heq t ht)).2 (hre t ht)
  have hall (t : Nat) :
      outerPhase (q (t+1)) = (outerPhase (q t)+1)%4 ∧
      g t = if outerPhase (q t)=3 then 1 else 0 := by
    have h := (hcritical (t%p) (Nat.mod_lt _ hp)).2
    have hqn : q (t%p+1) = q (t+1) := by
      rw [hqmod (t%p+1), hqmod (t+1)]
      congr 1
      simp [Nat.add_mod]
    rw [hqn, ←hqmod t, ←hgmod t] at h
    exact h
  have hphase (t : Nat) : outerPhase (q t) = (outerPhase (q 0)+t)%4 := by
    induction t with
    | zero => have := outerPhase_bound (q 0); omega
    | succ t ih => rw [(hall t).1,ih]; omega
  have hp4 : p%4=0 := by
    have h := hphase p
    rw [hqclose] at h
    have := outerPhase_bound (q 0)
    omega
  refine ⟨hp4,(4-outerPhase (q 0))%4,by omega,?_⟩
  intro t
  rw [(hall _).2,hphase]
  have he : (outerPhase (q 0)+((4-outerPhase (q 0))%4+t))%4 = t%4 := by
    have := outerPhase_bound (q 0)
    omega
  rw [he]

theorem actual_outer_step (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    carry q L = (q 0 + carry q (L-1))/10 ∧
      nextColumns q L 0 = rootNext (q 0) (carry q (L-1)) := by
  have hc : carry q L = (q 0 + carry q (L-1))/10 := by
    simpa only [Nat.sub_zero] using
      (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  refine ⟨hc,?_⟩
  unfold rootNext
  rw [←hc]
  by_cases h : carry q L = 0
  · rw [if_pos h]
    have he := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 h
    simpa only [carry,Nat.add_zero,Nat.sub_zero] using he
  · have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have h1 : carry q L = 1 := by omega
    rw [if_neg h]
    have he := folded_emission_overflow q L 0 ha.1 h1
    simpa only [carry,Nat.add_zero,Nat.sub_zero,extended,Nat.lt_irrefl,if_false,h1] using he

/-- Equality in the width budget of a literal endpoint cycle has the actual
overflow word (0001)^r after a rotation by at most three additions. -/
theorem quarter_shifted_clock (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) (hsat : p=4*growth K p s p) :
    p%4=0 ∧ ∃ k, k≤3 ∧ ∀ t,
      gain K (phase p s (k+t)) = if t%4=3 then 1 else 0 := by
  let base := initialColumns K (s 0) 3
  let L := width K 3
  let q := fun t => endpointColumn K (phase p s t) 0
  let c := fun t => carry (iterPairs base L t).2 ((iterPairs base L t).1-1)
  let g := fun t => gain K (phase p s t)
  have ha : Admissible L base := NormalizationBridge.canonical_admissible
    (number K (s 0) 3) (word K (s 0) 3) L
    (word_canonical K (s 0) 3 hK (hc.2 0 hc.1).1)
  have hq (t : Nat) : (iterPairs base L t).2 0 = q t := by
    have hh := iterated_columns K p s 3 t hK hc
    change (iterPairs (initialColumns K (s 0) 3) (width K 3) t).2 0 = _
    rw [hh.2 0 (by unfold width; omega),word_endpoint_column K _ _ 0 (by omega)]
  have hsem (t : Nat) : g t = (q t+c t)/10 ∧ q (t+1) = rootNext (q t) (c t) := by
    have had := CarryHistory.iterPairs_admissible base L t ha
    have hh := actual_outer_step (iterPairs base L t).2 (iterPairs base L t).1 had
    have hclock := iterated_clock K p s 3 t hK hc
    have hn : nextColumns (iterPairs base L t).2 (iterPairs base L t).1 0 = q (t+1) :=
      hq (t+1)
    rw [hq t,hn] at hh
    rw [hclock] at hh
    exact hh
  apply quarter_clock_of_outer p q c g (growth K p s) hc.1
  · intro t
    have had := CarryHistory.iterPairs_admissible base L t ha
    have hpos := had.2.1
    have hbound := had.2.2.1 0 had.1
    rw [hq t] at hpos hbound
    exact ⟨hpos,hbound⟩
  · intro t
    have had := CarryHistory.iterPairs_admissible base L t ha
    exact carry_bounded _ _ had.2.2.1 _ (by omega)
  · exact fun t => (hsem t).1
  · exact fun t => (hsem t).2
  · intro t
    simp [q,phase]
  · intro t
    simp [g,phase]
  · rfl
  · intro t
    rfl
  · exact hsat

end CentreEndpointDensity
