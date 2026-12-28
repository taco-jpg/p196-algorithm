import P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5≤N)
    (h0 : q 0=5) (h1 : q 1=7) (h2 : q 2=12) (h3 : q 3=9) :
    carry q 3=1 ∧ carry q 4=1 ∧
    (q 4=4 → carry q 5=0 ∧ backCarry q N 3=0 ∧ backCarry q N 4=0) ∧
    (q 4=9 → carry q 5=1 ∧ backCarry q N 3=backCarry q N 4 ∧
      backCarry q N 4=backCarry q N 5) := by
  exact P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.pair_prefix_carry_profile q N hq hN h0 h1 h2 h3

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5≤N)
    (h0 : q 0=5) (h1 : q 1=7) (h2 : q 2=12) (h3 : q 3=9)
    (h4 : q 4=9) (hOut : nextColumns q N 3=0) :
    carry q 5=1 ∧ backCarry q N 3=1 ∧
      backCarry q N 4=1 ∧ backCarry q N 5=1 := by
  exact P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.closing_zero_forces_reflected_ones q N hq hN h0 h1 h2 h3 h4 hOut

example
    (m k : Nat → Nat) (N : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k) (hN : 4≤N)
    (hM0 : m 0=14) (hM1 : m 1=2) (hM2 : m 2=9) (hM3 : m 3=9)
    (hK1 : k 1=7) (hK2 : k 2=12) (hK3 : k 3=9)
    (hMap : ∀ r, r<N → nextColumns m N r=k r) :
    carry m N=1 ∧ carry m 3=0 ∧ backCarry m N 3=1 ∧
      backCarry k (N+1) 3=0 := by
  exact P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.growing_fourteen_child_back_zero m k N hm hk hN hM0 hM1 hM2 hM3 hK1 hK2 hK3 hMap

example
    (m k : Nat → Nat) (N : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k) (hN : 4≤N)
    (hM0 : m 0=14) (hM1 : m 1=2) (hM2 : m 2=9) (hM3 : m 3=9)
    (hK0 : k 0=5) (hK1 : k 1=7) (hK2 : k 2=12) (hK3 : k 3=9)
    (hMap : ∀ r, r<N → nextColumns m N r=k r)
    (hOut : nextColumns k (N+1) 3=0) : False := by
  exact P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.repeated_cycle_seam_impossible m k N hm hk hN hM0 hM1 hM2 hM3 hK0 hK1 hK2 hK3 hMap hOut

#print axioms P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.pair_prefix_carry_profile
#print axioms P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.closing_zero_forces_reflected_ones
#print axioms P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.growing_fourteen_child_back_zero
#print axioms P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase.repeated_cycle_seam_impossible
