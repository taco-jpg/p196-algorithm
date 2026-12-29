import P196.Direct196Nongrowth.KFourPositiveSecondCore

/-!
Two adjacent reset cells of the SAME three nongrowing rows. The complete
final-low word is retained. The actual caller derives every guard field.
-/
namespace Direct196Nongrowth.KFourPositiveResetCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore

set_option autoImplicit false
set_option Elab.async false

structure ResetGuard (q : Nat → Nat) (L i : Nat) : Prop where
  admissible : Admissible L q
  room : i+1<L
  source_nongrowing : carry q L=0
  first_nongrowing : carry (row1 q L) L=0
  second_nongrowing : carry (row2 q L) L=0
  source_low : carry q i=0
  source_back : backCarry q L i=0
  first_low : carry (row1 q L) i=0
  first_back : backCarry (row1 q L) L i=0
  second_low : carry (row2 q L) i=0
  whole_low : ∀ j, j<L → row3 q L j≤9

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    backCarry q L i=(q i+backCarry q L (i+1))/10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L-(i+1)=L-1-i := by omega
  simpa only [backCarry, idx] using h

private theorem ng_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) (hz : carry q L=0) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=
      2*q i+carry q i+backCarry q L (i+1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have idx : L-(i+1)=L-1-i := by omega
  simpa only [backCarry, idx] using h

private structure CurrentReset (q : Nat → Nat) (L i : Nat) : Prop where
  first_admissible : Admissible L (row1 q L)
  second_admissible : Admissible L (row2 q L)
  source_bit : backCarry q L (i+1)≤1
  first_bit : backCarry (row1 q L) L (i+1)≤1
  second_bit : backCarry (row2 q L) L (i+1)≤1
  source_low_next : carry q (i+1)=0
  first_low_next : carry (row1 q L) (i+1)=0
  first_value : row1 q L i=2*q i+backCarry q L (i+1)
  second_value : row2 q L i=2*row1 q L i+backCarry (row1 q L) L (i+1)
  second_low_next : carry (row2 q L) (i+1)=row2 q L i/10
  second_high : backCarry (row2 q L) L i=
    (row2 q L i+backCarry (row2 q L) L (i+1))/10
  final_balance : row3 q L i+
    10*(carry (row2 q L) (i+1)+backCarry (row2 q L) L i)=
      2*row2 q L i+backCarry (row2 q L) L (i+1)

private theorem current_reset (q : Nat → Nat) (L i : Nat)
    (hR : ResetGuard q L i) (hsmall : q i≤3) : CurrentReset q L i := by
  have hi : i<L := by have h := hR.room; omega
  have haF : Admissible L (row1 q L) := by
    simpa only [nextWidth, hR.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hR.admissible
  have haH : Admissible L (row2 q L) := by
    simpa only [nextWidth, hR.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L haF
  have a := backCarry_bounded q L (i+1) hR.admissible.2.2.1
  have b := backCarry_bounded (row1 q L) L (i+1) haF.2.2.1
  have c := backCarry_bounded (row2 q L) L (i+1) haH.2.2.1
  have ql : carry q (i+1)=0 := by
    change (q i+carry q i)/10=0
    rw [hR.source_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have qc := ng_cell q L i hR.admissible hi hR.source_nongrowing
  rw [ql, hR.source_back, hR.source_low] at qc
  have f : row1 q L i=2*q i+backCarry q L (i+1) := by
    simpa only [Nat.add_zero, Nat.mul_zero] using qc
  have fb : row1 q L i≤7 := by omega
  have fl : carry (row1 q L) (i+1)=0 := by
    change (row1 q L i+carry (row1 q L) i)/10=0
    rw [hR.first_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have fc := ng_cell (row1 q L) L i haF hi hR.first_nongrowing
  rw [fl, hR.first_back, hR.first_low] at fc
  have h : row2 q L i=2*row1 q L i+backCarry (row1 q L) L (i+1) := by
    simpa only [Nat.add_zero, Nat.mul_zero] using fc
  have hl : carry (row2 q L) (i+1)=row2 q L i/10 := by
    change (row2 q L i+carry (row2 q L) i)/10=row2 q L i/10
    rw [hR.second_low, Nat.add_zero]
  have hh := back_step (row2 q L) L i haH hi
  have hc := ng_cell (row2 q L) L i haH hi hR.second_nongrowing
  rw [hR.second_low, Nat.add_zero] at hc
  exact ⟨haF, haH, a, b, c, ql, fl, f, h, hl, hh, hc⟩

private theorem two_current_ports (a b c f h d l u : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hf : f=4+a) (hh : h=2*f+b)
    (hl : l=h/10) (hu : u=(h+c)/10)
    (hd : d+10*(l+u)=2*h+c) (hd9 : d≤9) :
    a=1 ∨ (a=0 ∧ b=1 ∧ c=1) := by
  have hab : a=0 ∨ a=1 := by omega
  rcases hab with ha0 | ha1
  · have hl0 : l=0 := by omega
    have hu1 : u=1 := by omega
    exact Or.inr ⟨ha0, by omega, by omega⟩
  · exact Or.inl ha1

private theorem two_following_constraints (q f h a b c l : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hf : f=2*q+a) (hl : l=f/10)
    (hfb : 1=(f+b)/10) (hhb : 1=(h+c)/10)
    (hh : h+10*(l+1)=2*f+b) : 4≤q ∧ q≠5 ∧ q≠6 := by
  have hf9 : 9≤f := by omega
  have hh9 : 9≤h := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hq
    have hl1 : l=1 := by omega
    omega
  · intro hq
    have hl1 : l=1 := by omega
    omega

private theorem three_current_ports (a b c f h d l u : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hf : f=6+a) (hh : h=2*f+b)
    (hl : l=h/10) (hu : u=(h+c)/10)
    (hd : d+10*(l+u)=2*h+c) (hd9 : d≤9) :
    l=1 ∧ (a=1 → b=0) := by
  have hl1 : l=1 := by omega
  have hu1 : u=1 := by omega
  refine ⟨hl1, ?_⟩
  intro ha1
  omega

private theorem three_nine_impossible (a b c an bn cn f h d fl hl : Nat)
    (ha : a≤1) (han : an≤1) (hbn : bn≤1) (hcn : cn≤1)
    (hab : a=1 → b=0)
    (hqa : a=(9+an)/10) (hf : f+10*a=18+an)
    (hfb : b=(f+bn)/10) (hfl : fl=f/10)
    (hh : h+10*(fl+b)=2*f+bn)
    (hhb : c=(h+cn)/10) (hhl : hl=(h+1)/10)
    (hd : d+10*(hl+c)=2*h+1+cn) (hd9 : d≤9) : False := by
  have habits : a=0 ∨ a=1 := by omega
  rcases habits with ha0 | ha1
  · have han0 : an=0 := by omega
    have hf18 : f=18 := by omega
    have hb1 : b=1 := by omega
    have hfl1 : fl=1 := by omega
    have hh16 : h=16+bn := by omega
    have hc1 : c=1 := by omega
    have hhl1 : hl=1 := by omega
    omega
  · have hb0 : b=0 := hab ha1
    have han1 : an=1 := by omega
    have hf9 : f=9 := by omega
    have hbn0 : bn=0 := by omega
    have hfl0 : fl=0 := by omega
    have hh18 : h=18 := by omega
    have hc1 : c=1 := by omega
    have hhl1 : hl=1 := by omega
    omega

/-- A source2 reset forces a later coefficient at least4, excluding5 and6.
The reflected-one alternative is retained and forces that coefficient≥9. -/
theorem two_reset_next_restriction (q : Nat → Nat) (L i : Nat)
    (hR : ResetGuard q L i) (h2 : q i=2) :
    4≤q (i+1) ∧ q (i+1)≠5 ∧ q (i+1)≠6 := by
  have hi : i<L := by have h := hR.room; omega
  have current := current_reset q L i hR (by omega)
  have ports := two_current_ports
    (backCarry q L (i+1)) (backCarry (row1 q L) L (i+1))
    (backCarry (row2 q L) L (i+1))
    (row1 q L i) (row2 q L i) (row3 q L i)
    (carry (row2 q L) (i+1)) (backCarry (row2 q L) L i)
    current.source_bit current.first_bit current.second_bit
    (by simpa only [h2, Nat.reduceMul] using current.first_value)
    current.second_value current.second_low_next current.second_high
    current.final_balance (hR.whole_low i hi)
  have an := backCarry_bounded q L (i+1+1) hR.admissible.2.2.1
  have bn := backCarry_bounded (row1 q L) L (i+1+1) current.first_admissible.2.2.1
  have cn := backCarry_bounded (row2 q L) L (i+1+1) current.second_admissible.2.2.1
  have qa := back_step q L (i+1) hR.admissible hR.room
  rcases ports with ha1 | hzero
  · rw [ha1] at qa
    have hq9 : 9≤q (i+1) := by omega
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨ha0, hb1, hc1⟩ := hzero
    rw [ha0] at qa
    have hq9 : q (i+1)≤9 := by omega
    have qlow : carry q (i+1+1)=0 := by
      change (q (i+1)+carry q (i+1))/10=0
      rw [current.source_low_next, Nat.add_zero]
      exact Nat.div_eq_of_lt (by omega)
    have qc := ng_cell q L (i+1) hR.admissible hR.room hR.source_nongrowing
    rw [qlow, ha0, current.source_low_next] at qc
    have fn : row1 q L (i+1)=2*q (i+1)+backCarry q L (i+1+1) := by
      simpa only [Nat.add_zero, Nat.mul_zero] using qc
    have fl : carry (row1 q L) (i+1+1)=row1 q L (i+1)/10 := by
      change (row1 q L (i+1)+carry (row1 q L) (i+1))/10=row1 q L (i+1)/10
      rw [current.first_low_next, Nat.add_zero]
    have fb := back_step (row1 q L) L (i+1) current.first_admissible hR.room
    rw [hb1] at fb
    have hb := back_step (row2 q L) L (i+1) current.second_admissible hR.room
    rw [hc1] at hb
    have fc := ng_cell (row1 q L) L (i+1) current.first_admissible hR.room
      hR.first_nongrowing
    rw [current.first_low_next, hb1, Nat.add_zero] at fc
    exact two_following_constraints (q (i+1)) (row1 q L (i+1))
      (row2 q L (i+1)) (backCarry q L (i+1+1))
      (backCarry (row1 q L) L (i+1+1)) (backCarry (row2 q L) L (i+1+1))
      (carry (row1 q L) (i+1+1)) an bn cn fn fl fb hb fc

/-- A source3 reset cannot be followed by source9. Both possible reflected
source ports are tested against the next complete three-row low condition. -/
theorem three_reset_next_not_nine (q : Nat → Nat) (L i : Nat)
    (hR : ResetGuard q L i) (h3 : q i=3) : q (i+1)≠9 := by
  intro h9
  have hi : i<L := by have h := hR.room; omega
  have current := current_reset q L i hR (by omega)
  have ports := three_current_ports
    (backCarry q L (i+1)) (backCarry (row1 q L) L (i+1))
    (backCarry (row2 q L) L (i+1))
    (row1 q L i) (row2 q L i) (row3 q L i)
    (carry (row2 q L) (i+1)) (backCarry (row2 q L) L i)
    current.source_bit current.first_bit current.second_bit
    (by simpa only [h3, Nat.reduceMul] using current.first_value)
    current.second_value current.second_low_next current.second_high
    current.final_balance (hR.whole_low i hi)
  have an := backCarry_bounded q L (i+1+1) hR.admissible.2.2.1
  have bn := backCarry_bounded (row1 q L) L (i+1+1) current.first_admissible.2.2.1
  have cn := backCarry_bounded (row2 q L) L (i+1+1) current.second_admissible.2.2.1
  have qa := back_step q L (i+1) hR.admissible hR.room
  rw [h9] at qa
  have qlow : carry q (i+1+1)=0 := by
    change (q (i+1)+carry q (i+1))/10=0
    rw [h9, current.source_low_next]
  have qc := ng_cell q L (i+1) hR.admissible hR.room hR.source_nongrowing
  rw [qlow, h9, current.source_low_next] at qc
  have fn : row1 q L (i+1)+10*backCarry q L (i+1)=
      18+backCarry q L (i+1+1) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.reduceMul] using qc
  have fb := back_step (row1 q L) L (i+1) current.first_admissible hR.room
  have fl : carry (row1 q L) (i+1+1)=row1 q L (i+1)/10 := by
    change (row1 q L (i+1)+carry (row1 q L) (i+1))/10=row1 q L (i+1)/10
    rw [current.first_low_next, Nat.add_zero]
  have fc := ng_cell (row1 q L) L (i+1) current.first_admissible hR.room
    hR.first_nongrowing
  rw [current.first_low_next, Nat.add_zero] at fc
  have hb := back_step (row2 q L) L (i+1) current.second_admissible hR.room
  have hl : carry (row2 q L) (i+1+1)=(row2 q L (i+1)+1)/10 := by
    change (row2 q L (i+1)+carry (row2 q L) (i+1))/10=(row2 q L (i+1)+1)/10
    rw [ports.1]
  have hc := ng_cell (row2 q L) L (i+1) current.second_admissible hR.room
    hR.second_nongrowing
  rw [ports.1] at hc
  exact three_nine_impossible
    (backCarry q L (i+1)) (backCarry (row1 q L) L (i+1))
    (backCarry (row2 q L) L (i+1))
    (backCarry q L (i+1+1)) (backCarry (row1 q L) L (i+1+1))
    (backCarry (row2 q L) L (i+1+1))
    (row1 q L (i+1)) (row2 q L (i+1)) (row3 q L (i+1))
    (carry (row1 q L) (i+1+1)) (carry (row2 q L) (i+1+1))
    current.source_bit an bn cn ports.2 qa fn fb fl fc hb hl hc
    (hR.whole_low (i+1) hR.room)

#print axioms two_reset_next_restriction
#print axioms three_reset_next_not_nine

end Direct196Nongrowth.KFourPositiveResetCore
