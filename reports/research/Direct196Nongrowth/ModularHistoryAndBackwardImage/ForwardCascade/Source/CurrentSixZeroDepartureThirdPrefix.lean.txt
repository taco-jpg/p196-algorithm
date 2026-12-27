import P196.Foundations.LychrelDigitSums

/-! Exact zero-departure current-prefix transport through three nongrowing
steps. No actual196 occurrence, uniform smallness, selected exit or
contradiction is asserted. Source only, native verification pending. -/
namespace P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix
open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem low_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)

private theorem small_column_carries
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi : i < L) (hSmall : q i ≤ 8) :
    carry q (i+1)=0 ∧ backCarry q L i=0 := by
  have hLow := low_bounds q i
  have hBack := back_bounds q L i hq hi
  have hLowBit := low_bit q L i hq (Nat.le_of_lt hi)
  have hBackBit := back_bit q L (i+1) hq
  constructor <;> omega

private theorem large_column_carries
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi : i < L) (hLarge : 10 ≤ q i) :
    carry q (i+1)=1 ∧ backCarry q L i=1 := by
  have hLow := low_bounds q i
  have hBack := back_bounds q L i hq hi
  have hLowBit := low_bit q L i hq (Nat.le_of_lt hi)
  have hBackBit := back_bit q L (i+1) hq
  have hBound : q i ≤ 18 := hq.2.2.1 i hi
  constructor <;> omega

private theorem first_nongrowing_prefix
    (d : Nat → Nat) (L : Nat) (hd : Admissible L d) (hL : 8 ≤ L)
    (hp : [d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7] = [1,7,15,11,6,14,9,1]) :
    let u := nextColumns d L
    carry d L = 0 ∧ Admissible L u ∧
    [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,15,11,3,14,8,9] ∧
    u 7 = 3 + backCarry d L 8 ∧ 3 ≤ u 7 ∧ u 7 ≤ 4 := by
  let u := nextColumns d L
  rcases List.cons.inj hp with ⟨hd0, hp⟩
  rcases List.cons.inj hp with ⟨hd1, hp⟩
  rcases List.cons.inj hp with ⟨hd2, hp⟩
  rcases List.cons.inj hp with ⟨hd3, hp⟩
  rcases List.cons.inj hp with ⟨hd4, hp⟩
  rcases List.cons.inj hp with ⟨hd5, hp⟩
  rcases List.cons.inj hp with ⟨hd6, hp⟩
  have hd7 := (List.cons.inj hp).1
  have hdng : carry d L = 0 :=
    NormalizationBridge.outer_small_no_overflow d L hd (by omega)
  have hdl0 : carry d 0 = 0 := rfl
  have hcd0 := small_column_carries d L 0 hd (by omega) (by omega)
  change carry d 1 = 0 ∧ backCarry d L 0 = 0 at hcd0
  rcases hcd0 with ⟨hdl1, hdb0⟩
  have hcd1 := small_column_carries d L 1 hd (by omega) (by omega)
  change carry d 2 = 0 ∧ backCarry d L 1 = 0 at hcd1
  rcases hcd1 with ⟨hdl2, hdb1⟩
  have hcd4 := small_column_carries d L 4 hd (by omega) (by omega)
  change carry d 5 = 0 ∧ backCarry d L 4 = 0 at hcd4
  rcases hcd4 with ⟨hdl5, hdb4⟩
  have hcd7 := small_column_carries d L 7 hd (by omega) (by omega)
  change carry d 8 = 0 ∧ backCarry d L 7 = 0 at hcd7
  rcases hcd7 with ⟨hdl8, hdb7⟩
  have hcd2 := large_column_carries d L 2 hd (by omega) (by omega)
  change carry d 3 = 1 ∧ backCarry d L 2 = 1 at hcd2
  rcases hcd2 with ⟨hdl3, hdb2⟩
  have hcd3 := large_column_carries d L 3 hd (by omega) (by omega)
  change carry d 4 = 1 ∧ backCarry d L 3 = 1 at hcd3
  rcases hcd3 with ⟨hdl4, hdb3⟩
  have hcd5 := large_column_carries d L 5 hd (by omega) (by omega)
  change carry d 6 = 1 ∧ backCarry d L 5 = 1 at hcd5
  rcases hcd5 with ⟨hdl6, hdb5⟩
  have hdl7 : carry d 7 = 1 := by
    have h := low_bounds d 6
    change 10 * carry d 7 ≤ d 6 + carry d 6 ∧
      d 6 + carry d 6 ≤ 10 * carry d 7 + 9 at h
    rw [hd6,hdl6] at h
    omega
  have hdb6 : backCarry d L 6 = 0 := by
    have h := back_bounds d L 6 hd (by omega)
    change 10 * backCarry d L 6 ≤ d 6 + backCarry d L 7 ∧
      d 6 + backCarry d L 7 ≤ 10 * backCarry d L 6 + 9 at h
    rw [hd6,hdb7] at h
    omega
  have hu0 : u 0 = 2 := by
    have he := ng_relation d L 0 hd (by omega) hdng
    change u 0 + 10 * (carry d 1 + backCarry d L 0) =
      2 * d 0 + carry d 0 + backCarry d L 1 at he
    rw [hd0,hdl1,hdb0,hdl0,hdb1] at he
    omega
  have hu1 : u 1 = 15 := by
    have he := ng_relation d L 1 hd (by omega) hdng
    change u 1 + 10 * (carry d 2 + backCarry d L 1) =
      2 * d 1 + carry d 1 + backCarry d L 2 at he
    rw [hd1,hdl2,hdb1,hdl1,hdb2] at he
    omega
  have hu2 : u 2 = 11 := by
    have he := ng_relation d L 2 hd (by omega) hdng
    change u 2 + 10 * (carry d 3 + backCarry d L 2) =
      2 * d 2 + carry d 2 + backCarry d L 3 at he
    rw [hd2,hdl3,hdb2,hdl2,hdb3] at he
    omega
  have hu3 : u 3 = 3 := by
    have he := ng_relation d L 3 hd (by omega) hdng
    change u 3 + 10 * (carry d 4 + backCarry d L 3) =
      2 * d 3 + carry d 3 + backCarry d L 4 at he
    rw [hd3,hdl4,hdb3,hdl3,hdb4] at he
    omega
  have hu4 : u 4 = 14 := by
    have he := ng_relation d L 4 hd (by omega) hdng
    change u 4 + 10 * (carry d 5 + backCarry d L 4) =
      2 * d 4 + carry d 4 + backCarry d L 5 at he
    rw [hd4,hdl5,hdb4,hdl4,hdb5] at he
    omega
  have hu5 : u 5 = 8 := by
    have he := ng_relation d L 5 hd (by omega) hdng
    change u 5 + 10 * (carry d 6 + backCarry d L 5) =
      2 * d 5 + carry d 5 + backCarry d L 6 at he
    rw [hd5,hdl6,hdb5,hdl5,hdb6] at he
    omega
  have hu6 : u 6 = 9 := by
    have he := ng_relation d L 6 hd (by omega) hdng
    change u 6 + 10 * (carry d 7 + backCarry d L 6) =
      2 * d 6 + carry d 6 + backCarry d L 7 at he
    rw [hd6,hdl7,hdb6,hdl6,hdb7] at he
    omega
  have hu7 : u 7 = 3 + backCarry d L 8 := by
    have he := ng_relation d L 7 hd (by omega) hdng
    change u 7 + 10 * (carry d 8 + backCarry d L 7) =
      2 * d 7 + carry d 7 + backCarry d L 8 at he
    rw [hd7,hdl8,hdb7,hdl7] at he
    omega
  have hwd : nextWidth d L = L := by
    unfold nextWidth
    exact if_pos hdng
  have hu : Admissible L u := by
    have h := NormalizationBridge.admissible_next d L hd
    rw [hwd] at h
    exact h
  have hb8 := back_bit d L 8 hd
  exact ⟨hdng,hu,by rw [hu0,hu1,hu2,hu3,hu4,hu5,hu6],hu7,by omega,by omega⟩

private theorem second_nongrowing_prefix
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 8 ≤ L)
    (hp : [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,15,11,3,14,8,9]) (hSmall : u 7 ≤ 8) :
    let r := nextColumns u L
    carry u L = 0 ∧ Admissible L r ∧
    [r 0,r 1,r 2,r 3,r 4,r 5,r 6] = [5,11,3,8,8,17,18] := by
  let r := nextColumns u L
  rcases List.cons.inj hp with ⟨hu0, hp⟩
  rcases List.cons.inj hp with ⟨hu1, hp⟩
  rcases List.cons.inj hp with ⟨hu2, hp⟩
  rcases List.cons.inj hp with ⟨hu3, hp⟩
  rcases List.cons.inj hp with ⟨hu4, hp⟩
  rcases List.cons.inj hp with ⟨hu5, hp⟩
  have hu6 := (List.cons.inj hp).1
  have hung : carry u L = 0 :=
    NormalizationBridge.outer_small_no_overflow u L hu (by omega)
  have hul0 : carry u 0 = 0 := rfl
  have hcu0 := small_column_carries u L 0 hu (by omega) (by omega)
  change carry u 1 = 0 ∧ backCarry u L 0 = 0 at hcu0
  rcases hcu0 with ⟨hul1, hub0⟩
  have hcu3 := small_column_carries u L 3 hu (by omega) (by omega)
  change carry u 4 = 0 ∧ backCarry u L 3 = 0 at hcu3
  rcases hcu3 with ⟨hul4, hub3⟩
  have hcu5 := small_column_carries u L 5 hu (by omega) (by omega)
  change carry u 6 = 0 ∧ backCarry u L 5 = 0 at hcu5
  rcases hcu5 with ⟨hul6, hub5⟩
  have hcu7 := small_column_carries u L 7 hu (by omega) (by omega)
  change carry u 8 = 0 ∧ backCarry u L 7 = 0 at hcu7
  rcases hcu7 with ⟨hul8, hub7⟩
  have hcu1 := large_column_carries u L 1 hu (by omega) (by omega)
  change carry u 2 = 1 ∧ backCarry u L 1 = 1 at hcu1
  rcases hcu1 with ⟨hul2, hub1⟩
  have hcu2 := large_column_carries u L 2 hu (by omega) (by omega)
  change carry u 3 = 1 ∧ backCarry u L 2 = 1 at hcu2
  rcases hcu2 with ⟨hul3, hub2⟩
  have hcu4 := large_column_carries u L 4 hu (by omega) (by omega)
  change carry u 5 = 1 ∧ backCarry u L 4 = 1 at hcu4
  rcases hcu4 with ⟨hul5, hub4⟩
  have hul7 : carry u 7 = 0 := by
    have h := low_bounds u 6
    change 10 * carry u 7 ≤ u 6 + carry u 6 ∧
      u 6 + carry u 6 ≤ 10 * carry u 7 + 9 at h
    rw [hu6,hul6] at h
    omega
  have hub6 : backCarry u L 6 = 0 := by
    have h := back_bounds u L 6 hu (by omega)
    change 10 * backCarry u L 6 ≤ u 6 + backCarry u L 7 ∧
      u 6 + backCarry u L 7 ≤ 10 * backCarry u L 6 + 9 at h
    rw [hu6,hub7] at h
    omega
  have hr0 : r 0 = 5 := by
    have he := ng_relation u L 0 hu (by omega) hung
    change r 0 + 10 * (carry u 1 + backCarry u L 0) =
      2 * u 0 + carry u 0 + backCarry u L 1 at he
    rw [hu0,hul1,hub0,hul0,hub1] at he
    omega
  have hr1 : r 1 = 11 := by
    have he := ng_relation u L 1 hu (by omega) hung
    change r 1 + 10 * (carry u 2 + backCarry u L 1) =
      2 * u 1 + carry u 1 + backCarry u L 2 at he
    rw [hu1,hul2,hub1,hul1,hub2] at he
    omega
  have hr2 : r 2 = 3 := by
    have he := ng_relation u L 2 hu (by omega) hung
    change r 2 + 10 * (carry u 3 + backCarry u L 2) =
      2 * u 2 + carry u 2 + backCarry u L 3 at he
    rw [hu2,hul3,hub2,hul2,hub3] at he
    omega
  have hr3 : r 3 = 8 := by
    have he := ng_relation u L 3 hu (by omega) hung
    change r 3 + 10 * (carry u 4 + backCarry u L 3) =
      2 * u 3 + carry u 3 + backCarry u L 4 at he
    rw [hu3,hul4,hub3,hul3,hub4] at he
    omega
  have hr4 : r 4 = 8 := by
    have he := ng_relation u L 4 hu (by omega) hung
    change r 4 + 10 * (carry u 5 + backCarry u L 4) =
      2 * u 4 + carry u 4 + backCarry u L 5 at he
    rw [hu4,hul5,hub4,hul4,hub5] at he
    omega
  have hr5 : r 5 = 17 := by
    have he := ng_relation u L 5 hu (by omega) hung
    change r 5 + 10 * (carry u 6 + backCarry u L 5) =
      2 * u 5 + carry u 5 + backCarry u L 6 at he
    rw [hu5,hul6,hub5,hul5,hub6] at he
    omega
  have hr6 : r 6 = 18 := by
    have he := ng_relation u L 6 hu (by omega) hung
    change r 6 + 10 * (carry u 7 + backCarry u L 6) =
      2 * u 6 + carry u 6 + backCarry u L 7 at he
    rw [hu6,hul7,hub6,hul6,hub7] at he
    omega
  have hwu : nextWidth u L = L := by
    unfold nextWidth
    exact if_pos hung
  have hr : Admissible L r := by
    have h := NormalizationBridge.admissible_next u L hu
    rw [hwu] at h
    exact h
  exact ⟨hung,hr,by rw [hr0,hr1,hr2,hr3,hr4,hr5,hr6]⟩

private theorem third_nongrowing_prefix
    (r : Nat → Nat) (L : Nat) (hr : Admissible L r) (hL : 8 ≤ L)
    (hp : [r 0,r 1,r 2,r 3,r 4,r 5,r 6] = [5,11,3,8,8,17,18]) :
    let q := nextColumns r L
    carry r L = 0 ∧ Admissible L q ∧ carry q L = 1 ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15] := by
  let q := nextColumns r L
  rcases List.cons.inj hp with ⟨hr0, hp⟩
  rcases List.cons.inj hp with ⟨hr1, hp⟩
  rcases List.cons.inj hp with ⟨hr2, hp⟩
  rcases List.cons.inj hp with ⟨hr3, hp⟩
  rcases List.cons.inj hp with ⟨hr4, hp⟩
  rcases List.cons.inj hp with ⟨hr5, hp⟩
  have hr6 := (List.cons.inj hp).1
  have hrng : carry r L = 0 :=
    NormalizationBridge.outer_small_no_overflow r L hr (by omega)
  have hrl0 : carry r 0 = 0 := rfl
  have hcr0 := small_column_carries r L 0 hr (by omega) (by omega)
  change carry r 1 = 0 ∧ backCarry r L 0 = 0 at hcr0
  rcases hcr0 with ⟨hrl1, hrb0⟩
  have hcr2 := small_column_carries r L 2 hr (by omega) (by omega)
  change carry r 3 = 0 ∧ backCarry r L 2 = 0 at hcr2
  rcases hcr2 with ⟨hrl3, hrb2⟩
  have hcr3 := small_column_carries r L 3 hr (by omega) (by omega)
  change carry r 4 = 0 ∧ backCarry r L 3 = 0 at hcr3
  rcases hcr3 with ⟨hrl4, hrb3⟩
  have hcr4 := small_column_carries r L 4 hr (by omega) (by omega)
  change carry r 5 = 0 ∧ backCarry r L 4 = 0 at hcr4
  rcases hcr4 with ⟨hrl5, hrb4⟩
  have hcr1 := large_column_carries r L 1 hr (by omega) (by omega)
  change carry r 2 = 1 ∧ backCarry r L 1 = 1 at hcr1
  rcases hcr1 with ⟨hrl2, hrb1⟩
  have hcr5 := large_column_carries r L 5 hr (by omega) (by omega)
  change carry r 6 = 1 ∧ backCarry r L 5 = 1 at hcr5
  rcases hcr5 with ⟨hrl6, hrb5⟩
  have hcr6 := large_column_carries r L 6 hr (by omega) (by omega)
  change carry r 7 = 1 ∧ backCarry r L 6 = 1 at hcr6
  rcases hcr6 with ⟨hrl7, hrb6⟩
  have hq0 : q 0 = 11 := by
    have he := ng_relation r L 0 hr (by omega) hrng
    change q 0 + 10 * (carry r 1 + backCarry r L 0) =
      2 * r 0 + carry r 0 + backCarry r L 1 at he
    rw [hr0,hrl1,hrb0,hrl0,hrb1] at he
    omega
  have hq1 : q 1 = 2 := by
    have he := ng_relation r L 1 hr (by omega) hrng
    change q 1 + 10 * (carry r 2 + backCarry r L 1) =
      2 * r 1 + carry r 1 + backCarry r L 2 at he
    rw [hr1,hrl2,hrb1,hrl1,hrb2] at he
    omega
  have hq2 : q 2 = 7 := by
    have he := ng_relation r L 2 hr (by omega) hrng
    change q 2 + 10 * (carry r 3 + backCarry r L 2) =
      2 * r 2 + carry r 2 + backCarry r L 3 at he
    rw [hr2,hrl3,hrb2,hrl2,hrb3] at he
    omega
  have hq3 : q 3 = 16 := by
    have he := ng_relation r L 3 hr (by omega) hrng
    change q 3 + 10 * (carry r 4 + backCarry r L 3) =
      2 * r 3 + carry r 3 + backCarry r L 4 at he
    rw [hr3,hrl4,hrb3,hrl3,hrb4] at he
    omega
  have hq4 : q 4 = 17 := by
    have he := ng_relation r L 4 hr (by omega) hrng
    change q 4 + 10 * (carry r 5 + backCarry r L 4) =
      2 * r 4 + carry r 4 + backCarry r L 5 at he
    rw [hr4,hrl5,hrb4,hrl4,hrb5] at he
    omega
  have hq5 : q 5 = 15 := by
    have he := ng_relation r L 5 hr (by omega) hrng
    change q 5 + 10 * (carry r 6 + backCarry r L 5) =
      2 * r 5 + carry r 5 + backCarry r L 6 at he
    rw [hr5,hrl6,hrb5,hrl5,hrb6] at he
    omega
  have hwr : nextWidth r L = L := by
    unfold nextWidth
    exact if_pos hrng
  have hq : Admissible L q := by
    have h := NormalizationBridge.admissible_next r L hr
    rw [hwr] at h
    exact h
  have hqg : carry q L = 1 :=
    OverflowNormalizationNine.outer_large_overflow q L hq (by omega)
  exact ⟨hrng,hq,hqg,by rw [hq0,hq1,hq2,hq3,hq4,hq5]⟩

theorem physical_current_eight_third_prefix
    (d : Nat → Nat) (L : Nat)
    (hd : Admissible L d) (hL : 8 ≤ L)
    (hPrefix : [d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7] = [1,7,15,11,6,14,9,1]) :
    let u := nextColumns d L
    let r := nextColumns u L
    let q := nextColumns r L
    carry d L = 0 ∧ Admissible L u ∧ carry u L = 0 ∧
    Admissible L r ∧ carry r L = 0 ∧ Admissible L q ∧ carry q L = 1 ∧
    [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,15,11,3,14,8,9] ∧
    u 7 = 3 + backCarry d L 8 ∧ 3 ≤ u 7 ∧ u 7 ≤ 4 ∧
    [r 0,r 1,r 2,r 3,r 4,r 5,r 6] = [5,11,3,8,8,17,18] ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15] := by
  let u := nextColumns d L
  let r := nextColumns u L
  obtain ⟨hdng,hu,hU,hU7,hUlo,hUhi⟩ := first_nongrowing_prefix d L hd hL hPrefix
  obtain ⟨hung,hr,hR⟩ := second_nongrowing_prefix u L hu hL hU (by omega)
  obtain ⟨hrng,hq,hqg,hQ⟩ := third_nongrowing_prefix r L hr hL hR
  exact ⟨hdng,hu,hung,hr,hrng,hq,hqg,hU,hU7,hUlo,hUhi,hR,hQ⟩

theorem actual196_current_eight_third_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (Lychrel196.orbit 196 t) d L) (hL : 8 ≤ L)
    (hPrefix : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,
      columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7] =
      [1,7,15,11,6,14,9,1]) :
    let D := columnSum d L
    let U := nextColumns D L
    let R := nextColumns U L
    let Q := nextColumns R L
    ∃ u r q,
      Canonical (Lychrel196.orbit 196 (t+1)) u L ∧
      Canonical (Lychrel196.orbit 196 (t+2)) r L ∧
      Canonical (Lychrel196.orbit 196 (t+3)) q L ∧
      carry D L = 0 ∧ carry (columnSum u L) L = 0 ∧
      carry (columnSum r L) L = 0 ∧ carry (columnSum q L) L = 1 ∧
      [columnSum u L 0,columnSum u L 1,columnSum u L 2,columnSum u L 3,
        columnSum u L 4,columnSum u L 5,columnSum u L 6] = [2,15,11,3,14,8,9] ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2,columnSum r L 3,
        columnSum r L 4,columnSum r L 5,columnSum r L 6] = [5,11,3,8,8,17,18] ∧
      [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3,
        columnSum q L 4,columnSum q L 5] = [11,2,7,16,17,15] ∧
      (∀ i, i < L → columnSum u L i = U i) ∧
      (∀ i, i < L → columnSum r L i = R i) ∧
      (∀ i, i < L → columnSum q L i = Q i) := by
  let D := columnSum d L
  let U := nextColumns D L
  let R := nextColumns U L
  let Q := nextColumns R L
  have hD : Admissible L D :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 t) d L hd
  obtain ⟨hdng,_hu,hung,_hr,hrng,_hq,hqg,hUP,_hU7,_hUlo,_hUhi,hRP,hQP⟩ :=
    physical_current_eight_third_prefix D L hD hL hPrefix
  have hwD : nextWidth D L = L := by
    unfold nextWidth
    exact if_pos hdng
  have hwU : nextWidth U L = L := by
    unfold nextWidth
    exact if_pos hung
  have hwR : nextWidth R L = L := by
    unfold nextWidth
    exact if_pos hrng
  obtain ⟨u,hu,hUrep⟩ := representation_next
    (Lychrel196.orbit 196 t) d D L hd (fun _ _ => rfl)
  rw [hwD] at hu hUrep
  change Canonical (Lychrel196.orbit 196 (t+1)) u L at hu
  obtain ⟨r,hr,hRrep⟩ := representation_next
    (Lychrel196.orbit 196 (t+1)) u U L hu hUrep
  rw [hwU] at hr hRrep
  change Canonical (Lychrel196.orbit 196 (t+2)) r L at hr
  obtain ⟨q,hq,hQrep⟩ := representation_next
    (Lychrel196.orbit 196 (t+2)) r R L hr hRrep
  rw [hwR] at hq hQrep
  change Canonical (Lychrel196.orbit 196 (t+3)) q L at hq
  have huCarry : carry (columnSum u L) L = 0 :=
    (carry_congr_upto (columnSum u L) U L hUrep L (Nat.le_refl L)).trans hung
  have hrCarry : carry (columnSum r L) L = 0 :=
    (carry_congr_upto (columnSum r L) R L hRrep L (Nat.le_refl L)).trans hrng
  have hqCarry : carry (columnSum q L) L = 1 :=
    (carry_congr_upto (columnSum q L) Q L hQrep L (Nat.le_refl L)).trans hqg
  have huPrefix :
      [columnSum u L 0,columnSum u L 1,columnSum u L 2,columnSum u L 3,
        columnSum u L 4,columnSum u L 5,columnSum u L 6] = [2,15,11,3,14,8,9] := by
    rw [hUrep 0 (by omega),hUrep 1 (by omega),hUrep 2 (by omega),
      hUrep 3 (by omega),hUrep 4 (by omega),hUrep 5 (by omega),hUrep 6 (by omega)]
    exact hUP
  have hrPrefix :
      [columnSum r L 0,columnSum r L 1,columnSum r L 2,columnSum r L 3,
        columnSum r L 4,columnSum r L 5,columnSum r L 6] = [5,11,3,8,8,17,18] := by
    rw [hRrep 0 (by omega),hRrep 1 (by omega),hRrep 2 (by omega),
      hRrep 3 (by omega),hRrep 4 (by omega),hRrep 5 (by omega),hRrep 6 (by omega)]
    exact hRP
  have hqPrefix :
      [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3,
        columnSum q L 4,columnSum q L 5] = [11,2,7,16,17,15] := by
    rw [hQrep 0 (by omega),hQrep 1 (by omega),hQrep 2 (by omega),
      hQrep 3 (by omega),hQrep 4 (by omega),hQrep 5 (by omega)]
    exact hQP
  exact ⟨u,r,q,hu,hr,hq,hdng,huCarry,hrCarry,hqCarry,
    huPrefix,hrPrefix,hqPrefix,hUrep,hRrep,hQrep⟩

private theorem cascade_growth_relation
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L (i-1)) =
      q i + q (i-1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  rw [hind] at he
  exact he

private theorem cascade_first_growth
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6 ≤ L)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15]) :
    let s := nextColumns q L
    carry q L = 1 ∧ nextWidth q L = L+1 ∧ Admissible (L+1) s ∧
    carry s (L+1) = 0 ∧
    [s 0,s 1,s 2,s 3,s 4,s 5] = [2,4,9,14,15,14] ∧
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] =
      [0,1,0,0,1,1,1] ∧
    [backCarry q L 0,backCarry q L 1,backCarry q L 2,
      backCarry q L 3,backCarry q L 4,backCarry q L 5] = [1,0,0,1,1,1] := by
  let s := nextColumns q L
  rcases List.cons.inj hp with ⟨hq0, hp⟩
  rcases List.cons.inj hp with ⟨hq1, hp⟩
  rcases List.cons.inj hp with ⟨hq2, hp⟩
  rcases List.cons.inj hp with ⟨hq3, hp⟩
  rcases List.cons.inj hp with ⟨hq4, hp⟩
  have hq5 := (List.cons.inj hp).1
  have hql0 : carry q 0 = 0 := rfl
  have hqc0 := large_column_carries q L 0 hq (by omega) (by omega)
  change carry q 1 = 1 ∧ backCarry q L 0 = 1 at hqc0
  rcases hqc0 with ⟨hql1, hqb0⟩
  have hqc1 := small_column_carries q L 1 hq (by omega) (by omega)
  change carry q 2 = 0 ∧ backCarry q L 1 = 0 at hqc1
  rcases hqc1 with ⟨hql2, hqb1⟩
  have hqc2 := small_column_carries q L 2 hq (by omega) (by omega)
  change carry q 3 = 0 ∧ backCarry q L 2 = 0 at hqc2
  rcases hqc2 with ⟨hql3, hqb2⟩
  have hqc3 := large_column_carries q L 3 hq (by omega) (by omega)
  change carry q 4 = 1 ∧ backCarry q L 3 = 1 at hqc3
  rcases hqc3 with ⟨hql4, hqb3⟩
  have hqc4 := large_column_carries q L 4 hq (by omega) (by omega)
  change carry q 5 = 1 ∧ backCarry q L 4 = 1 at hqc4
  rcases hqc4 with ⟨hql5, hqb4⟩
  have hqc5 := large_column_carries q L 5 hq (by omega) (by omega)
  change carry q 6 = 1 ∧ backCarry q L 5 = 1 at hqc5
  rcases hqc5 with ⟨hql6, hqb5⟩
  have hqg : carry q L = 1 :=
    OverflowNormalizationNine.outer_large_overflow q L hq (by omega)
  have hs0 : s 0 = 2 := by
    have he := next_column_overflow_outer q L (by omega) hqg
    change s 0 + 10 * carry q 1 = q 0 + 1 at he
    rw [hql1,hq0] at he
    omega
  have hs1 : s 1 = 4 := by
    have he := cascade_growth_relation q L 1 hq (by omega) (by omega) hqg
    change s 1 + 10 * (carry q 2 + backCarry q L 0) =
      q 1 + q 0 + carry q 1 + backCarry q L 1 at he
    rw [hq1,hq0,hql2,hqb0,hql1,hqb1] at he
    omega
  have hs2 : s 2 = 9 := by
    have he := cascade_growth_relation q L 2 hq (by omega) (by omega) hqg
    change s 2 + 10 * (carry q 3 + backCarry q L 1) =
      q 2 + q 1 + carry q 2 + backCarry q L 2 at he
    rw [hq2,hq1,hql3,hqb1,hql2,hqb2] at he
    omega
  have hs3 : s 3 = 14 := by
    have he := cascade_growth_relation q L 3 hq (by omega) (by omega) hqg
    change s 3 + 10 * (carry q 4 + backCarry q L 2) =
      q 3 + q 2 + carry q 3 + backCarry q L 3 at he
    rw [hq3,hq2,hql4,hqb2,hql3,hqb3] at he
    omega
  have hs4 : s 4 = 15 := by
    have he := cascade_growth_relation q L 4 hq (by omega) (by omega) hqg
    change s 4 + 10 * (carry q 5 + backCarry q L 3) =
      q 4 + q 3 + carry q 4 + backCarry q L 4 at he
    rw [hq4,hq3,hql5,hqb3,hql4,hqb4] at he
    omega
  have hs5 : s 5 = 14 := by
    have he := cascade_growth_relation q L 5 hq (by omega) (by omega) hqg
    change s 5 + 10 * (carry q 6 + backCarry q L 4) =
      q 5 + q 4 + carry q 5 + backCarry q L 5 at he
    rw [hq5,hq4,hql6,hqb4,hql5,hqb5] at he
    omega
  have hwq : nextWidth q L = L+1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hs : Admissible (L+1) s := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hwq] at he
    exact he
  have hsng : carry s (L+1) = 0 :=
    NormalizationBridge.outer_small_no_overflow s (L+1) hs (by omega)
  exact ⟨hqg,hwq,hs,hsng,by rw [hs0,hs1,hs2,hs3,hs4,hs5],
    by rw [hql0,hql1,hql2,hql3,hql4,hql5,hql6],
    by rw [hqb0,hqb1,hqb2,hqb3,hqb4,hqb5]⟩

private theorem cascade_second_nongrowth
    (s : Nat → Nat) (N : Nat) (hs : Admissible N s) (hN : 7 ≤ N)
    (hp : [s 0,s 1,s 2,s 3,s 4,s 5] = [2,4,9,14,15,14]) :
    let t := nextColumns s N
    carry s N = 0 ∧ nextWidth s N = N ∧ Admissible N t ∧ carry t N = 0 ∧
    [t 0,t 1,t 2,t 3,t 4,t 5] = [4,9,9,9,12,9+backCarry s N 6] ∧
    [carry s 0,carry s 1,carry s 2,carry s 3,carry s 4,carry s 5,carry s 6] =
      [0,0,0,0,1,1,1] ∧
    [backCarry s N 0,backCarry s N 1,backCarry s N 2,
      backCarry s N 3,backCarry s N 4,backCarry s N 5] = [0,0,1,1,1,1] := by
  let t := nextColumns s N
  rcases List.cons.inj hp with ⟨hs0, hp⟩
  rcases List.cons.inj hp with ⟨hs1, hp⟩
  rcases List.cons.inj hp with ⟨hs2, hp⟩
  rcases List.cons.inj hp with ⟨hs3, hp⟩
  rcases List.cons.inj hp with ⟨hs4, hp⟩
  have hs5 := (List.cons.inj hp).1
  have hsl0 : carry s 0 = 0 := rfl
  have hsc0 := small_column_carries s N 0 hs (by omega) (by omega)
  change carry s 1 = 0 ∧ backCarry s N 0 = 0 at hsc0
  rcases hsc0 with ⟨hsl1, hsb0⟩
  have hsc1 := small_column_carries s N 1 hs (by omega) (by omega)
  change carry s 2 = 0 ∧ backCarry s N 1 = 0 at hsc1
  rcases hsc1 with ⟨hsl2, hsb1⟩
  have hsc3 := large_column_carries s N 3 hs (by omega) (by omega)
  change carry s 4 = 1 ∧ backCarry s N 3 = 1 at hsc3
  rcases hsc3 with ⟨hsl4, hsb3⟩
  have hsc4 := large_column_carries s N 4 hs (by omega) (by omega)
  change carry s 5 = 1 ∧ backCarry s N 4 = 1 at hsc4
  rcases hsc4 with ⟨hsl5, hsb4⟩
  have hsc5 := large_column_carries s N 5 hs (by omega) (by omega)
  change carry s 6 = 1 ∧ backCarry s N 5 = 1 at hsc5
  rcases hsc5 with ⟨hsl6, hsb5⟩
  have hsl3 : carry s 3 = 0 := by
    have he := low_bounds s 2
    change 10 * carry s 3 ≤ s 2 + carry s 2 ∧
      s 2 + carry s 2 ≤ 10 * carry s 3 + 9 at he
    rw [hs2,hsl2] at he
    omega
  have hsb2 : backCarry s N 2 = 1 := by
    have he := back_bounds s N 2 hs (by omega)
    change 10 * backCarry s N 2 ≤ s 2 + backCarry s N 3 ∧
      s 2 + backCarry s N 3 ≤ 10 * backCarry s N 2 + 9 at he
    rw [hs2,hsb3] at he
    omega
  have hsng : carry s N = 0 :=
    NormalizationBridge.outer_small_no_overflow s N hs (by omega)
  have ht0 : t 0 = 4 := by
    have he := ng_relation s N 0 hs (by omega) hsng
    change t 0 + 10 * (carry s 1 + backCarry s N 0) =
      2 * s 0 + carry s 0 + backCarry s N 1 at he
    rw [hs0,hsl1,hsb0,hsl0,hsb1] at he
    omega
  have ht1 : t 1 = 9 := by
    have he := ng_relation s N 1 hs (by omega) hsng
    change t 1 + 10 * (carry s 2 + backCarry s N 1) =
      2 * s 1 + carry s 1 + backCarry s N 2 at he
    rw [hs1,hsl2,hsb1,hsl1,hsb2] at he
    omega
  have ht2 : t 2 = 9 := by
    have he := ng_relation s N 2 hs (by omega) hsng
    change t 2 + 10 * (carry s 3 + backCarry s N 2) =
      2 * s 2 + carry s 2 + backCarry s N 3 at he
    rw [hs2,hsl3,hsb2,hsl2,hsb3] at he
    omega
  have ht3 : t 3 = 9 := by
    have he := ng_relation s N 3 hs (by omega) hsng
    change t 3 + 10 * (carry s 4 + backCarry s N 3) =
      2 * s 3 + carry s 3 + backCarry s N 4 at he
    rw [hs3,hsl4,hsb3,hsl3,hsb4] at he
    omega
  have ht4 : t 4 = 12 := by
    have he := ng_relation s N 4 hs (by omega) hsng
    change t 4 + 10 * (carry s 5 + backCarry s N 4) =
      2 * s 4 + carry s 4 + backCarry s N 5 at he
    rw [hs4,hsl5,hsb4,hsl4,hsb5] at he
    omega
  have ht5 : t 5 = 9 + backCarry s N 6 := by
    have he := ng_relation s N 5 hs (by omega) hsng
    change t 5 + 10 * (carry s 6 + backCarry s N 5) =
      2 * s 5 + carry s 5 + backCarry s N 6 at he
    rw [hs5,hsl6,hsb5,hsl5] at he
    omega
  have hws : nextWidth s N = N := by
    unfold nextWidth
    exact if_pos hsng
  have ht : Admissible N t := by
    have he := NormalizationBridge.admissible_next s N hs
    rw [hws] at he
    exact he
  have htng : carry t N = 0 :=
    NormalizationBridge.outer_small_no_overflow t N ht (by omega)
  exact ⟨hsng,hws,ht,htng,by rw [ht0,ht1,ht2,ht3,ht4,ht5],
    by rw [hsl0,hsl1,hsl2,hsl3,hsl4,hsl5,hsl6],
    by rw [hsb0,hsb1,hsb2,hsb3,hsb4,hsb5]⟩

private theorem cascade_third_nongrowth
    (t : Nat → Nat) (N beta : Nat) (ht : Admissible N t) (hN : 7 ≤ N)
    (hBeta : beta ≤ 1)
    (hp : [t 0,t 1,t 2,t 3,t 4,t 5] = [4,9,9,9,12,9+beta]) :
    let w := nextColumns t N
    let gamma := backCarry t N 5
    carry t N = 0 ∧ nextWidth t N = N ∧ Admissible N w ∧
    carry w N = 0 ∧ nextWidth w N = N ∧
    [w 0,w 1,w 2,w 3,w 4] = [9,9,9,9,4+gamma] ∧
    [carry t 0,carry t 1,carry t 2,carry t 3,carry t 4,carry t 5,carry t 6] =
      [0,0,0,0,0,1,1] ∧
    [backCarry t N 0,backCarry t N 1,backCarry t N 2,
      backCarry t N 3,backCarry t N 4,backCarry t N 5] = [0,1,1,1,1,gamma] ∧
    [carry w 0,carry w 1,carry w 2,carry w 3,carry w 4,carry w 5] =
      [0,0,0,0,0,0] ∧
    [backCarry w N 0,backCarry w N 1,backCarry w N 2,
      backCarry w N 3,backCarry w N 4] = [0,0,0,0,0] ∧
    gamma ≤ 1 ∧ beta ≤ gamma ∧
    (beta=0 → gamma=backCarry t N 6) ∧ (beta=1 → gamma=1) := by
  let w := nextColumns t N
  rcases List.cons.inj hp with ⟨ht0, hp⟩
  rcases List.cons.inj hp with ⟨ht1, hp⟩
  rcases List.cons.inj hp with ⟨ht2, hp⟩
  rcases List.cons.inj hp with ⟨ht3, hp⟩
  rcases List.cons.inj hp with ⟨ht4, hp⟩
  have ht5 := (List.cons.inj hp).1
  have htl0 : carry t 0 = 0 := rfl
  have htc0 := small_column_carries t N 0 ht (by omega) (by omega)
  change carry t 1 = 0 ∧ backCarry t N 0 = 0 at htc0
  rcases htc0 with ⟨htl1, htb0⟩
  have htc4 := large_column_carries t N 4 ht (by omega) (by omega)
  change carry t 5 = 1 ∧ backCarry t N 4 = 1 at htc4
  rcases htc4 with ⟨htl5, htb4⟩
  have htl2 : carry t 2 = 0 := by
    have he := low_bounds t 1
    change 10 * carry t 2 ≤ t 1 + carry t 1 ∧
      t 1 + carry t 1 ≤ 10 * carry t 2 + 9 at he
    rw [ht1,htl1] at he
    omega
  have htl3 : carry t 3 = 0 := by
    have he := low_bounds t 2
    change 10 * carry t 3 ≤ t 2 + carry t 2 ∧
      t 2 + carry t 2 ≤ 10 * carry t 3 + 9 at he
    rw [ht2,htl2] at he
    omega
  have htl4 : carry t 4 = 0 := by
    have he := low_bounds t 3
    change 10 * carry t 4 ≤ t 3 + carry t 3 ∧
      t 3 + carry t 3 ≤ 10 * carry t 4 + 9 at he
    rw [ht3,htl3] at he
    omega
  have htb3 : backCarry t N 3 = 1 := by
    have he := back_bounds t N 3 ht (by omega)
    change 10 * backCarry t N 3 ≤ t 3 + backCarry t N 4 ∧
      t 3 + backCarry t N 4 ≤ 10 * backCarry t N 3 + 9 at he
    rw [ht3,htb4] at he
    omega
  have htb2 : backCarry t N 2 = 1 := by
    have he := back_bounds t N 2 ht (by omega)
    change 10 * backCarry t N 2 ≤ t 2 + backCarry t N 3 ∧
      t 2 + backCarry t N 3 ≤ 10 * backCarry t N 2 + 9 at he
    rw [ht2,htb3] at he
    omega
  have htb1 : backCarry t N 1 = 1 := by
    have he := back_bounds t N 1 ht (by omega)
    change 10 * backCarry t N 1 ≤ t 1 + backCarry t N 2 ∧
      t 1 + backCarry t N 2 ≤ 10 * backCarry t N 1 + 9 at he
    rw [ht1,htb2] at he
    omega
  have htl6 : carry t 6 = 1 := by
    have he := low_bounds t 5
    change 10 * carry t 6 ≤ t 5 + carry t 5 ∧
      t 5 + carry t 5 ≤ 10 * carry t 6 + 9 at he
    rw [ht5,htl5] at he
    omega
  have hGamma : backCarry t N 5 ≤ 1 := back_bit t N 5 ht
  have hInner : backCarry t N 6 ≤ 1 := back_bit t N 6 ht
  have hBackFive := back_bounds t N 5 ht (by omega)
  change 10 * backCarry t N 5 ≤ t 5 + backCarry t N 6 ∧
    t 5 + backCarry t N 6 ≤ 10 * backCarry t N 5 + 9 at hBackFive
  rw [ht5] at hBackFive
  have hBetaGamma : beta ≤ backCarry t N 5 := by omega
  have hGammaZero : beta=0 → backCarry t N 5=backCarry t N 6 := by
    intro hZero
    omega
  have hGammaOne : beta=1 → backCarry t N 5=1 := by
    intro hOne
    omega
  have htng : carry t N = 0 :=
    NormalizationBridge.outer_small_no_overflow t N ht (by omega)
  have hw0 : w 0 = 9 := by
    have he := ng_relation t N 0 ht (by omega) htng
    change w 0 + 10 * (carry t 1 + backCarry t N 0) =
      2 * t 0 + carry t 0 + backCarry t N 1 at he
    rw [ht0,htl1,htb0,htl0,htb1] at he
    omega
  have hw1 : w 1 = 9 := by
    have he := ng_relation t N 1 ht (by omega) htng
    change w 1 + 10 * (carry t 2 + backCarry t N 1) =
      2 * t 1 + carry t 1 + backCarry t N 2 at he
    rw [ht1,htl2,htb1,htl1,htb2] at he
    omega
  have hw2 : w 2 = 9 := by
    have he := ng_relation t N 2 ht (by omega) htng
    change w 2 + 10 * (carry t 3 + backCarry t N 2) =
      2 * t 2 + carry t 2 + backCarry t N 3 at he
    rw [ht2,htl3,htb2,htl2,htb3] at he
    omega
  have hw3 : w 3 = 9 := by
    have he := ng_relation t N 3 ht (by omega) htng
    change w 3 + 10 * (carry t 4 + backCarry t N 3) =
      2 * t 3 + carry t 3 + backCarry t N 4 at he
    rw [ht3,htl4,htb3,htl3,htb4] at he
    omega
  have hw4 : w 4 = 4 + backCarry t N 5 := by
    have he := ng_relation t N 4 ht (by omega) htng
    change w 4 + 10 * (carry t 5 + backCarry t N 4) =
      2 * t 4 + carry t 4 + backCarry t N 5 at he
    rw [ht4,htl5,htb4,htl4] at he
    omega
  have hwt : nextWidth t N = N := by
    unfold nextWidth
    exact if_pos htng
  have hw : Admissible N w := by
    have he := NormalizationBridge.admissible_next t N ht
    rw [hwt] at he
    exact he
  have hwl0 : carry w 0 = 0 := rfl
  have hwc4 := small_column_carries w N 4 hw (by omega) (by omega)
  change carry w 5 = 0 ∧ backCarry w N 4 = 0 at hwc4
  rcases hwc4 with ⟨hwl5, hwb4⟩
  have hwl1 : carry w 1 = 0 := by
    have he := low_bounds w 0
    change 10 * carry w 1 ≤ w 0 + carry w 0 ∧
      w 0 + carry w 0 ≤ 10 * carry w 1 + 9 at he
    rw [hw0,hwl0] at he
    omega
  have hwl2 : carry w 2 = 0 := by
    have he := low_bounds w 1
    change 10 * carry w 2 ≤ w 1 + carry w 1 ∧
      w 1 + carry w 1 ≤ 10 * carry w 2 + 9 at he
    rw [hw1,hwl1] at he
    omega
  have hwl3 : carry w 3 = 0 := by
    have he := low_bounds w 2
    change 10 * carry w 3 ≤ w 2 + carry w 2 ∧
      w 2 + carry w 2 ≤ 10 * carry w 3 + 9 at he
    rw [hw2,hwl2] at he
    omega
  have hwl4 : carry w 4 = 0 := by
    have he := low_bounds w 3
    change 10 * carry w 4 ≤ w 3 + carry w 3 ∧
      w 3 + carry w 3 ≤ 10 * carry w 4 + 9 at he
    rw [hw3,hwl3] at he
    omega
  have hwb3 : backCarry w N 3 = 0 := by
    have he := back_bounds w N 3 hw (by omega)
    change 10 * backCarry w N 3 ≤ w 3 + backCarry w N 4 ∧
      w 3 + backCarry w N 4 ≤ 10 * backCarry w N 3 + 9 at he
    rw [hw3,hwb4] at he
    omega
  have hwb2 : backCarry w N 2 = 0 := by
    have he := back_bounds w N 2 hw (by omega)
    change 10 * backCarry w N 2 ≤ w 2 + backCarry w N 3 ∧
      w 2 + backCarry w N 3 ≤ 10 * backCarry w N 2 + 9 at he
    rw [hw2,hwb3] at he
    omega
  have hwb1 : backCarry w N 1 = 0 := by
    have he := back_bounds w N 1 hw (by omega)
    change 10 * backCarry w N 1 ≤ w 1 + backCarry w N 2 ∧
      w 1 + backCarry w N 2 ≤ 10 * backCarry w N 1 + 9 at he
    rw [hw1,hwb2] at he
    omega
  have hwb0 : backCarry w N 0 = 0 := by
    have he := back_bounds w N 0 hw (by omega)
    change 10 * backCarry w N 0 ≤ w 0 + backCarry w N 1 ∧
      w 0 + backCarry w N 1 ≤ 10 * backCarry w N 0 + 9 at he
    rw [hw0,hwb1] at he
    omega
  have hwng : carry w N = 0 := by
    change carry w N = 0 at hwb0
    exact hwb0
  have hww : nextWidth w N = N := by
    unfold nextWidth
    exact if_pos hwng
  exact ⟨htng,hwt,hw,hwng,hww,by rw [hw0,hw1,hw2,hw3,hw4],
    by rw [htl0,htl1,htl2,htl3,htl4,htl5,htl6],
    by rw [htb0,htb1,htb2,htb3,htb4],
    by rw [hwl0,hwl1,hwl2,hwl3,hwl4,hwl5],
    by rw [hwb0,hwb1,hwb2,hwb3,hwb4],
    hGamma,hBetaGamma,hGammaZero,hGammaOne⟩

def QForwardCascadeFrame (q : Nat → Nat) (L : Nat) : Prop :=
  let N := L+1
  let s := nextColumns q L
  let t := nextColumns s N
  let w := nextColumns t N
  let beta := backCarry s N 6
  let gamma := backCarry t N 5
  carry q L = 1 ∧ nextWidth q L = N ∧
  Admissible N s ∧ carry s N = 0 ∧ nextWidth s N = N ∧
  Admissible N t ∧ carry t N = 0 ∧ nextWidth t N = N ∧
  Admissible N w ∧ carry w N = 0 ∧ nextWidth w N = N ∧
  [s 0,s 1,s 2,s 3,s 4,s 5] = [2,4,9,14,15,14] ∧
  [t 0,t 1,t 2,t 3,t 4,t 5] = [4,9,9,9,12,9+beta] ∧
  [w 0,w 1,w 2,w 3,w 4] = [9,9,9,9,4+gamma] ∧
  [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] =
    [0,1,0,0,1,1,1] ∧
  [backCarry q L 0,backCarry q L 1,backCarry q L 2,
    backCarry q L 3,backCarry q L 4,backCarry q L 5] = [1,0,0,1,1,1] ∧
  [carry s 0,carry s 1,carry s 2,carry s 3,carry s 4,carry s 5,carry s 6] =
    [0,0,0,0,1,1,1] ∧
  [backCarry s N 0,backCarry s N 1,backCarry s N 2,
    backCarry s N 3,backCarry s N 4,backCarry s N 5] = [0,0,1,1,1,1] ∧
  [carry t 0,carry t 1,carry t 2,carry t 3,carry t 4,carry t 5,carry t 6] =
    [0,0,0,0,0,1,1] ∧
  [backCarry t N 0,backCarry t N 1,backCarry t N 2,
    backCarry t N 3,backCarry t N 4,backCarry t N 5] = [0,1,1,1,1,gamma] ∧
  [carry w 0,carry w 1,carry w 2,carry w 3,carry w 4,carry w 5] =
    [0,0,0,0,0,0] ∧
  [backCarry w N 0,backCarry w N 1,backCarry w N 2,
    backCarry w N 3,backCarry w N 4] = [0,0,0,0,0] ∧
  beta ≤ 1 ∧ gamma ≤ 1 ∧ beta ≤ gamma ∧
  (beta=0 → gamma=backCarry t N 6) ∧ (beta=1 → gamma=1)

theorem physical_q1127161715_forward_cascade
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6 ≤ L)
    (hPrefix : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15]) :
    QForwardCascadeFrame q L := by
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  obtain ⟨hqg,hwq,hs,hsng,hSP,hQL,hQB⟩ :=
    cascade_first_growth q L hq hL hPrefix
  obtain ⟨_hsng,hws,ht,htng,hTP,hSL,hSB⟩ :=
    cascade_second_nongrowth s (L+1) hs (by omega) hSP
  have hBeta : backCarry s (L+1) 6 ≤ 1 := back_bit s (L+1) 6 hs
  obtain ⟨_htng,hwt,hw,hwng,hww,hWP,hTL,hTB,hWL,hWB,
      hGamma,hBetaGamma,hGammaZero,hGammaOne⟩ :=
    cascade_third_nongrowth t (L+1) (backCarry s (L+1) 6) ht (by omega) hBeta hTP
  exact ⟨hqg,hwq,hs,hsng,hws,ht,htng,hwt,hw,hwng,hww,
    hSP,hTP,hWP,hQL,hQB,hSL,hSB,hTL,hTB,hWL,hWB,
    hBeta,hGamma,hBetaGamma,hGammaZero,hGammaOne⟩

theorem actual196_current_eight_forward_cascade
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (Lychrel196.orbit 196 t) d L) (hL : 8 ≤ L)
    (hPrefix : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,
      columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7] =
      [1,7,15,11,6,14,9,1]) :
    let D := columnSum d L
    let U := nextColumns D L
    let R := nextColumns U L
    let Q := nextColumns R L
    ∃ u r q,
      (Canonical (Lychrel196.orbit 196 (t+1)) u L ∧
      Canonical (Lychrel196.orbit 196 (t+2)) r L ∧
      Canonical (Lychrel196.orbit 196 (t+3)) q L ∧
      carry D L = 0 ∧ carry (columnSum u L) L = 0 ∧
      carry (columnSum r L) L = 0 ∧ carry (columnSum q L) L = 1 ∧
      [columnSum u L 0,columnSum u L 1,columnSum u L 2,columnSum u L 3,
        columnSum u L 4,columnSum u L 5,columnSum u L 6] = [2,15,11,3,14,8,9] ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2,columnSum r L 3,
        columnSum r L 4,columnSum r L 5,columnSum r L 6] = [5,11,3,8,8,17,18] ∧
      [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3,
        columnSum q L 4,columnSum q L 5] = [11,2,7,16,17,15] ∧
      (∀ i, i < L → columnSum u L i = U i) ∧
      (∀ i, i < L → columnSum r L i = R i) ∧
      (∀ i, i < L → columnSum q L i = Q i)) ∧
      QForwardCascadeFrame (columnSum q L) L ∧
      (let N := L+1
       let S := nextColumns (columnSum q L) L
       let T := nextColumns S N
       let W := nextColumns T N
       ∃ s a w,
         Canonical (Lychrel196.orbit 196 (t+4)) s N ∧
         Canonical (Lychrel196.orbit 196 (t+5)) a N ∧
         Canonical (Lychrel196.orbit 196 (t+6)) w N ∧
         carry (columnSum s N) N = 0 ∧
         carry (columnSum a N) N = 0 ∧
         carry (columnSum w N) N = 0 ∧
         (∀ i, i < N → columnSum s N i = S i) ∧
         (∀ i, i < N → columnSum a N i = T i) ∧
         (∀ i, i < N → columnSum w N i = W i)) := by
  obtain ⟨u,r,q,hParent⟩ := actual196_current_eight_third_prefix t d L hd hL hPrefix
  have hParentKeep := hParent
  obtain ⟨_hu,_hr,hq,_hDng,_hUng,_hRng,_hQg,_hUP,_hRP,hQP,_hUrep,_hRrep,_hQrep⟩ := hParent
  let N := L+1
  let Q0 := columnSum q L
  let S := nextColumns Q0 L
  let T := nextColumns S N
  let W := nextColumns T N
  have hQadm : Admissible L Q0 :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 (t+3)) q L hq
  have hFrame := physical_q1127161715_forward_cascade Q0 L hQadm (by omega) hQP
  have hFrameKeep := hFrame
  obtain ⟨_hQg,hwQ,_hS,hSng,hwS,_hT,hTng,hwT,_hW,hWng,_hwW,_hRest⟩ := hFrame
  change nextWidth Q0 L = N at hwQ
  change nextWidth S N = N at hwS
  change nextWidth T N = N at hwT
  change carry S N = 0 at hSng
  change carry T N = 0 at hTng
  change carry W N = 0 at hWng
  obtain ⟨s,hs,hSrep⟩ := representation_next
    (Lychrel196.orbit 196 (t+3)) q Q0 L hq (fun _ _ => rfl)
  rw [hwQ] at hs hSrep
  change Canonical (Lychrel196.orbit 196 (t+4)) s N at hs
  change ∀ i, i < N → columnSum s N i = S i at hSrep
  obtain ⟨a,ha,hTrep⟩ := representation_next
    (Lychrel196.orbit 196 (t+4)) s S N hs hSrep
  rw [hwS] at ha hTrep
  change Canonical (Lychrel196.orbit 196 (t+5)) a N at ha
  change ∀ i, i < N → columnSum a N i = T i at hTrep
  obtain ⟨w,hw,hWrep⟩ := representation_next
    (Lychrel196.orbit 196 (t+5)) a T N ha hTrep
  rw [hwT] at hw hWrep
  change Canonical (Lychrel196.orbit 196 (t+6)) w N at hw
  change ∀ i, i < N → columnSum w N i = W i at hWrep
  have hScarry : carry (columnSum s N) N = 0 :=
    (carry_congr_upto (columnSum s N) S N hSrep N (Nat.le_refl N)).trans hSng
  have hTcarry : carry (columnSum a N) N = 0 :=
    (carry_congr_upto (columnSum a N) T N hTrep N (Nat.le_refl N)).trans hTng
  have hWcarry : carry (columnSum w N) N = 0 :=
    (carry_congr_upto (columnSum w N) W N hWrep N (Nat.le_refl N)).trans hWng
  exact ⟨u,r,q,hParentKeep,hFrameKeep,s,a,w,hs,ha,hw,
    hScarry,hTcarry,hWcarry,hSrep,hTrep,hWrep⟩

#print axioms physical_current_eight_third_prefix
#print axioms actual196_current_eight_third_prefix
#print axioms physical_q1127161715_forward_cascade
#print axioms actual196_current_eight_forward_cascade
end P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix
