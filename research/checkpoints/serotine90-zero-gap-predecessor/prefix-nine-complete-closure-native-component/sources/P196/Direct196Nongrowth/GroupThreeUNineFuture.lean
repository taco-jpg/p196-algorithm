import P196.Foundations.LychrelDigitSums

/-!
Arbitrary admissible U with nine fixed outer columns. The reflected carry at9 remains arbitrary. Scalar relations yield SAME Q prefix7 and next-column6=13. Source only; native elaboration pending. The second endpoint weakens the ninth coefficient12 to the full interval10..13 while retaining the original endpoint literally.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GroupThreeUNineFuture

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem back_high (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hHigh : 10 ≤ q i) :
    backCarry q L i = 1 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have hb := back_bit q L i ha
  have ho := output_bounded q (L - 1 - i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem back_small (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hSmall : q i ≤ 8) :
    backCarry q L i = 0 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have hb := back_bit q L (i + 1) ha
  omega

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

theorem u_nine_prefix_forces_thirteen
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 9 ≤ L)
    (hp : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8] = [2, 15, 11, 3, 14, 8, 6, 9, 12]) :
    let r := nextColumns u L
    let q := nextColumns r L
    carry u L = 0 ∧ nextWidth u L = L ∧ Admissible L r ∧
    carry r L = 0 ∧ nextWidth r L = L ∧ Admissible L q ∧
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 15, 7] ∧ nextColumns q L 6 = 13 := by
  let r := nextColumns u L
  let q := nextColumns r L
  have hu0 : u 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hu1 : u 1 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hu2 : u 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hu3 : u 3 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hu4 : u 4 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hu5 : u 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hu6 : u 6 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hu7 : u 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hu8 : u 8 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hul0 : carry u 0 = 0 := rfl
  have hul1 : carry u 1 = 0 := by
    change (u 0 + carry u 0) / 10 = 0
    rw [hu0, hul0]
  have hul2 : carry u 2 = 1 := by
    change (u 1 + carry u 1) / 10 = 1
    rw [hu1, hul1]
  have hul3 : carry u 3 = 1 := by
    change (u 2 + carry u 2) / 10 = 1
    rw [hu2, hul2]
  have hul4 : carry u 4 = 0 := by
    change (u 3 + carry u 3) / 10 = 0
    rw [hu3, hul3]
  have hul5 : carry u 5 = 1 := by
    change (u 4 + carry u 4) / 10 = 1
    rw [hu4, hul4]
  have hul6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    rw [hu5, hul5]
  have hul7 : carry u 7 = 0 := by
    change (u 6 + carry u 6) / 10 = 0
    rw [hu6, hul6]
  have hul8 : carry u 8 = 0 := by
    change (u 7 + carry u 7) / 10 = 0
    rw [hu7, hul7]
  have hul9 : carry u 9 = 1 := by
    change (u 8 + carry u 8) / 10 = 1
    rw [hu8, hul8]
  have hub8 : backCarry u L 8 = 1 :=
    back_high u L 8 hu (by omega) (by omega)
  have hub7 : backCarry u L 7 = 1 := by
    have he := back_step u L 7 hu (by omega)
    rw [hu7, hub8] at he
    exact he
  have hub6 : backCarry u L 6 = 0 := by
    have he := back_step u L 6 hu (by omega)
    rw [hu6, hub7] at he
    exact he
  have hub5 : backCarry u L 5 = 0 := by
    have he := back_step u L 5 hu (by omega)
    rw [hu5, hub6] at he
    exact he
  have hub4 : backCarry u L 4 = 1 := by
    have he := back_step u L 4 hu (by omega)
    rw [hu4, hub5] at he
    exact he
  have hub3 : backCarry u L 3 = 0 := by
    have he := back_step u L 3 hu (by omega)
    rw [hu3, hub4] at he
    exact he
  have hub2 : backCarry u L 2 = 1 := by
    have he := back_step u L 2 hu (by omega)
    rw [hu2, hub3] at he
    exact he
  have hub1 : backCarry u L 1 = 1 := by
    have he := back_step u L 1 hu (by omega)
    rw [hu1, hub2] at he
    exact he
  have hub0 : backCarry u L 0 = 0 := by
    have he := back_step u L 0 hu (by omega)
    rw [hu0, hub1] at he
    exact he
  have hung : carry u L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hub0
  have hwu : nextWidth u L = L := by
    unfold nextWidth
    exact if_pos hung
  have hr : Admissible L r := by
    have he := NormalizationBridge.admissible_next u L hu
    rw [hwu] at he
    exact he
  have hr0 : r 0 = 5 := by
    have he := nongrowing_balance u L 0 hu (by omega) hung
    change r 0 + 10 * (carry u 1 + backCarry u L 0) =
      2 * u 0 + carry u 0 + backCarry u L 1 at he
    rw [hu0, hul1, hub0, hul0, hub1] at he
    omega
  have hr1 : r 1 = 11 := by
    have he := nongrowing_balance u L 1 hu (by omega) hung
    change r 1 + 10 * (carry u 2 + backCarry u L 1) =
      2 * u 1 + carry u 1 + backCarry u L 2 at he
    rw [hu1, hul2, hub1, hul1, hub2] at he
    omega
  have hr2 : r 2 = 3 := by
    have he := nongrowing_balance u L 2 hu (by omega) hung
    change r 2 + 10 * (carry u 3 + backCarry u L 2) =
      2 * u 2 + carry u 2 + backCarry u L 3 at he
    rw [hu2, hul3, hub2, hul2, hub3] at he
    omega
  have hr3 : r 3 = 8 := by
    have he := nongrowing_balance u L 3 hu (by omega) hung
    change r 3 + 10 * (carry u 4 + backCarry u L 3) =
      2 * u 3 + carry u 3 + backCarry u L 4 at he
    rw [hu3, hul4, hub3, hul3, hub4] at he
    omega
  have hr4 : r 4 = 8 := by
    have he := nongrowing_balance u L 4 hu (by omega) hung
    change r 4 + 10 * (carry u 5 + backCarry u L 4) =
      2 * u 4 + carry u 4 + backCarry u L 5 at he
    rw [hu4, hul5, hub4, hul4, hub5] at he
    omega
  have hr5 : r 5 = 17 := by
    have he := nongrowing_balance u L 5 hu (by omega) hung
    change r 5 + 10 * (carry u 6 + backCarry u L 5) =
      2 * u 5 + carry u 5 + backCarry u L 6 at he
    rw [hu5, hul6, hub5, hul5, hub6] at he
    omega
  have hr6 : r 6 = 13 := by
    have he := nongrowing_balance u L 6 hu (by omega) hung
    change r 6 + 10 * (carry u 7 + backCarry u L 6) =
      2 * u 6 + carry u 6 + backCarry u L 7 at he
    rw [hu6, hul7, hub6, hul6, hub7] at he
    omega
  have hr7 : r 7 = 9 := by
    have he := nongrowing_balance u L 7 hu (by omega) hung
    change r 7 + 10 * (carry u 8 + backCarry u L 7) =
      2 * u 7 + carry u 7 + backCarry u L 8 at he
    rw [hu7, hul8, hub7, hul7, hub8] at he
    omega
  have hr8 : r 8 = 4 + backCarry u L 9 := by
    have he := nongrowing_balance u L 8 hu (by omega) hung
    change r 8 + 10 * (carry u 9 + backCarry u L 8) =
      2 * u 8 + carry u 8 + backCarry u L 9 at he
    rw [hu8, hul9, hub8, hul8] at he
    omega
  have hub9 := back_bit u L 9 hu
  have hr8Small : r 8 ≤ 8 := by omega
  have hrb8 : backCarry r L 8 = 0 :=
    back_small r L 8 hr (by omega) hr8Small
  have hrl0 : carry r 0 = 0 := rfl
  have hrl1 : carry r 1 = 0 := by
    change (r 0 + carry r 0) / 10 = 0
    rw [hr0, hrl0]
  have hrl2 : carry r 2 = 1 := by
    change (r 1 + carry r 1) / 10 = 1
    rw [hr1, hrl1]
  have hrl3 : carry r 3 = 0 := by
    change (r 2 + carry r 2) / 10 = 0
    rw [hr2, hrl2]
  have hrl4 : carry r 4 = 0 := by
    change (r 3 + carry r 3) / 10 = 0
    rw [hr3, hrl3]
  have hrl5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    rw [hr4, hrl4]
  have hrl6 : carry r 6 = 1 := by
    change (r 5 + carry r 5) / 10 = 1
    rw [hr5, hrl5]
  have hrl7 : carry r 7 = 1 := by
    change (r 6 + carry r 6) / 10 = 1
    rw [hr6, hrl6]
  have hrl8 : carry r 8 = 1 := by
    change (r 7 + carry r 7) / 10 = 1
    rw [hr7, hrl7]
  have hrb7 : backCarry r L 7 = 0 := by
    have he := back_step r L 7 hr (by omega)
    rw [hr7, hrb8] at he
    exact he
  have hrb6 : backCarry r L 6 = 1 := by
    have he := back_step r L 6 hr (by omega)
    rw [hr6, hrb7] at he
    exact he
  have hrb5 : backCarry r L 5 = 1 := by
    have he := back_step r L 5 hr (by omega)
    rw [hr5, hrb6] at he
    exact he
  have hrb4 : backCarry r L 4 = 0 := by
    have he := back_step r L 4 hr (by omega)
    rw [hr4, hrb5] at he
    exact he
  have hrb3 : backCarry r L 3 = 0 := by
    have he := back_step r L 3 hr (by omega)
    rw [hr3, hrb4] at he
    exact he
  have hrb2 : backCarry r L 2 = 0 := by
    have he := back_step r L 2 hr (by omega)
    rw [hr2, hrb3] at he
    exact he
  have hrb1 : backCarry r L 1 = 1 := by
    have he := back_step r L 1 hr (by omega)
    rw [hr1, hrb2] at he
    exact he
  have hrb0 : backCarry r L 0 = 0 := by
    have he := back_step r L 0 hr (by omega)
    rw [hr0, hrb1] at he
    exact he
  have hrng : carry r L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hrb0
  have hwr : nextWidth r L = L := by
    unfold nextWidth
    exact if_pos hrng
  have hq : Admissible L q := by
    have he := NormalizationBridge.admissible_next r L hr
    rw [hwr] at he
    exact he
  have hq0 : q 0 = 11 := by
    have he := nongrowing_balance r L 0 hr (by omega) hrng
    change q 0 + 10 * (carry r 1 + backCarry r L 0) =
      2 * r 0 + carry r 0 + backCarry r L 1 at he
    rw [hr0, hrl1, hrb0, hrl0, hrb1] at he
    omega
  have hq1 : q 1 = 2 := by
    have he := nongrowing_balance r L 1 hr (by omega) hrng
    change q 1 + 10 * (carry r 2 + backCarry r L 1) =
      2 * r 1 + carry r 1 + backCarry r L 2 at he
    rw [hr1, hrl2, hrb1, hrl1, hrb2] at he
    omega
  have hq2 : q 2 = 7 := by
    have he := nongrowing_balance r L 2 hr (by omega) hrng
    change q 2 + 10 * (carry r 3 + backCarry r L 2) =
      2 * r 2 + carry r 2 + backCarry r L 3 at he
    rw [hr2, hrl3, hrb2, hrl2, hrb3] at he
    omega
  have hq3 : q 3 = 16 := by
    have he := nongrowing_balance r L 3 hr (by omega) hrng
    change q 3 + 10 * (carry r 4 + backCarry r L 3) =
      2 * r 3 + carry r 3 + backCarry r L 4 at he
    rw [hr3, hrl4, hrb3, hrl3, hrb4] at he
    omega
  have hq4 : q 4 = 17 := by
    have he := nongrowing_balance r L 4 hr (by omega) hrng
    change q 4 + 10 * (carry r 5 + backCarry r L 4) =
      2 * r 4 + carry r 4 + backCarry r L 5 at he
    rw [hr4, hrl5, hrb4, hrl4, hrb5] at he
    omega
  have hq5 : q 5 = 15 := by
    have he := nongrowing_balance r L 5 hr (by omega) hrng
    change q 5 + 10 * (carry r 6 + backCarry r L 5) =
      2 * r 5 + carry r 5 + backCarry r L 6 at he
    rw [hr5, hrl6, hrb5, hrl5, hrb6] at he
    omega
  have hq6 : q 6 = 7 := by
    have he := nongrowing_balance r L 6 hr (by omega) hrng
    change q 6 + 10 * (carry r 7 + backCarry r L 6) =
      2 * r 6 + carry r 6 + backCarry r L 7 at he
    rw [hr6, hrl7, hrb6, hrl6, hrb7] at he
    omega
  have hql0 : carry q 0 = 0 := rfl
  have hql1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hql0]
  have hql2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hql1]
  have hql3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hql2]
  have hql4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hql3]
  have hql5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hql4]
  have hql6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hql5]
  have hql7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hql6]
  have hqb6 : backCarry q L 6 = 0 :=
    back_small q L 6 hq (by omega) (by omega)
  have hqb5 : backCarry q L 5 = 1 :=
    back_high q L 5 hq (by omega) (by omega)
  have hqg : carry q L = 1 :=
    OverflowNormalizationNine.outer_large_overflow q L hq (by omega)
  have hwq : nextWidth q L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hs6 : nextColumns q L 6 = 13 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hqg
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hq6, hq5, hql7, hqb5, hql6, hqb6] at he
    omega
  exact ⟨hung, hwu, hr, hrng, hwr, hq, hqg, hwq,
    by rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6], hs6⟩

theorem u_eight_prefix_bounded_ninth_forces_thirteen
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 9 ≤ L)
    (hp : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7] = [2, 15, 11, 3, 14, 8, 6, 9])
    (h8lo : 10 ≤ u 8) (h8hi : u 8 ≤ 13) :
    let r := nextColumns u L
    let q := nextColumns r L
    carry u L = 0 ∧ nextWidth u L = L ∧ Admissible L r ∧
    carry r L = 0 ∧ nextWidth r L = L ∧ Admissible L q ∧
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 15, 7] ∧ nextColumns q L 6 = 13 := by
  let r := nextColumns u L
  let q := nextColumns r L
  have hu0 : u 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hu1 : u 1 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hu2 : u 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hu3 : u 3 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hu4 : u 4 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hu5 : u 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hu6 : u 6 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hu7 : u 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hul0 : carry u 0 = 0 := rfl
  have hul1 : carry u 1 = 0 := by
    change (u 0 + carry u 0) / 10 = 0
    rw [hu0, hul0]
  have hul2 : carry u 2 = 1 := by
    change (u 1 + carry u 1) / 10 = 1
    rw [hu1, hul1]
  have hul3 : carry u 3 = 1 := by
    change (u 2 + carry u 2) / 10 = 1
    rw [hu2, hul2]
  have hul4 : carry u 4 = 0 := by
    change (u 3 + carry u 3) / 10 = 0
    rw [hu3, hul3]
  have hul5 : carry u 5 = 1 := by
    change (u 4 + carry u 4) / 10 = 1
    rw [hu4, hul4]
  have hul6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    rw [hu5, hul5]
  have hul7 : carry u 7 = 0 := by
    change (u 6 + carry u 6) / 10 = 0
    rw [hu6, hul6]
  have hul8 : carry u 8 = 0 := by
    change (u 7 + carry u 7) / 10 = 0
    rw [hu7, hul7]
  have hul9 : carry u 9 = 1 := by
    change (u 8 + carry u 8) / 10 = 1
    rw [hul8]
    omega
  have hub8 : backCarry u L 8 = 1 :=
    back_high u L 8 hu (by omega) (by omega)
  have hub7 : backCarry u L 7 = 1 := by
    have he := back_step u L 7 hu (by omega)
    rw [hu7, hub8] at he
    exact he
  have hub6 : backCarry u L 6 = 0 := by
    have he := back_step u L 6 hu (by omega)
    rw [hu6, hub7] at he
    exact he
  have hub5 : backCarry u L 5 = 0 := by
    have he := back_step u L 5 hu (by omega)
    rw [hu5, hub6] at he
    exact he
  have hub4 : backCarry u L 4 = 1 := by
    have he := back_step u L 4 hu (by omega)
    rw [hu4, hub5] at he
    exact he
  have hub3 : backCarry u L 3 = 0 := by
    have he := back_step u L 3 hu (by omega)
    rw [hu3, hub4] at he
    exact he
  have hub2 : backCarry u L 2 = 1 := by
    have he := back_step u L 2 hu (by omega)
    rw [hu2, hub3] at he
    exact he
  have hub1 : backCarry u L 1 = 1 := by
    have he := back_step u L 1 hu (by omega)
    rw [hu1, hub2] at he
    exact he
  have hub0 : backCarry u L 0 = 0 := by
    have he := back_step u L 0 hu (by omega)
    rw [hu0, hub1] at he
    exact he
  have hung : carry u L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hub0
  have hwu : nextWidth u L = L := by
    unfold nextWidth
    exact if_pos hung
  have hr : Admissible L r := by
    have he := NormalizationBridge.admissible_next u L hu
    rw [hwu] at he
    exact he
  have hr0 : r 0 = 5 := by
    have he := nongrowing_balance u L 0 hu (by omega) hung
    change r 0 + 10 * (carry u 1 + backCarry u L 0) =
      2 * u 0 + carry u 0 + backCarry u L 1 at he
    rw [hu0, hul1, hub0, hul0, hub1] at he
    omega
  have hr1 : r 1 = 11 := by
    have he := nongrowing_balance u L 1 hu (by omega) hung
    change r 1 + 10 * (carry u 2 + backCarry u L 1) =
      2 * u 1 + carry u 1 + backCarry u L 2 at he
    rw [hu1, hul2, hub1, hul1, hub2] at he
    omega
  have hr2 : r 2 = 3 := by
    have he := nongrowing_balance u L 2 hu (by omega) hung
    change r 2 + 10 * (carry u 3 + backCarry u L 2) =
      2 * u 2 + carry u 2 + backCarry u L 3 at he
    rw [hu2, hul3, hub2, hul2, hub3] at he
    omega
  have hr3 : r 3 = 8 := by
    have he := nongrowing_balance u L 3 hu (by omega) hung
    change r 3 + 10 * (carry u 4 + backCarry u L 3) =
      2 * u 3 + carry u 3 + backCarry u L 4 at he
    rw [hu3, hul4, hub3, hul3, hub4] at he
    omega
  have hr4 : r 4 = 8 := by
    have he := nongrowing_balance u L 4 hu (by omega) hung
    change r 4 + 10 * (carry u 5 + backCarry u L 4) =
      2 * u 4 + carry u 4 + backCarry u L 5 at he
    rw [hu4, hul5, hub4, hul4, hub5] at he
    omega
  have hr5 : r 5 = 17 := by
    have he := nongrowing_balance u L 5 hu (by omega) hung
    change r 5 + 10 * (carry u 6 + backCarry u L 5) =
      2 * u 5 + carry u 5 + backCarry u L 6 at he
    rw [hu5, hul6, hub5, hul5, hub6] at he
    omega
  have hr6 : r 6 = 13 := by
    have he := nongrowing_balance u L 6 hu (by omega) hung
    change r 6 + 10 * (carry u 7 + backCarry u L 6) =
      2 * u 6 + carry u 6 + backCarry u L 7 at he
    rw [hu6, hul7, hub6, hul6, hub7] at he
    omega
  have hr7 : r 7 = 9 := by
    have he := nongrowing_balance u L 7 hu (by omega) hung
    change r 7 + 10 * (carry u 8 + backCarry u L 7) =
      2 * u 7 + carry u 7 + backCarry u L 8 at he
    rw [hu7, hul8, hub7, hul7, hub8] at he
    omega
  have hr8 : r 8 + 20 = 2 * u 8 + backCarry u L 9 := by
    have he := nongrowing_balance u L 8 hu (by omega) hung
    change r 8 + 10 * (carry u 9 + backCarry u L 8) =
      2 * u 8 + carry u 8 + backCarry u L 9 at he
    rw [hul9, hub8, hul8] at he
    omega
  have hub9 := back_bit u L 9 hu
  have hr8Small : r 8 ≤ 8 := by omega
  have hrb8 : backCarry r L 8 = 0 :=
    back_small r L 8 hr (by omega) hr8Small
  have hrl0 : carry r 0 = 0 := rfl
  have hrl1 : carry r 1 = 0 := by
    change (r 0 + carry r 0) / 10 = 0
    rw [hr0, hrl0]
  have hrl2 : carry r 2 = 1 := by
    change (r 1 + carry r 1) / 10 = 1
    rw [hr1, hrl1]
  have hrl3 : carry r 3 = 0 := by
    change (r 2 + carry r 2) / 10 = 0
    rw [hr2, hrl2]
  have hrl4 : carry r 4 = 0 := by
    change (r 3 + carry r 3) / 10 = 0
    rw [hr3, hrl3]
  have hrl5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    rw [hr4, hrl4]
  have hrl6 : carry r 6 = 1 := by
    change (r 5 + carry r 5) / 10 = 1
    rw [hr5, hrl5]
  have hrl7 : carry r 7 = 1 := by
    change (r 6 + carry r 6) / 10 = 1
    rw [hr6, hrl6]
  have hrl8 : carry r 8 = 1 := by
    change (r 7 + carry r 7) / 10 = 1
    rw [hr7, hrl7]
  have hrb7 : backCarry r L 7 = 0 := by
    have he := back_step r L 7 hr (by omega)
    rw [hr7, hrb8] at he
    exact he
  have hrb6 : backCarry r L 6 = 1 := by
    have he := back_step r L 6 hr (by omega)
    rw [hr6, hrb7] at he
    exact he
  have hrb5 : backCarry r L 5 = 1 := by
    have he := back_step r L 5 hr (by omega)
    rw [hr5, hrb6] at he
    exact he
  have hrb4 : backCarry r L 4 = 0 := by
    have he := back_step r L 4 hr (by omega)
    rw [hr4, hrb5] at he
    exact he
  have hrb3 : backCarry r L 3 = 0 := by
    have he := back_step r L 3 hr (by omega)
    rw [hr3, hrb4] at he
    exact he
  have hrb2 : backCarry r L 2 = 0 := by
    have he := back_step r L 2 hr (by omega)
    rw [hr2, hrb3] at he
    exact he
  have hrb1 : backCarry r L 1 = 1 := by
    have he := back_step r L 1 hr (by omega)
    rw [hr1, hrb2] at he
    exact he
  have hrb0 : backCarry r L 0 = 0 := by
    have he := back_step r L 0 hr (by omega)
    rw [hr0, hrb1] at he
    exact he
  have hrng : carry r L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hrb0
  have hwr : nextWidth r L = L := by
    unfold nextWidth
    exact if_pos hrng
  have hq : Admissible L q := by
    have he := NormalizationBridge.admissible_next r L hr
    rw [hwr] at he
    exact he
  have hq0 : q 0 = 11 := by
    have he := nongrowing_balance r L 0 hr (by omega) hrng
    change q 0 + 10 * (carry r 1 + backCarry r L 0) =
      2 * r 0 + carry r 0 + backCarry r L 1 at he
    rw [hr0, hrl1, hrb0, hrl0, hrb1] at he
    omega
  have hq1 : q 1 = 2 := by
    have he := nongrowing_balance r L 1 hr (by omega) hrng
    change q 1 + 10 * (carry r 2 + backCarry r L 1) =
      2 * r 1 + carry r 1 + backCarry r L 2 at he
    rw [hr1, hrl2, hrb1, hrl1, hrb2] at he
    omega
  have hq2 : q 2 = 7 := by
    have he := nongrowing_balance r L 2 hr (by omega) hrng
    change q 2 + 10 * (carry r 3 + backCarry r L 2) =
      2 * r 2 + carry r 2 + backCarry r L 3 at he
    rw [hr2, hrl3, hrb2, hrl2, hrb3] at he
    omega
  have hq3 : q 3 = 16 := by
    have he := nongrowing_balance r L 3 hr (by omega) hrng
    change q 3 + 10 * (carry r 4 + backCarry r L 3) =
      2 * r 3 + carry r 3 + backCarry r L 4 at he
    rw [hr3, hrl4, hrb3, hrl3, hrb4] at he
    omega
  have hq4 : q 4 = 17 := by
    have he := nongrowing_balance r L 4 hr (by omega) hrng
    change q 4 + 10 * (carry r 5 + backCarry r L 4) =
      2 * r 4 + carry r 4 + backCarry r L 5 at he
    rw [hr4, hrl5, hrb4, hrl4, hrb5] at he
    omega
  have hq5 : q 5 = 15 := by
    have he := nongrowing_balance r L 5 hr (by omega) hrng
    change q 5 + 10 * (carry r 6 + backCarry r L 5) =
      2 * r 5 + carry r 5 + backCarry r L 6 at he
    rw [hr5, hrl6, hrb5, hrl5, hrb6] at he
    omega
  have hq6 : q 6 = 7 := by
    have he := nongrowing_balance r L 6 hr (by omega) hrng
    change q 6 + 10 * (carry r 7 + backCarry r L 6) =
      2 * r 6 + carry r 6 + backCarry r L 7 at he
    rw [hr6, hrl7, hrb6, hrl6, hrb7] at he
    omega
  have hql0 : carry q 0 = 0 := rfl
  have hql1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hql0]
  have hql2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hql1]
  have hql3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hql2]
  have hql4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hql3]
  have hql5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hql4]
  have hql6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hql5]
  have hql7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hql6]
  have hqb6 : backCarry q L 6 = 0 :=
    back_small q L 6 hq (by omega) (by omega)
  have hqb5 : backCarry q L 5 = 1 :=
    back_high q L 5 hq (by omega) (by omega)
  have hqg : carry q L = 1 :=
    OverflowNormalizationNine.outer_large_overflow q L hq (by omega)
  have hwq : nextWidth q L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hs6 : nextColumns q L 6 = 13 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hqg
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hq6, hq5, hql7, hqb5, hql6, hqb6] at he
    omega
  exact ⟨hung, hwu, hr, hrng, hwr, hq, hqg, hwq,
    by rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6], hs6⟩

#print axioms u_nine_prefix_forces_thirteen
#print axioms u_eight_prefix_bounded_ninth_forces_thirteen
end P196.Direct196Nongrowth.GroupThreeUNineFuture
