import P196.Foundations.LychrelDigitSums

/-!
Exact SAME-row nine-tail restriction for prefix[11,2,7,16,17,16,9,9,9,9].
The outer coefficient after G/NG/NG is9. If its whole row is small,
actual reflected cuts force coefficient10 into{0,1,2,4,9} with correlated
next carries. No native acceptance is claimed by this source.
-/
namespace P196.Direct196Nongrowth.Q1127161716NineTailCut
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem small_back_zero (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : q i ≤ 8) :
    carry q (L-i) = 0 := by
  have hb := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have he := back_equation q L i hq hi
  omega

private theorem large_back_one (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : 10 ≤ q i) :
    carry q (L-i) = 1 := by
  have hvhi := hq.2.2.1 i hi
  have hb := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have he := back_equation q L i hq hi
  omega

private theorem nine_back_one (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : q i = 9)
    (hb : carry q (L-(i+1)) = 1) : carry q (L-i) = 1 := by
  have he := back_equation q L i hq hi
  simpa only [hv,hb] using he

private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem nine_back_same (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hv : q i = 9) :
    carry q (L-i) = carry q (L-(i+1)) := by
  have hb := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have he := back_equation q L i hq hi
  rw [hv] at he
  by_cases hz : carry q (L-(i+1)) = 0
  · omega
  · have ho : carry q (L-(i+1)) = 1 := by omega
    omega

private theorem tail_scalar
    (v eta beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18) (_ha : a ≤ 18) (hb : b ≤ 18)
    (hqB : 0 = (v+eta)/10) (hqL : c = (v+1)/10)
    (hg : a+10*c = v+10)
    (hsB : 1 = (a+beta)/10) (hsL : d = a/10)
    (hng : b+10*(d+1) = 2*a+beta)
    (hzB : 0 = (b+gamma)/10) (hzL : e = (b+1)/10)
    (hw : r+10*e = 2*b+1+gamma) (hr : r ≤ 9) :
    (v=0 ∨ v=1 ∨ v=2 ∨ v=4 ∨ v=9) ∧
    (v=2 → beta=0 ∧ gamma=0) ∧
    (v=4 → beta=1 ∧ gamma=0) ∧
    (v=9 → eta=0 ∧ beta=1 ∧ gamma=0 ∧ a=9 ∧ b=9 ∧ r=9 ∧
      c=1 ∧ d=0 ∧ e=1) := by
  have hvle : v ≤ 9 := by omega
  by_cases hv9 : v = 9
  · have heta0 : eta = 0 := by omega
    have hc1 : c = 1 := by omega
    have ha9 : a = 9 := by omega
    have hbeta1 : beta = 1 := by omega
    have hd0 : d = 0 := by omega
    have hb9 : b = 9 := by omega
    have he1 : e = 1 := by omega
    have hgamma0 : gamma = 0 := by omega
    have hr9 : r = 9 := by omega
    refine ⟨by omega,?_,?_,?_⟩
    · intro hv2
      omega
    · intro hv4
      omega
    · intro _
      exact ⟨heta0,hbeta1,hgamma0,ha9,hb9,hr9,hc1,hd0,he1⟩
  · have hv8 : v ≤ 8 := by omega
    have hc0 : c = 0 := by omega
    have haEq : a = v+10 := by omega
    have hd1 : d = 1 := by omega
    have hbEq : b = 2*v+beta := by omega
    have hbLe : b ≤ 9 := by omega
    by_cases hb9 : b = 9
    · have hv4 : v = 4 := by omega
      have hbeta1 : beta = 1 := by omega
      have hgamma0 : gamma = 0 := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · intro hv2
        omega
      · intro _
        exact ⟨hbeta1,hgamma0⟩
      · intro h9
        exact False.elim (hv9 h9)
    · have hb8 : b ≤ 8 := by omega
      have he0 : e = 0 := by omega
      have hb4 : b ≤ 4 := by omega
      have hv2 : v ≤ 2 := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · intro h2
        constructor <;> omega
      · intro h4
        omega
      · intro h9
        exact False.elim (hv9 h9)

theorem growth_two_nongrowths_nine_tail_cut
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 11 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9] =
      [11,2,7,16,17,16,9,9,9,9]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ ((∀ i, i < L+1 → r i ≤ 9) →
      carry q (L-6) = 0 ∧ carry s (L+1-7) = 1 ∧ carry t (L+1-7) = 0 ∧
      carry q (L-10) = 0 ∧ carry s (L+1-10) = 1 ∧ carry t (L+1-10) = 0 ∧
      (q 10 = 0 ∨ q 10 = 1 ∨ q 10 = 2 ∨ q 10 = 4 ∨ q 10 = 9) ∧
      (q 10 = 2 → carry s (L+1-11) = 0 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 4 → carry s (L+1-11) = 1 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 9 → carry q (L-11) = 0 ∧ carry s (L+1-11) = 1 ∧
        carry t (L+1-11) = 0 ∧ s 10 = 9 ∧ t 10 = 9 ∧ r 10 = 9 ∧
        carry q 11 = 1 ∧ carry s 11 = 0 ∧ carry t 11 = 1)) := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hM : 12 ≤ M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  have wq : nextWidth q L = M := by simp [nextWidth,hg,M]
  have ads : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M = M := by simp [nextWidth,hs0]
  have adt : Admissible M t := by
    simpa only [ws] using NormalizationBridge.admissible_next s M ads
  have qv0 : q 0 = 11 := by
    have hx := congrArg (fun w : List Nat => w.getD 0 0) hp
    change q 0 = 11 at hx
    exact hx
  have qv1 : q 1 = 2 := by
    have hx := congrArg (fun w : List Nat => w.getD 1 0) hp
    change q 1 = 2 at hx
    exact hx
  have qv2 : q 2 = 7 := by
    have hx := congrArg (fun w : List Nat => w.getD 2 0) hp
    change q 2 = 7 at hx
    exact hx
  have qv3 : q 3 = 16 := by
    have hx := congrArg (fun w : List Nat => w.getD 3 0) hp
    change q 3 = 16 at hx
    exact hx
  have qv4 : q 4 = 17 := by
    have hx := congrArg (fun w : List Nat => w.getD 4 0) hp
    change q 4 = 17 at hx
    exact hx
  have qv5 : q 5 = 16 := by
    have hx := congrArg (fun w : List Nat => w.getD 5 0) hp
    change q 5 = 16 at hx
    exact hx
  have qv6 : q 6 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 6 0) hp
    change q 6 = 9 at hx
    exact hx
  have qv7 : q 7 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 7 0) hp
    change q 7 = 9 at hx
    exact hx
  have qv8 : q 8 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 8 0) hp
    change q 8 = 9 at hx
    exact hx
  have qv9 : q 9 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 9 0) hp
    change q 9 = 9 at hx
    exact hx
  have ql0 : carry q 0 = 0 := rfl
  have ql1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    simp [qv0,ql0]
  have ql2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    simp [qv1,ql1]
  have ql3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    simp [qv2,ql2]
  have ql4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    simp [qv3,ql3]
  have ql5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    simp [qv4,ql4]
  have ql6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    simp [qv5,ql5]
  have ql7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    simp [qv6,ql6]
  have ql8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    simp [qv7,ql7]
  have ql9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    simp [qv8,ql8]
  have ql10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    simp [qv9,ql9]
  have qb1 : carry q (L-1) = 0 :=
    small_back_zero q L 1 hq (by omega) (by rw [qv1]; decide)
  have qb2 : carry q (L-2) = 0 :=
    small_back_zero q L 2 hq (by omega) (by rw [qv2]; decide)
  have qb3 : carry q (L-3) = 1 :=
    large_back_one q L 3 hq (by omega) (by rw [qv3]; decide)
  have qb4 : carry q (L-4) = 1 :=
    large_back_one q L 4 hq (by omega) (by rw [qv4]; decide)
  have qb5 : carry q (L-5) = 1 :=
    large_back_one q L 5 hq (by omega) (by rw [qv5]; decide)
  have qb67 : carry q (L-6) = carry q (L-7) :=
    nine_back_same q L 6 hq (by omega) qv6
  have qb78 : carry q (L-7) = carry q (L-8) :=
    nine_back_same q L 7 hq (by omega) qv7
  have qb89 : carry q (L-8) = carry q (L-9) :=
    nine_back_same q L 8 hq (by omega) qv8
  have qb910 : carry q (L-9) = carry q (L-10) :=
    nine_back_same q L 9 hq (by omega) qv9
  have qb6le := carry_bounded q L hq.2.2.1 (L-6) (Nat.sub_le L 6)
  have se0 := next_column_overflow_outer q L (by omega) hg
  change s 0 + 10*carry q 1 = q 0+1 at se0
  rw [ql1,qv0] at se0
  have sv0 : s 0 = 2 := by omega
  have se1 := growth_equation q L 1 hq (by decide) (by omega) hg
  change s 1 + 10*(carry q 2+carry q (L-0)) =
    q 1+q 0+carry q 1+carry q (L-1) at se1
  simp only [Nat.sub_zero] at se1
  rw [ql2,hg,qv1,qv0,ql1,qb1] at se1
  have sv1 : s 1 = 4 := by omega
  have se2 := growth_equation q L 2 hq (by decide) (by omega) hg
  change s 2 + 10*(carry q 3+carry q (L-1)) =
    q 2+q 1+carry q 2+carry q (L-2) at se2
  rw [ql3,qb1,qv2,qv1,ql2,qb2] at se2
  have sv2 : s 2 = 9 := by omega
  have se3 := growth_equation q L 3 hq (by decide) (by omega) hg
  change s 3 + 10*(carry q 4+carry q (L-2)) =
    q 3+q 2+carry q 3+carry q (L-3) at se3
  rw [ql4,qb2,qv3,qv2,ql3,qb3] at se3
  have sv3 : s 3 = 14 := by omega
  have se4 := growth_equation q L 4 hq (by decide) (by omega) hg
  change s 4 + 10*(carry q 5+carry q (L-3)) =
    q 4+q 3+carry q 4+carry q (L-4) at se4
  rw [ql5,qb3,qv4,qv3,ql4,qb4] at se4
  have sv4 : s 4 = 15 := by omega
  have se5 := growth_equation q L 5 hq (by decide) (by omega) hg
  change s 5 + 10*(carry q 6+carry q (L-4)) =
    q 5+q 4+carry q 5+carry q (L-5) at se5
  rw [ql6,qb4,qv5,qv4,ql5,qb5] at se5
  have sv5 : s 5 = 15 := by omega
  have se6 := growth_equation q L 6 hq (by decide) (by omega) hg
  change s 6 + 10*(carry q 7+carry q (L-5)) =
    q 6+q 5+carry q 6+carry q (L-6) at se6
  rw [ql7,qb5,qv6,qv5,ql6] at se6
  have sv6Eq : s 6 = 6+carry q (L-6) := by omega
  have sv6le : s 6 ≤ 7 := by omega
  have se7 := growth_equation q L 7 hq (by decide) (by omega) hg
  change s 7 + 10*(carry q 8+carry q (L-6)) =
    q 7+q 6+carry q 7+carry q (L-7) at se7
  rw [ql8,qv7,qv6,ql7,← qb67] at se7
  have sv7Eq : s 7 + 9*carry q (L-6) = 9 := by omega
  have sv7le : s 7 ≤ 9 := by omega
  have sl0 : carry s 0 = 0 := rfl
  have sl1 : carry s 1 = 0 := by
    change (s 0 + carry s 0) / 10 = 0
    simp [sv0,sl0]
  have sl2 : carry s 2 = 0 := by
    change (s 1 + carry s 1) / 10 = 0
    simp [sv1,sl1]
  have sl3 : carry s 3 = 0 := by
    change (s 2 + carry s 2) / 10 = 0
    simp [sv2,sl2]
  have sl4 : carry s 4 = 1 := by
    change (s 3 + carry s 3) / 10 = 1
    simp [sv3,sl3]
  have sl5 : carry s 5 = 1 := by
    change (s 4 + carry s 4) / 10 = 1
    simp [sv4,sl4]
  have sl6 : carry s 6 = 1 := by
    change (s 5 + carry s 5) / 10 = 1
    simp [sv5,sl5]
  have sl7 : carry s 7 = 0 := by
    change (s 6+carry s 6)/10 = 0
    rw [sl6]
    omega
  have sl8 : carry s 8 = 0 := by
    change (s 7+carry s 7)/10 = 0
    rw [sl7]
    omega
  have sb1 : carry s (M-1) = 0 :=
    small_back_zero s M 1 ads (by omega) (by rw [sv1]; decide)
  have sb3 : carry s (M-3) = 1 :=
    large_back_one s M 3 ads (by omega) (by rw [sv3]; decide)
  have sb4 : carry s (M-4) = 1 :=
    large_back_one s M 4 ads (by omega) (by rw [sv4]; decide)
  have sb5 : carry s (M-5) = 1 :=
    large_back_one s M 5 ads (by omega) (by rw [sv5]; decide)
  have sb2 : carry s (M-2) = 1 :=
    nine_back_one s M 2 ads (by omega) sv2 sb3
  have sb6 : carry s (M-6) = 0 :=
    small_back_zero s M 6 ads (by omega) (by omega)
  have te0 := nongrowth_equation s M 0 ads (by omega) hs0
  change t 0 + 10*(carry s 1+carry s (M-0)) =
    2*s 0+carry s 0+carry s (M-1) at te0
  simp only [Nat.sub_zero] at te0
  rw [sl1,hs0,sv0,sl0,sb1] at te0
  have tv0 : t 0 = 4 := by omega
  have te1 := nongrowth_equation s M 1 ads (by omega) hs0
  change t 1 + 10*(carry s 2+carry s (M-1)) =
    2*s 1+carry s 1+carry s (M-2) at te1
  rw [sl2,sb1,sv1,sl1,sb2] at te1
  have tv1 : t 1 = 9 := by omega
  have te2 := nongrowth_equation s M 2 ads (by omega) hs0
  change t 2 + 10*(carry s 3+carry s (M-2)) =
    2*s 2+carry s 2+carry s (M-3) at te2
  rw [sl3,sb2,sv2,sl2,sb3] at te2
  have tv2 : t 2 = 9 := by omega
  have te3 := nongrowth_equation s M 3 ads (by omega) hs0
  change t 3 + 10*(carry s 4+carry s (M-3)) =
    2*s 3+carry s 3+carry s (M-4) at te3
  rw [sl4,sb3,sv3,sl3,sb4] at te3
  have tv3 : t 3 = 9 := by omega
  have te4 := nongrowth_equation s M 4 ads (by omega) hs0
  change t 4 + 10*(carry s 5+carry s (M-4)) =
    2*s 4+carry s 4+carry s (M-5) at te4
  rw [sl5,sb4,sv4,sl4,sb5] at te4
  have tv4 : t 4 = 12 := by omega
  have te5 := nongrowth_equation s M 5 ads (by omega) hs0
  change t 5 + 10*(carry s 6+carry s (M-5)) =
    2*s 5+carry s 5+carry s (M-6) at te5
  rw [sl6,sb5,sv5,sl5,sb6] at te5
  have tv5 : t 5 = 11 := by omega
  have tl0 : carry t 0 = 0 := rfl
  have tl1 : carry t 1 = 0 := by
    change (t 0 + carry t 0) / 10 = 0
    simp [tv0,tl0]
  have tl2 : carry t 2 = 0 := by
    change (t 1 + carry t 1) / 10 = 0
    simp [tv1,tl1]
  have tl3 : carry t 3 = 0 := by
    change (t 2 + carry t 2) / 10 = 0
    simp [tv2,tl2]
  have tl4 : carry t 4 = 0 := by
    change (t 3 + carry t 3) / 10 = 0
    simp [tv3,tl3]
  have tl5 : carry t 5 = 1 := by
    change (t 4 + carry t 4) / 10 = 1
    simp [tv4,tl4]
  have tl6 : carry t 6 = 1 := by
    change (t 5 + carry t 5) / 10 = 1
    simp [tv5,tl5]
  have tb4 : carry t (M-4) = 1 :=
    large_back_one t M 4 adt (by omega) (by rw [tv4]; decide)
  have tb3 : carry t (M-3) = 1 :=
    nine_back_one t M 3 adt (by omega) tv3 tb4
  have tb2 : carry t (M-2) = 1 :=
    nine_back_one t M 2 adt (by omega) tv2 tb3
  have tb1 : carry t (M-1) = 1 :=
    nine_back_one t M 1 adt (by omega) tv1 tb2
  have re0 := nongrowth_equation t M 0 adt (by omega) ht0
  change r 0 + 10*(carry t 1+carry t (M-0)) =
    2*t 0+carry t 0+carry t (M-1) at re0
  simp only [Nat.sub_zero] at re0
  rw [tl1,ht0,tv0,tl0,tb1] at re0
  have rv0 : r 0 = 9 := by omega
  refine ⟨rv0,?_⟩
  intro hsmall
  have small6 : r 6 ≤ 9 := hsmall 6 (by omega)
  have small7 : r 7 ≤ 9 := hsmall 7 (by omega)
  have qb6 : carry q (L-6) = 0 := by
    by_cases hz : carry q (L-6) = 0
    · exact hz
    · have ho : carry q (L-6) = 1 := by omega
      have hs6 : s 6 = 7 := by omega
      have hs7 : s 7 = 0 := by omega
      have hsB7 : carry s (M-7) = 0 :=
        small_back_zero s M 7 ads (by omega) (by rw [hs7]; decide)
      have hsB8le := carry_bounded s M ads.2.2.1 (M-8) (Nat.sub_le M 8)
      have he6 := nongrowth_equation s M 6 ads (by omega) hs0
      change t 6 + 10*(carry s 7+carry s (M-6)) =
        2*s 6+carry s 6+carry s (M-7) at he6
      rw [sl7,sb6,hs6,sl6,hsB7] at he6
      have ht6 : t 6 = 15 := by omega
      have he7 := nongrowth_equation s M 7 ads (by omega) hs0
      change t 7 + 10*(carry s 8+carry s (M-7)) =
        2*s 7+carry s 7+carry s (M-8) at he7
      rw [sl8,hsB7,hs7,sl7] at he7
      have ht7le : t 7 ≤ 1 := by omega
      have htB7 : carry t (M-7) = 0 :=
        small_back_zero t M 7 adt (by omega) (by omega)
      have htB6 : carry t (M-6) = 1 :=
        large_back_one t M 6 adt (by omega) (by rw [ht6]; decide)
      have htL7 : carry t 7 = 1 := by
        change (t 6+carry t 6)/10 = 1
        rw [ht6,tl6]
      have hr6 := nongrowth_equation t M 6 adt (by omega) ht0
      change r 6 + 10*(carry t 7+carry t (M-6)) =
        2*t 6+carry t 6+carry t (M-7) at hr6
      rw [htL7,htB6,ht6,tl6,htB7] at hr6
      omega
  have qb7 : carry q (L-7) = 0 := by omega
  have qb8 : carry q (L-8) = 0 := by omega
  have qb9 : carry q (L-9) = 0 := by omega
  have qb10 : carry q (L-10) = 0 := by omega
  have sv6 : s 6 = 6 := by omega
  have sv7 : s 7 = 9 := by omega
  have se8 := growth_equation q L 8 hq (by decide) (by omega) hg
  change s 8 + 10*(carry q 9+carry q (L-7)) =
    q 8+q 7+carry q 8+carry q (L-8) at se8
  rw [ql9,qb7,qv8,qv7,ql8,qb8] at se8
  have sv8 : s 8 = 9 := by omega
  have se9 := growth_equation q L 9 hq (by decide) (by omega) hg
  change s 9 + 10*(carry q 10+carry q (L-8)) =
    q 9+q 8+carry q 9+carry q (L-9) at se9
  rw [ql10,qb8,qv9,qv8,ql9,qb9] at se9
  have sv9 : s 9 = 9 := by omega
  have sl9 : carry s 9 = 0 := by
    change (s 8 + carry s 8) / 10 = 0
    simp [sv8,sl8]
  have sl10 : carry s 10 = 0 := by
    change (s 9 + carry s 9) / 10 = 0
    simp [sv9,sl9]
  have sb78 : carry s (M-7) = carry s (M-8) :=
    nine_back_same s M 7 ads (by omega) sv7
  have sb89 : carry s (M-8) = carry s (M-9) :=
    nine_back_same s M 8 ads (by omega) sv8
  have sb910 : carry s (M-9) = carry s (M-10) :=
    nine_back_same s M 9 ads (by omega) sv9
  have sb7le := carry_bounded s M ads.2.2.1 (M-7) (Nat.sub_le M 7)
  have te6 := nongrowth_equation s M 6 ads (by omega) hs0
  change t 6 + 10*(carry s 7+carry s (M-6)) =
    2*s 6+carry s 6+carry s (M-7) at te6
  rw [sl7,sb6,sv6,sl6] at te6
  have tv6Eq : t 6 = 13+carry s (M-7) := by omega
  have te7 := nongrowth_equation s M 7 ads (by omega) hs0
  change t 7 + 10*(carry s 8+carry s (M-7)) =
    2*s 7+carry s 7+carry s (M-8) at te7
  rw [sl8,sv7,sl7,← sb78] at te7
  have tv7Eq : t 7 + 9*carry s (M-7) = 18 := by omega
  have sb7 : carry s (M-7) = 1 := by
    by_cases ho : carry s (M-7) = 1
    · exact ho
    · have hz : carry s (M-7) = 0 := by omega
      have ht6 : t 6 = 13 := by omega
      have ht7 : t 7 = 18 := by omega
      have htL7 : carry t 7 = 1 := by
        change (t 6+carry t 6)/10 = 1
        rw [ht6,tl6]
      have htL8 : carry t 8 = 1 := by
        change (t 7+carry t 7)/10 = 1
        rw [ht7,htL7]
      have htB7 : carry t (M-7) = 1 :=
        large_back_one t M 7 adt (by omega) (by rw [ht7]; decide)
      have hr7 := nongrowth_equation t M 7 adt (by omega) ht0
      change r 7 + 10*(carry t 8+carry t (M-7)) =
        2*t 7+carry t 7+carry t (M-8) at hr7
      rw [htL8,htB7,ht7,htL7] at hr7
      omega
  have sb8 : carry s (M-8) = 1 := by omega
  have sb9 : carry s (M-9) = 1 := by omega
  have sb10 : carry s (M-10) = 1 := by omega
  have tv6 : t 6 = 14 := by omega
  have tv7 : t 7 = 9 := by omega
  have tl7 : carry t 7 = 1 := by
    change (t 6+carry t 6)/10 = 1
    rw [tv6,tl6]
  have tb6 : carry t (M-6) = 1 :=
    large_back_one t M 6 adt (by omega) (by rw [tv6]; decide)
  have re6 := nongrowth_equation t M 6 adt (by omega) ht0
  change r 6 + 10*(carry t 7+carry t (M-6)) =
    2*t 6+carry t 6+carry t (M-7) at re6
  rw [tl7,tb6,tv6,tl6] at re6
  have tb7 : carry t (M-7) = 0 := by omega
  have te8 := nongrowth_equation s M 8 ads (by omega) hs0
  change t 8 + 10*(carry s 9+carry s (M-8)) =
    2*s 8+carry s 8+carry s (M-9) at te8
  rw [sl9,sb8,sv8,sl8,sb9] at te8
  have tv8 : t 8 = 9 := by omega
  have te9 := nongrowth_equation s M 9 ads (by omega) hs0
  change t 9 + 10*(carry s 10+carry s (M-9)) =
    2*s 9+carry s 9+carry s (M-10) at te9
  rw [sl10,sb9,sv9,sl9,sb10] at te9
  have tv9 : t 9 = 9 := by omega
  have tb78 : carry t (M-7) = carry t (M-8) :=
    nine_back_same t M 7 adt (by omega) tv7
  have tb8 : carry t (M-8) = 0 := by omega
  have tb89 : carry t (M-8) = carry t (M-9) :=
    nine_back_same t M 8 adt (by omega) tv8
  have tb9 : carry t (M-9) = 0 := by omega
  have tb910 : carry t (M-9) = carry t (M-10) :=
    nine_back_same t M 9 adt (by omega) tv9
  have tb10 : carry t (M-10) = 0 := by omega
  have tl8 : carry t 8 = 1 := by
    change (t 7 + carry t 7) / 10 = 1
    simp [tv7,tl7]
  have tl9 : carry t 9 = 1 := by
    change (t 8 + carry t 8) / 10 = 1
    simp [tv8,tl8]
  have tl10 : carry t 10 = 1 := by
    change (t 9 + carry t 9) / 10 = 1
    simp [tv9,tl9]
  have etaBound := carry_bounded q L hq.2.2.1 (L-11) (Nat.sub_le L 11)
  have betaBound := carry_bounded s M ads.2.2.1 (M-11) (Nat.sub_le M 11)
  have gammaBound := carry_bounded t M adt.2.2.1 (M-11) (Nat.sub_le M 11)
  have qBound := hq.2.2.1 10 (by omega)
  have sBound := ads.2.2.1 10 (by omega)
  have tBound := adt.2.2.1 10 (by omega)
  have qBack10 := back_equation q L 10 hq (by omega)
  change carry q (L-10) = (q 10+carry q (L-11))/10 at qBack10
  rw [qb10] at qBack10
  have qLow11 : carry q 11 = (q 10+1)/10 := by
    change (q 10+carry q 10)/10 = (q 10+1)/10
    rw [ql10]
  have se10 := growth_equation q L 10 hq (by decide) (by omega) hg
  change s 10 + 10*(carry q 11+carry q (L-9)) =
    q 10+q 9+carry q 10+carry q (L-10) at se10
  rw [qb9,qv9,ql10,qb10] at se10
  have sBalance : s 10+10*carry q 11 = q 10+10 := by omega
  have sBack10 := back_equation s M 10 ads (by omega)
  change carry s (M-10) = (s 10+carry s (M-11))/10 at sBack10
  rw [sb10] at sBack10
  have sLow11 : carry s 11 = s 10/10 := by
    change (s 10+carry s 10)/10 = s 10/10
    rw [sl10,Nat.add_zero]
  have te10 := nongrowth_equation s M 10 ads (by omega) hs0
  change t 10+10*(carry s 11+carry s (M-10)) =
    2*s 10+carry s 10+carry s (M-11) at te10
  rw [sb10,sl10] at te10
  have tBalance : t 10+10*(carry s 11+1) =
      2*s 10+carry s (M-11) := by omega
  have tBack10 := back_equation t M 10 adt (by omega)
  change carry t (M-10) = (t 10+carry t (M-11))/10 at tBack10
  rw [tb10] at tBack10
  have tLow11 : carry t 11 = (t 10+1)/10 := by
    change (t 10+carry t 10)/10 = (t 10+1)/10
    rw [tl10]
  have re10 := nongrowth_equation t M 10 adt (by omega) ht0
  change r 10+10*(carry t 11+carry t (M-10)) =
    2*t 10+carry t 10+carry t (M-11) at re10
  rw [tb10,tl10] at re10
  have rBalance : r 10+10*carry t 11 =
      2*t 10+1+carry t (M-11) := by omega
  have cut := tail_scalar (q 10) (carry q (L-11)) (carry s (M-11))
    (carry t (M-11)) (carry q 11) (s 10) (carry s 11)
    (t 10) (carry t 11) (r 10) etaBound betaBound gammaBound
    qBound sBound tBound qBack10 qLow11 sBalance sBack10 sLow11
    tBalance tBack10 tLow11 rBalance (hsmall 10 (by omega))
  exact ⟨qb6,sb7,tb7,qb10,sb10,tb10,cut.1,cut.2.1,cut.2.2.1,cut.2.2.2⟩

theorem numeric_fourth_palindrome_tail_cut
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 11 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8,columnSum d L 9] =
      [11,2,7,16,17,16,9,9,9,9])
    (hpal : Palindrome (orbit n 4)) :
    let q := columnSum d L
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ (∀ i, i < L+1 → r i ≤ 9) ∧
      carry q (L-6) = 0 ∧ carry s (L+1-7) = 1 ∧ carry t (L+1-7) = 0 ∧
      carry q (L-10) = 0 ∧ carry s (L+1-10) = 1 ∧ carry t (L+1-10) = 0 ∧
      (q 10 = 0 ∨ q 10 = 1 ∨ q 10 = 2 ∨ q 10 = 4 ∨ q 10 = 9) ∧
      (q 10 = 2 → carry s (L+1-11) = 0 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 4 → carry s (L+1-11) = 1 ∧ carry t (L+1-11) = 0) ∧
      (q 10 = 9 → carry q (L-11) = 0 ∧ carry s (L+1-11) = 1 ∧
        carry t (L+1-11) = 0 ∧ s 10 = 9 ∧ t 10 = 9 ∧ r 10 = 9 ∧
        carry q 11 = 1 ∧ carry s 11 = 0 ∧ carry t 11 = 1) := by
  let q := columnSum d L
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let r := nextColumns t (L+1)
  change carry q L = 1 at hg
  change carry s (L+1) = 0 at hs0
  change carry t (L+1) = 0 at ht0
  have hq : Admissible L q := NormalizationBridge.canonical_admissible n d L hd
  have hphysical := growth_two_nongrowths_nine_tail_cut q L hq hL hg hs0 ht0 hp
  have wq : nextWidth q L = L+1 := by simp [nextWidth,hg]
  have ws : nextWidth s (L+1) = L+1 := by simp [nextWidth,hs0]
  have wt : nextWidth t (L+1) = L+1 := by simp [nextWidth,ht0]
  have hstate : iterPairs q L 3 = (L+1,r) := by
    simp only [iterPairs,wq]
    change (nextWidth (nextColumns s (L+1)) (nextWidth s (L+1)),
      nextColumns (nextColumns s (L+1)) (nextWidth s (L+1))) = (L+1,r)
    rw [ws]
    change (nextWidth t (L+1),r) = (L+1,r)
    rw [wt]
  obtain ⟨e,he,hr⟩ := iterPairs_representation n d q L 3 hd (fun _ _ => rfl)
  rw [hstate] at he hr
  change Canonical (orbit n 3) e (L+1) at he
  change (∀ i, i < L+1 → columnSum e (L+1) i = r i) at hr
  change Palindrome (step (orbit n 3)) at hpal
  have hpalValue : Palindrome (step (value e (L+1))) := by
    rw [he.2.2.2]
    exact hpal
  have hcriterion :=
    (step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue
  have hsmall : ∀ i, i < L+1 → r i ≤ 9 := by
    rcases hcriterion with hordinary | hexceptional
    · intro i hi
      have hb := hordinary i hi
      rw [hr i hi] at hb
      exact hb
    · have houter := hexceptional.1
      rw [hr 0 (by omega)] at houter
      have hr0 : r 0 = 9 := hphysical.1
      omega
  exact ⟨hphysical.1,hsmall,hphysical.2 hsmall⟩

#print axioms growth_two_nongrowths_nine_tail_cut
#print axioms numeric_fourth_palindrome_tail_cut
end P196.Direct196Nongrowth.Q1127161716NineTailCut
