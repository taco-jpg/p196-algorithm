import P196.Foundations.LychrelDigitSums

/-!
SAME-row finite obstruction for prefix [11,2,7,16,17,17,0,0].
An actual growth followed by two nongrowths forces outer coefficient9
and coefficient6=15 in the third successor. The fourth numeric successor
cannot be palindromic. Source only until original strict verification.
-/
namespace P196.Direct196Nongrowth.Q1127161717ZeroZeroObstruction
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

theorem growth_two_nongrowths_zero_zero_force_large
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 8 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7] = [11,2,7,16,17,17,0,0]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    r 0 = 9 ∧ r 6 = 15 := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hM : 9 ≤ M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  change r 0 = 9 ∧ r 6 = 15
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
  have qv5 : q 5 = 17 := by
    have hx := congrArg (fun w : List Nat => w.getD 5 0) hp
    change q 5 = 17 at hx
    exact hx
  have qv6 : q 6 = 0 := by
    have hx := congrArg (fun w : List Nat => w.getD 6 0) hp
    change q 6 = 0 at hx
    exact hx
  have qv7 : q 7 = 0 := by
    have hx := congrArg (fun w : List Nat => w.getD 7 0) hp
    change q 7 = 0 at hx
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
  have ql7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    simp [qv6,ql6]
  have ql8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    simp [qv7,ql7]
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
  have qb6 : carry q (L-6) = 0 :=
    small_back_zero q L 6 hq (by omega) (by rw [qv6]; decide)
  have qb7 : carry q (L-7) = 0 :=
    small_back_zero q L 7 hq (by omega) (by rw [qv7]; decide)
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
  have sv5 : s 5 = 16 := by omega
  have se6 := growth_equation q L 6 hq (by decide) (by omega) hg
  change s 6 + 10*(carry q 7+carry q (L-5)) =
    q 6+q 5+carry q 6+carry q (L-6) at se6
  rw [ql7,qb5,qv6,qv5,ql6,qb6] at se6
  have sv6 : s 6 = 8 := by omega
  have se7 := growth_equation q L 7 hq (by decide) (by omega) hg
  change s 7 + 10*(carry q 8+carry q (L-6)) =
    q 7+q 6+carry q 7+carry q (L-7) at se7
  rw [ql8,qb6,qv7,qv6,ql7,qb7] at se7
  have sv7 : s 7 = 0 := by omega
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
    change (s 6 + carry s 6) / 10 = 0
    simp [sv6,sl6]
  have sl8 : carry s 8 = 0 := by
    change (s 7 + carry s 7) / 10 = 0
    simp [sv7,sl7]
  have sb1 : carry s (M-1) = 0 :=
    small_back_zero s M 1 ads (by omega) (by rw [sv1]; decide)
  have sb3 : carry s (M-3) = 1 :=
    large_back_one s M 3 ads (by omega) (by rw [sv3]; decide)
  have sb4 : carry s (M-4) = 1 :=
    large_back_one s M 4 ads (by omega) (by rw [sv4]; decide)
  have sb5 : carry s (M-5) = 1 :=
    large_back_one s M 5 ads (by omega) (by rw [sv5]; decide)
  have sb6 : carry s (M-6) = 0 :=
    small_back_zero s M 6 ads (by omega) (by rw [sv6]; decide)
  have sb7 : carry s (M-7) = 0 :=
    small_back_zero s M 7 ads (by omega) (by rw [sv7]; decide)
  have sb2 : carry s (M-2) = 1 :=
    nine_back_one s M 2 ads (by omega) sv2 sb3
  have sb8le := carry_bounded s M ads.2.2.1 (M-8) (Nat.sub_le M 8)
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
  have tv5 : t 5 = 13 := by omega
  have te6 := nongrowth_equation s M 6 ads (by omega) hs0
  change t 6 + 10*(carry s 7+carry s (M-6)) =
    2*s 6+carry s 6+carry s (M-7) at te6
  rw [sl7,sb6,sv6,sl6,sb7] at te6
  have tv6 : t 6 = 17 := by omega
  have te7 := nongrowth_equation s M 7 ads (by omega) hs0
  change t 7 + 10*(carry s 8+carry s (M-7)) =
    2*s 7+carry s 7+carry s (M-8) at te7
  rw [sl8,sb7,sv7,sl7] at te7
  have tv7le : t 7 ≤ 1 := by omega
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
  have tl7 : carry t 7 = 1 := by
    change (t 6 + carry t 6) / 10 = 1
    simp [tv6,tl6]
  have tb7 : carry t (M-7) = 0 :=
    small_back_zero t M 7 adt (by omega) (by omega)
  have tb6 : carry t (M-6) = 1 :=
    large_back_one t M 6 adt (by omega) (by rw [tv6]; decide)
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
  have re6 := nongrowth_equation t M 6 adt (by omega) ht0
  change r 6 + 10*(carry t 7+carry t (M-6)) =
    2*t 6+carry t 6+carry t (M-7) at re6
  rw [tl7,tb6,tv6,tl6,tb7] at re6
  exact ⟨rv0,by omega⟩

theorem numeric_fourth_not_palindrome
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 8 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7] = [11,2,7,16,17,17,0,0]) :
    ¬ Palindrome (orbit n 4) := by
  let q := columnSum d L
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let r := nextColumns t (L+1)
  change carry q L = 1 at hg
  change carry s (L+1) = 0 at hs0
  change carry t (L+1) = 0 at ht0
  have hq : Admissible L q := NormalizationBridge.canonical_admissible n d L hd
  have hphysical := growth_two_nongrowths_zero_zero_force_large q L hq hL hg hs0 ht0 hp
  change r 0 = 9 ∧ r 6 = 15 at hphysical
  have rz : r 0 = 9 := hphysical.1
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
  intro hpal
  change Palindrome (step (orbit n 3)) at hpal
  have hpalValue : Palindrome (step (value e (L+1))) := by
    rw [he.2.2.2]
    exact hpal
  have hcriterion := (step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue
  rcases hcriterion with hsmall | hexceptional
  · have hsmall6 := hsmall 6 (by omega)
    rw [hr 6 (by omega)] at hsmall6
    have hlarge := hphysical.2
    omega
  · have houter := hexceptional.1
    rw [hr 0 (by omega),rz] at houter
    omega

#print axioms growth_two_nongrowths_zero_zero_force_large
#print axioms numeric_fourth_not_palindrome
end P196.Direct196Nongrowth.Q1127161717ZeroZeroObstruction
