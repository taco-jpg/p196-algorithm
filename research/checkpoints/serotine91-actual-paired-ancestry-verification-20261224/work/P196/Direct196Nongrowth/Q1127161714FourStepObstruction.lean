import P196.Foundations.LychrelDigitSums

/-!
Exact SAME-row obstruction for the paired prefix [11,2,7,16,17,14].
One growth followed by two nongrowths forces the third successor to start
[9,9,9,9,4], with sixth coefficient at least fifteen. The accepted numeric
single-step palindrome criterion then excludes the fourth successor.
This source is uncompiled until original strict verification completes.
-/
namespace P196.Direct196Nongrowth.Q1127161714FourStepObstruction
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem growth_two_nongrowths_force_late_large
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 6 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,14]) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    [r 0,r 1,r 2,r 3,r 4] = [9,9,9,9,4] ∧ 15 ≤ r 5 ∧ r 5 ≤ 18 := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hM : 7 ≤ M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  change [r 0,r 1,r 2,r 3,r 4] = [9,9,9,9,4] ∧ 15 ≤ r 5 ∧ r 5 ≤ 18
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
  have qv5 : q 5 = 14 := by
    have hx := congrArg (fun w : List Nat => w.getD 5 0) hp
    change q 5 = 14 at hx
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
  have qb2le := carry_bounded q L hq.2.2.1 (L-2) (Nat.sub_le L 2)
  have qbe1 := (folded_carry_transition q L 1 (by omega) hq.2.2.2.1).2
  have qbi1 : L-1-1 = L-2 := by omega
  rw [qbi1,qv1] at qbe1
  have qb1 : carry q (L-1) = 0 := by omega
  have qb3le := carry_bounded q L hq.2.2.1 (L-3) (Nat.sub_le L 3)
  have qbe2 := (folded_carry_transition q L 2 (by omega) hq.2.2.2.1).2
  have qbi2 : L-1-2 = L-3 := by omega
  rw [qbi2,qv2] at qbe2
  have qb2 : carry q (L-2) = 0 := by omega
  have qb4le := carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have qbe3 := (folded_carry_transition q L 3 (by omega) hq.2.2.2.1).2
  have qbi3 : L-1-3 = L-4 := by omega
  rw [qbi3,qv3] at qbe3
  have qb3 : carry q (L-3) = 1 := by omega
  have qb5le := carry_bounded q L hq.2.2.1 (L-5) (Nat.sub_le L 5)
  have qbe4 := (folded_carry_transition q L 4 (by omega) hq.2.2.2.1).2
  have qbi4 : L-1-4 = L-5 := by omega
  rw [qbi4,qv4] at qbe4
  have qb4 : carry q (L-4) = 1 := by omega
  have qb6le := carry_bounded q L hq.2.2.1 (L-6) (Nat.sub_le L 6)
  have qbe5 := (folded_carry_transition q L 5 (by omega) hq.2.2.2.1).2
  have qbi5 : L-1-5 = L-6 := by omega
  rw [qbi5,qv5] at qbe5
  have qb5 : carry q (L-5) = 1 := by omega
  have se0 := next_column_overflow_outer q L (by omega) hg
  change s 0 + 10*carry q 1 = q 0+1 at se0
  rw [ql1,qv0] at se0
  have sv0 : s 0 = 2 := by omega
  have se1 := next_column_overflow_interior q L 1 (by decide) (by omega) hq.2.2.2.1 hg
  have qi1 : L-1+1 = L-0 := by omega
  rw [qi1] at se1
  change s 1 + 10*(carry q 2 + carry q (L-0)) = q 1 + q 0 + carry q 1 + carry q (L-1) at se1
  simp only [Nat.sub_zero] at se1
  rw [ql2,hg,qv1,qv0,ql1,qb1] at se1
  have sv1 : s 1 = 4 := by omega
  have se2 := next_column_overflow_interior q L 2 (by decide) (by omega) hq.2.2.2.1 hg
  have qi2 : L-2+1 = L-1 := by omega
  rw [qi2] at se2
  change s 2 + 10*(carry q 3 + carry q (L-1)) = q 2 + q 1 + carry q 2 + carry q (L-2) at se2
  rw [ql3,qb1,qv2,qv1,ql2,qb2] at se2
  have sv2 : s 2 = 9 := by omega
  have se3 := next_column_overflow_interior q L 3 (by decide) (by omega) hq.2.2.2.1 hg
  have qi3 : L-3+1 = L-2 := by omega
  rw [qi3] at se3
  change s 3 + 10*(carry q 4 + carry q (L-2)) = q 3 + q 2 + carry q 3 + carry q (L-3) at se3
  rw [ql4,qb2,qv3,qv2,ql3,qb3] at se3
  have sv3 : s 3 = 14 := by omega
  have se4 := next_column_overflow_interior q L 4 (by decide) (by omega) hq.2.2.2.1 hg
  have qi4 : L-4+1 = L-3 := by omega
  rw [qi4] at se4
  change s 4 + 10*(carry q 5 + carry q (L-3)) = q 4 + q 3 + carry q 4 + carry q (L-4) at se4
  rw [ql5,qb3,qv4,qv3,ql4,qb4] at se4
  have sv4 : s 4 = 15 := by omega
  have se5 := next_column_overflow_interior q L 5 (by decide) (by omega) hq.2.2.2.1 hg
  have qi5 : L-5+1 = L-4 := by omega
  rw [qi5] at se5
  change s 5 + 10*(carry q 6 + carry q (L-4)) = q 5 + q 4 + carry q 5 + carry q (L-5) at se5
  rw [ql6,qb4,qv5,qv4,ql5,qb5] at se5
  have sv5 : s 5 = 13 := by omega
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
  have sb2le := carry_bounded s M ads.2.2.1 (M-2) (Nat.sub_le M 2)
  have sbe1 := (folded_carry_transition s M 1 (by omega) ads.2.2.2.1).2
  have sbi1 : M-1-1 = M-2 := by omega
  rw [sbi1,sv1] at sbe1
  have sb1 : carry s (M-1) = 0 := by omega
  have sb4le := carry_bounded s M ads.2.2.1 (M-4) (Nat.sub_le M 4)
  have sbe3 := (folded_carry_transition s M 3 (by omega) ads.2.2.2.1).2
  have sbi3 : M-1-3 = M-4 := by omega
  rw [sbi3,sv3] at sbe3
  have sb3 : carry s (M-3) = 1 := by omega
  have sb5le := carry_bounded s M ads.2.2.1 (M-5) (Nat.sub_le M 5)
  have sbe4 := (folded_carry_transition s M 4 (by omega) ads.2.2.2.1).2
  have sbi4 : M-1-4 = M-5 := by omega
  rw [sbi4,sv4] at sbe4
  have sb4 : carry s (M-4) = 1 := by omega
  have sb6le := carry_bounded s M ads.2.2.1 (M-6) (Nat.sub_le M 6)
  have sbe5 := (folded_carry_transition s M 5 (by omega) ads.2.2.2.1).2
  have sbi5 : M-1-5 = M-6 := by omega
  rw [sbi5,sv5] at sbe5
  have sb5 : carry s (M-5) = 1 := by omega
  have sbe2 := (folded_carry_transition s M 2 (by omega) ads.2.2.2.1).2
  have sbi2 : M-1-2 = M-3 := by omega
  rw [sbi2,sv2,sb3] at sbe2
  have sb2 : carry s (M-2) = 1 := by omega
  have te0 := next_column_no_overflow s M 0 (by omega) ads.2.2.2.1 hs0
  change t 0 + 10*(carry s 1 + carry s (M-0)) = 2*s 0 + carry s 0 + carry s (M-1) at te0
  simp only [Nat.sub_zero] at te0
  rw [sl1,hs0,sl0,sv0,sb1] at te0
  have tv0 : t 0 = 4 := by omega
  have te1 := next_column_no_overflow s M 1 (by omega) ads.2.2.2.1 hs0
  have ti1 : M-1-1 = M-2 := by omega
  rw [ti1] at te1
  change t 1 + 10*(carry s 2 + carry s (M-1)) = 2*s 1 + carry s 1 + carry s (M-2) at te1
  rw [sl2,sb1,sl1,sv1,sb2] at te1
  have tv1 : t 1 = 9 := by omega
  have te2 := next_column_no_overflow s M 2 (by omega) ads.2.2.2.1 hs0
  have ti2 : M-1-2 = M-3 := by omega
  rw [ti2] at te2
  change t 2 + 10*(carry s 3 + carry s (M-2)) = 2*s 2 + carry s 2 + carry s (M-3) at te2
  rw [sl3,sb2,sl2,sv2,sb3] at te2
  have tv2 : t 2 = 9 := by omega
  have te3 := next_column_no_overflow s M 3 (by omega) ads.2.2.2.1 hs0
  have ti3 : M-1-3 = M-4 := by omega
  rw [ti3] at te3
  change t 3 + 10*(carry s 4 + carry s (M-3)) = 2*s 3 + carry s 3 + carry s (M-4) at te3
  rw [sl4,sb3,sl3,sv3,sb4] at te3
  have tv3 : t 3 = 9 := by omega
  have te4 := next_column_no_overflow s M 4 (by omega) ads.2.2.2.1 hs0
  have ti4 : M-1-4 = M-5 := by omega
  rw [ti4] at te4
  change t 4 + 10*(carry s 5 + carry s (M-4)) = 2*s 4 + carry s 4 + carry s (M-5) at te4
  rw [sl5,sb4,sl4,sv4,sb5] at te4
  have tv4 : t 4 = 12 := by omega
  have te5 := next_column_no_overflow s M 5 (by omega) ads.2.2.2.1 hs0
  have ti5 : M-1-5 = M-6 := by omega
  rw [ti5] at te5
  change t 5 + 10*(carry s 6 + carry s (M-5)) = 2*s 5 + carry s 5 + carry s (M-6) at te5
  rw [sl6,sb5,sl5,sv5] at te5
  have tv5lo : 7 ≤ t 5 := by omega
  have tv5hi : t 5 ≤ 8 := by omega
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
  have tl6 : carry t 6 = 0 := by
    change (t 5 + carry t 5) / 10 = 0
    rw [tl5]
    omega
  have tb6le := carry_bounded t M adt.2.2.1 (M-6) (Nat.sub_le M 6)
  have tbe5 := (folded_carry_transition t M 5 (by omega) adt.2.2.2.1).2
  have tbi5 : M-1-5 = M-6 := by omega
  rw [tbi5] at tbe5
  have tb5 : carry t (M-5) = 0 := by omega
  have tb5le := carry_bounded t M adt.2.2.1 (M-5) (Nat.sub_le M 5)
  have tbe4 := (folded_carry_transition t M 4 (by omega) adt.2.2.2.1).2
  have tbi4 : M-1-4 = M-5 := by omega
  rw [tbi4,tv4] at tbe4
  have tb4 : carry t (M-4) = 1 := by omega
  have tbe3 := (folded_carry_transition t M 3 (by omega) adt.2.2.2.1).2
  have tbi3 : M-1-3 = M-4 := by omega
  rw [tbi3,tv3,tb4] at tbe3
  have tb3 : carry t (M-3) = 1 := by omega
  have tbe2 := (folded_carry_transition t M 2 (by omega) adt.2.2.2.1).2
  have tbi2 : M-1-2 = M-3 := by omega
  rw [tbi2,tv2,tb3] at tbe2
  have tb2 : carry t (M-2) = 1 := by omega
  have tbe1 := (folded_carry_transition t M 1 (by omega) adt.2.2.2.1).2
  have tbi1 : M-1-1 = M-2 := by omega
  rw [tbi1,tv1,tb2] at tbe1
  have tb1 : carry t (M-1) = 1 := by omega
  have re0 := next_column_no_overflow t M 0 (by omega) adt.2.2.2.1 ht0
  change r 0 + 10*(carry t 1 + carry t (M-0)) = 2*t 0 + carry t 0 + carry t (M-1) at re0
  simp only [Nat.sub_zero] at re0
  rw [tl1,ht0,tl0,tv0,tb1] at re0
  have rv0 : r 0 = 9 := by omega
  have re1 := next_column_no_overflow t M 1 (by omega) adt.2.2.2.1 ht0
  have ri1 : M-1-1 = M-2 := by omega
  rw [ri1] at re1
  change r 1 + 10*(carry t 2 + carry t (M-1)) = 2*t 1 + carry t 1 + carry t (M-2) at re1
  rw [tl2,tb1,tl1,tv1,tb2] at re1
  have rv1 : r 1 = 9 := by omega
  have re2 := next_column_no_overflow t M 2 (by omega) adt.2.2.2.1 ht0
  have ri2 : M-1-2 = M-3 := by omega
  rw [ri2] at re2
  change r 2 + 10*(carry t 3 + carry t (M-2)) = 2*t 2 + carry t 2 + carry t (M-3) at re2
  rw [tl3,tb2,tl2,tv2,tb3] at re2
  have rv2 : r 2 = 9 := by omega
  have re3 := next_column_no_overflow t M 3 (by omega) adt.2.2.2.1 ht0
  have ri3 : M-1-3 = M-4 := by omega
  rw [ri3] at re3
  change r 3 + 10*(carry t 4 + carry t (M-3)) = 2*t 3 + carry t 3 + carry t (M-4) at re3
  rw [tl4,tb3,tl3,tv3,tb4] at re3
  have rv3 : r 3 = 9 := by omega
  have re4 := next_column_no_overflow t M 4 (by omega) adt.2.2.2.1 ht0
  have ri4 : M-1-4 = M-5 := by omega
  rw [ri4] at re4
  change r 4 + 10*(carry t 5 + carry t (M-4)) = 2*t 4 + carry t 4 + carry t (M-5) at re4
  rw [tl5,tb4,tl4,tv4,tb5] at re4
  have rv4 : r 4 = 4 := by omega
  have re5 := next_column_no_overflow t M 5 (by omega) adt.2.2.2.1 ht0
  have ri5 : M-1-5 = M-6 := by omega
  rw [ri5] at re5
  change r 5 + 10*(carry t 6 + carry t (M-5)) = 2*t 5 + carry t 5 + carry t (M-6) at re5
  rw [tl6,tb5,tl5] at re5
  refine ⟨?_,by omega,by omega⟩
  rw [rv0,rv1,rv2,rv3,rv4]

theorem numeric_fourth_not_palindrome
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 6 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [11,2,7,16,17,14]) :
    ¬ Palindrome (orbit n 4) := by
  let q := columnSum d L
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let r := nextColumns t (L+1)
  change carry q L = 1 at hg
  change carry s (L+1) = 0 at hs0
  change carry t (L+1) = 0 at ht0
  have hq : Admissible L q := NormalizationBridge.canonical_admissible n d L hd
  have hphysical := growth_two_nongrowths_force_late_large q L hq hL hg hs0 ht0 hp
  change [r 0,r 1,r 2,r 3,r 4] = [9,9,9,9,4] ∧ 15 ≤ r 5 ∧ r 5 ≤ 18 at hphysical
  have rz : r 0 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 0 0) hphysical.1
    change r 0 = 9 at hx
    exact hx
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
  · have hsmall5 := hsmall 5 (by omega)
    rw [hr 5 (by omega)] at hsmall5
    have hlarge := hphysical.2.1
    omega
  · have houter := hexceptional.1
    rw [hr 0 (by omega),rz] at houter
    omega

#print axioms growth_two_nongrowths_force_late_large
#print axioms numeric_fourth_not_palindrome
end P196.Direct196Nongrowth.Q1127161714FourStepObstruction
