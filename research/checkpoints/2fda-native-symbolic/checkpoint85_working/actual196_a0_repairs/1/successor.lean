import P196.Direct196Overflow.ALatePrefixExclusion
import P196.Direct196Overflow.ZeroGapAFirstHit

/-!
A correlated return restriction for every nonempty A0 gap on the actual
196 orbit. The old eleven second-inverse families and old late-prefix
guards first leave four rows. Their SAME ordinary predecessors have
widths N, N, N-1 and carry clock 1,0,1 in reverse chronological order.

The even outer segment fixes both ports of the middle row to zero.
The earlier overflow row must contain 16 followed by an arbitrarily
long run of nines. The alternative zero run is excluded by the existing
4194-key actual196 forward certificate; its data are not regenerated.
At the return, coefficients 5,5 and 5,14 would require the next emitted
coefficient to be 12 or 17 after source coefficient 11, whose actual
delayed digit bounds that emission by 11. The remaining 14,5 alternative
would emit 2 after source coefficient 16, whose delayed digit is at
least 6. Therefore the same second predecessor returns with 14,14.

This does not exclude every larger A0 word. It constrains its first
return and gives an earlier-palindrome contradiction when reflection
covers the remaining centre. No spatial substring is promoted to an
ordinary orbit value.
-/

namespace Actual196AZeroNineRun

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth CarryHistory
open SevenColumnProjection NormalizationBridge Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def middleRow (m a b : Nat) : List Nat :=
  14 :: 14 :: (List.replicate (m + 1) 0 ++ [a,b])

private theorem row_outer (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) : q 0 = 14 := by
  simpa [middleRow] using
    ZeroGapBWhole.prefix_value q (m + 5) (middleRow m a b) hp 0 (by omega)

private theorem row_middle (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  have hva := ZeroGapBWhole.prefix_value q (m + 5) (middleRow m a b)
    hp (m + 3) (by omega)
  have hvb := ZeroGapBWhole.prefix_value q (m + 5) (middleRow m a b)
    hp (m + 4) (by omega)
  have ha : (middleRow m a b).getD (m + 3) 0 = a := by
    change (List.replicate (m + 1) 0 ++ [a,b]).getD (m + 1) 0 = a
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp
  have hb : (middleRow m a b).getD (m + 4) 0 = b := by
    change (List.replicate (m + 1) 0 ++ [a,b]).getD (m + 2) 0 = b
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp only [List.length_replicate]
    rw [show m + 2 - (m + 1) = 1 by omega] <;> rfl
  exact ⟨hva.trans ha,hvb.trans hb⟩

private theorem row_outer_half_even (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) :
    ∀ i, i < m + 3 → q i % 2 = 0 := by
  intro i hi
  have hv := ZeroGapBWhole.prefix_value q (m + 5)
    (middleRow m a b) hp i (by omega)
  cases i with
  | zero =>
      change q 0 = 14 at hv
      omega
  | succ i =>
      cases i with
      | zero =>
          change q 1 = 14 at hv
          change q 1 % 2 = 0
          omega
      | succ j =>
          have hj : j < m + 1 := by omega
          have he : (middleRow m a b).getD (j + 1 + 1) 0 = 0 := by
            change (List.replicate (m + 1) 0 ++ [a,b]).getD j 0 = 0
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simpa only [List.length_replicate] using hj)]
            simp [List.getElem?_replicate,hj]
          have hz : q (j + 1 + 1) = 0 := hv.trans he
          omega

private theorem large_outer_no_overflow
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (houter : nextColumns q L 0 = 14) :
    DecimalDigits.carry q L = 0 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  by_cases hz : DecimalDigits.carry q L = 0
  · exact hz
  · have hg : DecimalDigits.carry q L = 1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg
    have hc : DecimalDigits.carry q 1 = q 0 / 10 := by rfl
    have hq := ha.2.2.1 0 ha.1
    rw [houter,hc] at he
    omega

private theorem excluded_fourteen_five_zero :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [14,5,0]) = none := by
  decide +kernel

private theorem actual_fourteen_five_zero_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 100 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,5,0]) : False := by
  have hg := (ForwardPrefix.late_prefix_mem t L d hcan ht).2
  unfold Agent124.Forward.Mem at hg
  rw [hp,excluded_fourteen_five_zero] at hg
  exact Bool.false_ne_true hg

private theorem row_three (q : Nat → Nat) (m x c a b : Nat)
    (hp : wordPrefix q (m + 5) =
      14 :: x :: c :: (List.replicate m c ++ [a,b])) :
    wordPrefix q 3 = [14,x,c] := by
  have h0 : q 0 = 14 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) _ hp 0 (by omega)
  have h1 : q 1 = x := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) _ hp 1 (by omega)
  have h2 : q 2 = c := by
    simpa using ZeroGapBWhole.prefix_value q (m + 5) _ hp 2 (by omega)
  change [q 0,q 1,q 2] = [14,x,c]
  rw [h0,h1,h2]


private theorem row_front_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) = middleRow m a b) :
    ∀ i, i < m + 3 → q i = if i < 2 then 14 else 0 := by
  intro i hi
  have hv := ZeroGapBWhole.prefix_value q (m + 5)
    (middleRow m a b) hp i (by omega)
  cases i with
  | zero => simpa [middleRow] using hv
  | succ i =>
      cases i with
      | zero => simpa [middleRow] using hv
      | succ j =>
          have hj : j < m + 1 := by omega
          have he : (middleRow m a b).getD (j + 1 + 1) 0 = 0 := by
            change (List.replicate (m + 1) 0 ++ [a,b]).getD j 0 = 0
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simpa only [List.length_replicate] using hj)]
            simp [List.getElem?_replicate,hj]
          have hz : q (j + 1 + 1) = 0 := hv.trans he
          simpa only [show ¬ j + 1 + 1 < 2 by omega,if_false] using hz

private theorem actual_four_rows
    (t N m : Nat) (f : Nat → Nat) (ht : 102 ≤ t)
    (hcan : Canonical (orbit 196 t) f N)
    (hhead : columnSum f N 0 = 14)
    (hrows : wordPrefix (columnSum f N) (m + 5) ∈
      ZeroGapASecond.rowsZero m) :
    ∃ a b, (a = 5 ∨ a = 14) ∧ (b = 5 ∨ b = 14) ∧
      wordPrefix (columnSum f N) (m + 5) = middleRow m a b := by
  let q := columnSum f N
  change q 0 = 14 at hhead
  change wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsZero m at hrows
  have hbad5 : wordPrefix q 3 = [14,5,0] → False := by
    intro hp
    exact actual_fourteen_five_zero_impossible t N f (by omega) hcan hp
  have hbad9 : wordPrefix q 3 = [14,14,9] → False := by
    intro hp
    exact ALatePrefixExclusion.actual_14149_impossible t N f ht hcan hp
  simp [ZeroGapASecond.rowsZero,ZeroGapASecond.join] at hrows
  rcases hrows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · have hv : q 0 = 2 := by
      simpa using ZeroGapBWhole.prefix_value q (m + 5) _ h0 0 (by omega)
    omega
  · exact False.elim (hbad5 (row_three q m 5 0 5 5 h1))
  · exact False.elim (hbad5 (row_three q m 5 0 5 14 h2))
  · exact False.elim (hbad5 (row_three q m 5 0 14 5 h3))
  · exact False.elim (hbad5 (row_three q m 5 0 14 14 h4))
  · refine ⟨5,5,Or.inl rfl,Or.inl rfl,?_⟩
    simpa only [middleRow,List.replicate_succ] using h5
  · refine ⟨5,14,Or.inl rfl,Or.inr rfl,?_⟩
    simpa only [middleRow,List.replicate_succ] using h6
  · refine ⟨14,5,Or.inr rfl,Or.inl rfl,?_⟩
    simpa only [middleRow,List.replicate_succ] using h7
  · refine ⟨14,14,Or.inr rfl,Or.inr rfl,?_⟩
    simpa only [middleRow,List.replicate_succ] using h8
  · exact False.elim (hbad9 (row_three q m 14 9 14 5 h9))
  · exact False.elim (hbad9 (row_three q m 14 9 14 14 h10))

private theorem even_step
    (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi : i < N)
    (hg : DecimalDigits.carry q N = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (N - i) = 0)
    (heven : nextColumns q N i % 2 = 0) :
    DecimalDigits.carry q (i + 1) = 0 ∧
      DecimalDigits.carry q (N - (i + 1)) = 0 ∧
      nextColumns q N i = 2 * q i := by
  have ht := folded_carry_transition q N i hi ha.2.2.2.1
  have he := next_column_no_overflow q N i hi ha.2.2.2.1 hg
  have hb := carry_bounded q N ha.2.2.1 (N - 1 - i) (by omega)
  rw [hl,hh] at ht he
  simp only [Nat.add_zero,Nat.zero_add] at ht he
  have hc : DecimalDigits.carry q (i + 1) = 0 := by omega
  have hd : DecimalDigits.carry q (N - 1 - i) = 0 := by
    rw [hc] at he
    omega
  refine ⟨hc,?_,?_⟩
  · simpa only [show N - (i + 1) = N - 1 - i by omega] using hd
  · rw [hc,hd] at he
    omega

private theorem even_prefix_ports
    (q : Nat → Nat) (N k : Nat) (ha : Admissible N q)
    (hk : k ≤ N) (hg : DecimalDigits.carry q N = 0)
    (heven : ∀ i, i < k → nextColumns q N i % 2 = 0) :
    ∀ n, n ≤ k → DecimalDigits.carry q n = 0 ∧
      DecimalDigits.carry q (N - n) = 0 := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨rfl,by simpa only [Nat.sub_zero] using hg⟩
  | succ n ih =>
      intro hn
      obtain ⟨hl,hh⟩ := ih (by omega)
      have h := even_step q N n ha (by omega) hg hl hh
        (heven n (by omega))
      exact ⟨h.1,h.2.1⟩

private theorem scalar_return_pair
    (x y l1 l2 r1 r2 a b : Nat)
    (_hx : x ≤ 18) (_hy : y ≤ 18)
    (_hl1 : l1 ≤ 1) (_hl2 : l2 ≤ 1)
    (_hr1 : r1 ≤ 1) (_hr2 : r2 ≤ 1)
    (hp0 : l1 = x / 10) (hp1 : (x + r1) / 10 = 0)
    (hp2 : l2 = (y + l1) / 10) (hp3 : r1 = (y + r2) / 10)
    (he0 : a + 10 * l1 = 2 * x + r1)
    (he1 : b + 10 * (l2 + r1) = 2 * y + l1 + r2)
    (ha : a = 5 ∨ a = 14) (hb : b = 5 ∨ b = 14) :
    (a = 5 ∧ b = 5 ∧ x = 2 ∧ y = 12) ∨
    (a = 5 ∧ b = 14 ∧ x = 2 ∧ y = 17) ∨
    (a = 14 ∧ b = 5 ∧ x = 7 ∧ y = 2) ∨
    (a = 14 ∧ b = 14 ∧ x = 7 ∧ y = 7) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hfirst : x = 2 ∧ l1 = 0 ∧ r1 = 1 := by omega
    exact Or.inl ⟨rfl,rfl,hfirst.1,by omega⟩
  · have hfirst : x = 2 ∧ l1 = 0 ∧ r1 = 1 := by omega
    exact Or.inr (Or.inl ⟨rfl,rfl,hfirst.1,by omega⟩)
  · have hfirst : x = 7 ∧ l1 = 0 ∧ r1 = 0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hfirst.1,by omega⟩))
  · have hfirst : x = 7 ∧ l1 = 0 ∧ r1 = 0 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hfirst.1,by omega⟩))

private theorem nongrowth_return_pair
    (q : Nat → Nat) (N i a b : Nat)
    (ha : Admissible N q) (hi : i + 1 < N)
    (hg : DecimalDigits.carry q N = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (N - i) = 0)
    (hA : nextColumns q N i = a)
    (hB : nextColumns q N (i + 1) = b)
    (ha' : a = 5 ∨ a = 14) (hb' : b = 5 ∨ b = 14) :
    (a = 5 ∧ b = 5 ∧ q i = 2 ∧ q (i + 1) = 12) ∨
    (a = 5 ∧ b = 14 ∧ q i = 2 ∧ q (i + 1) = 17) ∨
    (a = 14 ∧ b = 5 ∧ q i = 7 ∧ q (i + 1) = 2) ∨
    (a = 14 ∧ b = 14 ∧ q i = 7 ∧ q (i + 1) = 7) := by
  have hp0 := folded_carry_transition q N i (by omega) ha.2.2.2.1
  have hp1 := folded_carry_transition q N (i + 1) hi ha.2.2.2.1
  have he0 := next_column_no_overflow q N i (by omega) ha.2.2.2.1 hg
  have he1 := next_column_no_overflow q N (i + 1) hi ha.2.2.2.1 hg
  rw [hl,hh] at hp0 he0
  rw [hA] at he0
  simp only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] at hp0 he0
  rw [show N - (i + 1) = N - 1 - i by omega] at hp1 he1
  rw [hB] at he1
  exact scalar_return_pair (q i) (q (i + 1))
    (DecimalDigits.carry q (i + 1))
    (DecimalDigits.carry q (i + 1 + 1))
    (DecimalDigits.carry q (N - 1 - i))
    (DecimalDigits.carry q (N - 1 - (i + 1))) a b
    (ha.2.2.1 i (by omega)) (ha.2.2.1 (i + 1) hi)
    (carry_bounded q N ha.2.2.1 _ (by omega))
    (carry_bounded q N ha.2.2.1 _ (by omega))
    (carry_bounded q N ha.2.2.1 _ (by omega))
    (carry_bounded q N ha.2.2.1 _ (by omega))
    hp0.1 hp0.2.symm hp1.1 hp1.2 he0 he1 ha' hb'

private theorem overflow_sevens_zero
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hg : DecimalDigits.carry q K = 1)
    (h0 : nextColumns q K 0 = 7)
    (h1 : nextColumns q K 1 = 7)
    (h2 : nextColumns q K 2 = 0) :
    q 0 = 16 ∧
      ((q 1 = 0 ∧ q 2 = 0) ∨
       (q 1 = 9 ∧ DecimalDigits.carry q 2 = 1 ∧
        DecimalDigits.carry q (K - 1) = 1 ∧
        DecimalDigits.carry q (K - 2) = 1)) := by
  have hp0 := folded_carry_transition q K 0 (by omega) ha.2.2.2.1
  have hp1 := folded_carry_transition q K 1 (by omega) ha.2.2.2.1
  have hp2 := folded_carry_transition q K 2 (by omega) ha.2.2.2.1
  have he0 := next_column_overflow_outer q K ha.1 hg
  have he1 := next_column_overflow_interior q K 1 (by decide)
    (by omega) ha.2.2.2.1 hg
  have he2 := next_column_overflow_interior q K 2 (by decide)
    (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.reduceAdd,
    Nat.reduceSub,hc0,hg,h0,h1,h2,
    show K - 1 - 1 = K - 2 by omega,
    show K - 1 - 2 = K - 3 by omega,
    show K - 1 + 1 = K by omega,
    show K - 2 + 1 = K - 1 by omega] at hp0 hp1 hp2 he0 he1 he2
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb1 := carry_bounded q K ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q K ha.2.2.1 2 (by omega)
  have hb3 := carry_bounded q K ha.2.2.1 3 hK
  have hr1 := carry_bounded q K ha.2.2.1 (K - 1) (by omega)
  have hr2 := carry_bounded q K ha.2.2.1 (K - 2) (by omega)
  have hr3 := carry_bounded q K ha.2.2.1 (K - 3) (by omega)
  have hhead : q 0 = 16 ∧ DecimalDigits.carry q 1 = 1 := by omega
  have hcase :
      (q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
        DecimalDigits.carry q (K - 1) = 0) ∨
      (q 1 = 9 ∧ DecimalDigits.carry q 2 = 1 ∧
        DecimalDigits.carry q (K - 1) = 1 ∧
        DecimalDigits.carry q (K - 2) = 1) := by omega
  refine ⟨hhead.1,?_⟩
  rcases hcase with hz | hn
  · exact Or.inl ⟨hz.1,by omega⟩
  · exact Or.inr hn

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- One literal lookup in the already accepted actual196 W3 data.
No forward closure or predecessor data are regenerated. -/
private theorem excluded_sixteen_zero_zero :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [16,0,0]) = none := by
  decide +kernel

private theorem actual_sixteen_zero_zero_impossible
    (t K : Nat) (h : Nat → Nat) (ht : 100 ≤ t)
    (hcan : Canonical (orbit 196 t) h K)
    (hq : wordPrefix (columnSum h K) 3 = [16,0,0]) : False := by
  have hmem := (ForwardPrefix.late_prefix_mem t K h hcan ht).2
  unfold Agent124.Forward.Mem at hmem
  rw [hq,excluded_sixteen_zero_zero] at hmem
  exact Bool.false_ne_true hmem

private theorem overflow_zero_after_nine
    (q : Nat → Nat) (K i : Nat) (ha : Admissible K q)
    (hi0 : 0 < i) (hi : i < K)
    (hg : DecimalDigits.carry q K = 1)
    (hprev : q (i - 1) = 9)
    (hl : DecimalDigits.carry q i = 1)
    (hh : DecimalDigits.carry q (K - i + 1) = 1)
    (hout : nextColumns q K i = 0) :
    q i = 9 ∧ DecimalDigits.carry q (i + 1) = 1 ∧
      DecimalDigits.carry q (K - i) = 1 ∧
      DecimalDigits.carry q (K - 1 - i) = 1 := by
  have hbefore := (folded_carry_transition q K (i - 1)
    (by omega) ha.2.2.2.1).2
  rw [show K - (i - 1) = K - i + 1 by omega,
    show K - 1 - (i - 1) = K - i by omega,
    hh,hprev] at hbefore
  have hp := folded_carry_transition q K i hi ha.2.2.2.1
  have he := next_column_overflow_interior q K i hi0 hi ha.2.2.2.1 hg
  rw [hout,hprev,hl,hh] at he
  rw [hl] at hp
  have hq := ha.2.2.1 i hi
  have hb := carry_bounded q K ha.2.2.1 (i + 1) (by omega)
  have hr := carry_bounded q K ha.2.2.1 (K - i) (by omega)
  have hr' := carry_bounded q K ha.2.2.1 (K - 1 - i) (by omega)
  omega

private theorem actual_zero_run_predecessor
    (t K m : Nat) (h : Nat → Nat) (ht : 100 ≤ t)
    (hfit : m + 3 < K) (_hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) h K)
    (hg : DecimalDigits.carry (columnSum h K) K = 1)
    (h0 : nextColumns (columnSum h K) K 0 = 7)
    (h1 : nextColumns (columnSum h K) K 1 = 7)
    (hz : ∀ i, 2 ≤ i → i < m + 3 →
      nextColumns (columnSum h K) K i = 0) :
    columnSum h K 0 = 16 ∧
      ∀ i, 1 ≤ i → i < m + 3 →
        columnSum h K i = 9 ∧
        DecimalDigits.carry (columnSum h K) (i + 1) = 1 ∧
        DecimalDigits.carry (columnSum h K) (K - i) = 1 ∧
        DecimalDigits.carry (columnSum h K) (K - 1 - i) = 1 := by
  let q := columnSum h K
  have ha : Admissible K q := canonical_admissible _ _ _ hcan
  obtain ⟨hhead,hcases⟩ := overflow_sevens_zero q K ha (by omega)
    hg h0 h1 (hz 2 (by decide) (by omega))
  have hbase : q 1 = 9 ∧ DecimalDigits.carry q 2 = 1 ∧
      DecimalDigits.carry q (K - 1) = 1 ∧
      DecimalDigits.carry q (K - 2) = 1 := by
    rcases hcases with hbad | hgood
    · have hp : wordPrefix q 3 = [16,0,0] := by
        rw [prefix_three,hhead,hbad.1,hbad.2]
      exact False.elim (actual_sixteen_zero_zero_impossible t K h ht hcan hp)
    · exact hgood
  have hrun : ∀ n, n + 1 < m + 3 →
      q (n + 1) = 9 ∧ DecimalDigits.carry q (n + 1 + 1) = 1 ∧
      DecimalDigits.carry q (K - (n + 1)) = 1 ∧
      DecimalDigits.carry q (K - 1 - (n + 1)) = 1 := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa only [Nat.zero_add,Nat.reduceAdd,
          show K - 1 - 1 = K - 2 by omega] using hbase
    | succ n ih =>
        intro hn
        obtain ⟨hprev,hl,hh,_hh'⟩ := ih (by omega)
        apply overflow_zero_after_nine q K (n + 1 + 1) ha
          (by omega) (by omega) hg
        · simpa only [show n + 1 + 1 - 1 = n + 1 by omega] using hprev
        · exact hl
        · simpa only [show K - (n + 1 + 1) + 1 = K - (n + 1) by omega] using hh
        · exact hz _ (by omega) hn
  refine ⟨hhead,?_⟩
  intro i hi0 hi
  have he := hrun (i - 1) (by omega)
  simpa only [show i - 1 + 1 = i by omega] using he

private theorem overflow_return_after_nine
    (q : Nat → Nat) (K i x : Nat) (ha : Admissible K q)
    (hi0 : 0 < i) (hi : i < K)
    (hg : DecimalDigits.carry q K = 1)
    (hprev : q (i - 1) = 9)
    (hl : DecimalDigits.carry q i = 1)
    (hh : DecimalDigits.carry q (K - i + 1) = 1)
    (hout : nextColumns q K i = x) (hx : x = 2 ∨ x = 7) :
    q i = x + 9 ∧ DecimalDigits.carry q (i + 1) = 1 := by
  have hbefore := (folded_carry_transition q K (i - 1)
    (by omega) ha.2.2.2.1).2
  rw [show K - (i - 1) = K - i + 1 by omega,
    show K - 1 - (i - 1) = K - i by omega,
    hh,hprev] at hbefore
  have hp := folded_carry_transition q K i hi ha.2.2.2.1
  have he := next_column_overflow_interior q K i hi0 hi ha.2.2.2.1 hg
  rw [hout,hprev,hl,hh] at he
  rw [hl] at hp
  have hq := ha.2.2.1 i hi
  have hb := carry_bounded q K ha.2.2.1 (i + 1) (by omega)
  have hr := carry_bounded q K ha.2.2.1 (K - i) (by omega)
  have hr' := carry_bounded q K ha.2.2.1 (K - 1 - i) (by omega)
  rcases hx with rfl | rfl <;> omega

private theorem actual_delay_bounds
    (q : Nat → Nat) (K i : Nat) (ha : Admissible K q)
    (hi : i + 1 < K) (hg : DecimalDigits.carry q K = 1) :
    (q i = 11 → nextColumns q K (i + 1) ≤ 11) ∧
      (q i = 16 → 6 ≤ nextColumns q K (i + 1)) := by
  have he := folded_emission_overflow q K (i + 1) hi hg
  have hd := folded_delay_update q K i (by omega) ha.2.2.2.1
  rw [hd] at he
  have hr := carry_bounded q K ha.2.2.1 (K - 1 - i) (by omega)
  have hl := Nat.mod_lt (q (i + 1) + DecimalDigits.carry q (i + 1))
    (show 0 < 10 by decide)
  constructor
  · intro hq
    rw [hq] at he
    omega
  · intro hq
    rw [hq] at he
    omega

/-- The arbitrary zero gap has a forced return on the SAME actual second
predecessor. The two still earlier canonical rows and every forward
column identity are retained, including both ports along the nine run. -/
theorem actual_return_fourteens
    (t N m a b : Nat) (f : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m) (hfit : m + 6 ≤ N)
    (hcan : Canonical (orbit 196 t) f N)
    (ha' : a = 5 ∨ a = 14) (hb' : b = 5 ∨ b = 14)
    (hp : wordPrefix (columnSum f N) (m + 5) = middleRow m a b) :
    a = 14 ∧ b = 14 ∧ ∃ g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) g N ∧
      Canonical (orbit 196 (t - 2)) h (N - 1) ∧
      DecimalDigits.carry (columnSum g N) N = 0 ∧
      DecimalDigits.carry (columnSum h (N - 1)) (N - 1) = 1 ∧
      columnSum g N 0 = 7 ∧ columnSum g N 1 = 7 ∧
      (∀ i, 2 ≤ i → i < m + 3 → columnSum g N i = 0) ∧
      (∀ n, n ≤ m + 3 →
        DecimalDigits.carry (columnSum g N) n = 0 ∧
        DecimalDigits.carry (columnSum g N) (N - n) = 0) ∧
      columnSum h (N - 1) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 →
        columnSum h (N - 1) i = 9 ∧
        DecimalDigits.carry (columnSum h (N - 1)) (i + 1) = 1 ∧
        DecimalDigits.carry (columnSum h (N - 1)) (N - 1 - i) = 1 ∧
        DecimalDigits.carry (columnSum h (N - 1)) (N - 1 - 1 - i) = 1) ∧
      columnSum h (N - 1) (m + 3) = 16 ∧
      (∀ i, i < N → nextColumns (columnSum g N) N i = columnSum f N i) ∧
      (∀ i, i < N →
        nextColumns (columnSum h (N - 1)) (N - 1) i = columnSum g N i) := by
  obtain ⟨g,K,hgcan,hW,hgcols⟩ :=
    ZeroGapASecondActual.previous_columns t N f (by omega) hcan
  let qg := columnSum g K
  have hag : Admissible K qg := canonical_admissible _ _ _ hgcan
  have houter : nextColumns qg K 0 = 14 :=
    (hgcols 0 hcan.1).trans (row_outer (columnSum f N) m a b hp)
  have hcg : DecimalDigits.carry qg K = 0 :=
    large_outer_no_overflow qg K hag houter
  have hKN : K = N := by
    change nextWidth qg K = N at hW
    simpa [nextWidth,hcg] using hW
  subst K
  change ∀ i, i < N → nextColumns qg N i = columnSum f N i at hgcols
  have heven : ∀ i, i < m + 3 → nextColumns qg N i % 2 = 0 := by
    intro i hi
    rw [hgcols i (by omega)]
    exact row_outer_half_even (columnSum f N) m a b hp i hi
  have hports := even_prefix_ports qg N (m + 3) hag (by omega) hcg heven
  have hhalf : ∀ i, i < m + 3 → columnSum f N i = 2 * qg i := by
    intro i hi
    obtain ⟨hl,hh⟩ := hports i (by omega)
    have he := even_step qg N i hag (by omega) hcg hl hh (heven i hi)
    exact (hgcols i (by omega)).symm.trans he.2.2
  have hfront := row_front_values (columnSum f N) m a b hp
  have hg0 : qg 0 = 7 := by
    have hf0 := row_outer (columnSum f N) m a b hp
    have he := hhalf 0 (by omega)
    omega
  have hg1 : qg 1 = 7 := by
    have hf1 : columnSum f N 1 = 14 := by
      simpa using hfront 1 (by omega)
    have he := hhalf 1 (by omega)
    omega
  have hgz : ∀ i, 2 ≤ i → i < m + 3 → qg i = 0 := by
    intro i hi0 hi
    have hf0 : columnSum f N i = 0 := by
      simpa only [show ¬ i < 2 by omega,if_false] using hfront i hi
    have he := hhalf i hi
    omega
  obtain ⟨h,J,hhcan,hHW,hhcols⟩ :=
    ZeroGapASecondActual.previous_columns (t - 1) N g (by omega) hgcan
  rw [show (t - 1) - 1 = t - 2 by omega] at hhcan
  let qh := columnSum h J
  have hah : Admissible J qh := canonical_admissible _ _ _ hhcan
  change nextWidth qh J = N at hHW
  change ∀ i, i < N → nextColumns qh J i = qg i at hhcols
  have hmax := Agent124.PrefixK.nextWidth_le_succ qh J
  have hJ : 3 ≤ J := by omega
  have hh0 : nextColumns qh J 0 = 7 := (hhcols 0 (by omega)).trans hg0
  have hh1 : nextColumns qh J 1 = 7 := (hhcols 1 (by omega)).trans hg1
  have hch : DecimalDigits.carry qh J = 1 :=
    ANongrowthEntry.actual_sevens_successor_overflow (t - 2) J h
      (by omega) hJ hhcan hh0 hh1
  have hJN : J = N - 1 := by
    have hw : J + 1 = N := by simpa [nextWidth,hch] using hHW
    omega
  subst J
  have hhz : ∀ i, 2 ≤ i → i < m + 3 →
      nextColumns qh (N - 1) i = 0 := by
    intro i hi0 hi
    exact (hhcols i (by omega)).trans (hgz i hi0 hi)
  have hrun := actual_zero_run_predecessor (t - 2) (N - 1) m h
    (by omega) (by omega) hm hhcan hch hh0 hh1 hhz
  obtain ⟨hl,hr⟩ := hports (m + 3) (Nat.le_refl _)
  obtain ⟨hfA,hfB⟩ := row_middle (columnSum f N) m a b hp
  have hnextA : nextColumns qg N (m + 3) = a :=
    (hgcols (m + 3) (by omega)).trans hfA
  have hnextB : nextColumns qg N (m + 3 + 1) = b := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using
      (hgcols (m + 4) (by omega)).trans hfB
  have hreturn := nongrowth_return_pair qg N (m + 3) a b hag
    (by omega) hcg hl hr hnextA hnextB ha' hb'
  obtain ⟨hn,hcl,hcr,_hcri⟩ := hrun.2 (m + 2) (by omega) (by omega)
  have hprev : qh (m + 3 - 1) = 9 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hn
  have hlow : DecimalDigits.carry qh (m + 3) = 1 := by
    simpa only [show m + 2 + 1 = m + 3 by omega] using hcl
  have hhigh : DecimalDigits.carry qh (N - 1 - (m + 3) + 1) = 1 := by
    simpa only [show N - 1 - (m + 3) + 1 = N - 1 - (m + 2) by omega] using hcr
  have hvalue : ∀ x, (x = 2 ∨ x = 7) → qg (m + 3) = x →
      qh (m + 3) = x + 9 := by
    intro x hx hqx
    exact (overflow_return_after_nine qh (N - 1) (m + 3) x hah
      (by omega) (by omega) hch hprev hlow hhigh
      ((hhcols (m + 3) (by omega)).trans hqx) hx).1
  have hdelay := actual_delay_bounds qh (N - 1) (m + 3) hah (by omega) hch
  have hfollowing : nextColumns qh (N - 1) (m + 3 + 1) =
      qg (m + 3 + 1) := hhcols _ (by omega)
  rcases hreturn with h55 | h514 | h145 | h1414
  · have hv : qh (m + 3) = 11 := hvalue 2 (Or.inl rfl) h55.2.2.1
    have hb := hdelay.1 hv
    have hy := h55.2.2.2
    omega
  · have hv : qh (m + 3) = 11 := hvalue 2 (Or.inl rfl) h514.2.2.1
    have hb := hdelay.1 hv
    have hy := h514.2.2.2
    omega
  · have hv : qh (m + 3) = 16 := hvalue 7 (Or.inr rfl) h145.2.2.1
    have hb := hdelay.2 hv
    have hy := h145.2.2.2
    omega
  · have hv : qh (m + 3) = 16 := hvalue 7 (Or.inr rfl) h1414.2.2.1
    exact ⟨h1414.1,h1414.2.1,g,h,hgcan,hhcan,hcg,hch,hg0,hg1,hgz,
      hports,hrun.1,hrun.2,hv,hgcols,hhcols⟩

private theorem canonical_link (t K L : Nat) (e d : Nat → Nat)
    (ht : 0 < t)
    (he : Canonical (orbit 196 (t - 1)) e K)
    (hd : Canonical (orbit 196 t) d L) :
    nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 (t - 1)) e (columnSum e K) K
      he (fun _ _ => rfl)
  have htime : (t - 1) + 1 = t := by omega
  change Canonical (orbit 196 ((t - 1) + 1)) f
    (nextWidth (columnSum e K) K) at hnext
  rw [htime] at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hd
  rw [hW] at hrep hdigits
  refine ⟨hW,?_⟩
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

/-- In every remaining nonfull A0 case, the actual second predecessor
has the all-even returned pair, for every gap and every permitted width.
Both original ordinary links are explicit; the previous theorem retains
the two still older rows that force the return. -/
theorem actual_A0_fourteen_return
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) = middleRow m 14 14 ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) := by
  obtain ⟨e,he,hce,hsource,_hwidth⟩ :=
    ZeroGap196Strong.previous_A_prefix t L m 0 d
      (by omega) hcan (Or.inl rfl) (by omega) hp
  have hsource10 : wordPrefix (columnSum e L) (m + 5) =
      ZeroGapA.source m 10 := by
    rcases hsource with h | h
    · exact h.2
    · omega
  obtain ⟨f,hf,hcarry,hhead,hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix (t - 1) L m 10 e
      (by omega) hm (by omega) he (Or.inl rfl) hsource10
  rw [show (t - 1) - 1 = t - 2 by omega] at hf
  have hzero : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ZeroGapASecond.rowsZero m := by
    rcases hrows with h | h
    · exact h.2
    · omega
  obtain ⟨a,b,ha,hb,hrow⟩ :=
    actual_four_rows (t - 2) (L - 1) m f (by omega) hf hhead hzero
  obtain ⟨ha14,hb14,_history⟩ :=
    actual_return_fourteens (t - 2) (L - 1) m a b f
      (by omega) hm (by omega) hf ha hb hrow
  rw [ha14,hb14] at hrow
  have hlink1 := (canonical_link t L L e d (by omega) he hcan).2
  have hf' : Canonical (orbit 196 ((t - 1) - 1)) f (L - 1) := by
    simpa only [show (t - 1) - 1 = t - 2 by omega] using hf
  have hlink2 := (canonical_link (t - 1) (L - 1) L f e
    (by omega) hf' he).2
  exact ⟨e,f,he,hf,hce,hcarry,hsource10,hrow,hlink1,hlink2⟩

private theorem row_fourteen_covers_centre
    (q : Nat → Nat) (N m : Nat) (ha : Admissible N q)
    (hcover : N ≤ 2 * m + 10)
    (hp : wordPrefix q (m + 5) = middleRow m 14 14) :
    PaperEvenProfiles.AllEven q N := by
  have hlist : ∀ a ∈ middleRow m 14 14, a % 2 = 0 := by
    intro a h
    simp only [middleRow,List.mem_cons,List.mem_append,
      List.mem_replicate,List.not_mem_nil,or_false] at h
    omega
  have hlen : (middleRow m 14 14).length = m + 5 := by
    simp only [middleRow,List.length_cons,List.length_append,
      List.length_replicate,List.length_nil]
  have hhalf : ∀ i, i < m + 5 → q i % 2 = 0 := by
    intro i hi
    have hiw : i < (middleRow m 14 14).length := by omega
    have hv : (middleRow m 14 14)[i] % 2 = 0 :=
      hlist _ (List.mem_of_getElem (rfl :
        (middleRow m 14 14)[i] = (middleRow m 14 14)[i]))
    have hread := ZeroGapBWhole.prefix_value q (m + 5)
      (middleRow m 14 14) hp i hi
    rw [hread]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiw] using hv
  intro i hi
  by_cases hleft : i < m + 5
  · exact hhalf i hleft
  · have hr : N - 1 - i < m + 5 := by omega
    rw [ha.2.2.2.1 i hi]
    exact hhalf _ hr

/-- The three smallest nonfull A0 widths all force the SAME actual second
predecessor to be a palindrome. No palindrome is assumed for the target. -/
theorem actual_A0_small_interior_predecessor_palindrome
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hwide : 2 * m + 9 ≤ L) (hsmall : L ≤ 2 * m + 11)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) = middleRow m 14 14 ∧
      Palindrome (orbit 196 (t - 2)) := by
  obtain ⟨_e,f,_he,hf,_hce,hcf,_hsource,hrow,_hlink1,_hlink2⟩ :=
    actual_A0_fourteen_return t L m d ht hm hwide hcan hp
  have ha := canonical_admissible _ _ _ hf
  have hall := row_fourteen_covers_centre (columnSum f (L - 1))
    (L - 1) m ha (by omega) hrow
  have hhead := row_outer (columnSum f (L - 1)) m 14 14 hrow
  have hpal := ZeroGapAFirstHit.actual_even_high_head_palindrome
    (t - 2) (L - 1) f (by omega) hf hall (by omega)
  exact ⟨f,hf,hcf,hrow,hpal⟩

/-- The first-hit frontier retains a genuine interior beyond that return.
This strengthens the old nonfull A0 lower bound; it does not exclude the
remaining widths or alter the B and nongrowth alternatives. -/
theorem first_hit_A0_width
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    2 * m + 12 ≤ L := by
  by_cases hlarge : 2 * m + 12 ≤ L
  · exact hlarge
  · obtain ⟨_f,_hf,_hcarry,_hrow,hpal⟩ :=
      actual_A0_small_interior_predecessor_palindrome t L m d
        ht hm hwide (by omega) hcan hp
    exact False.elim (hfirst (t - 2) (by omega) hpal)

#print axioms actual_return_fourteens
#print axioms actual_A0_fourteen_return
#print axioms actual_A0_small_interior_predecessor_palindrome
#print axioms first_hit_A0_width

end Actual196AZeroNineRun
