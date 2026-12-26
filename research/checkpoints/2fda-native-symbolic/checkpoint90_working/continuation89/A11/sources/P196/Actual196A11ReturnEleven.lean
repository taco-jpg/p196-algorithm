import P196.Actual196AZeroNineRun

/-!
The actual A11 branch retains four genuine predecessors. Its second
predecessor has the prefix [14,14,0^(m+1),5,9]. The two still earlier
rows force head16, the same run of nines, and return11. Every use of
an actual-prefix certificate remains attached to a canonical orbit row.
-/

namespace Actual196A11ReturnEleven

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth CarryHistory
open SevenColumnProjection NormalizationBridge Direct196Overflow
open Actual196AZeroNineRun

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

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

private theorem actual_eleven_middle
    (t N m : Nat) (f : Nat → Nat) (ht : 100 ≤ t)
    (hcan : Canonical (orbit 196 t) f N)
    (hhead : columnSum f N 0 = 14)
    (hrows : wordPrefix (columnSum f N) (m + 5) ∈
      ZeroGapASecond.rowsEleven m) :
    wordPrefix (columnSum f N) (m + 5) = middleRow m 5 9 := by
  let q := columnSum f N
  change q 0 = 14 at hhead
  change wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsEleven m at hrows
  simp [ZeroGapASecond.rowsEleven,ZeroGapASecond.join] at hrows
  rcases hrows with h0 | h1 | h2
  · have hv : q 0 = 2 := by
      simpa using ZeroGapBWhole.prefix_value q (m + 5) _ h0 0 (by omega)
    omega
  · have hp := row_three q m 5 0 5 9 h1
    exact False.elim (actual_fourteen_five_zero_impossible t N f ht hcan hp)
  · simpa only [middleRow,List.replicate_succ] using h2

private theorem nongrowth_five_zero_ports
    (q : Nat → Nat) (N i : Nat) (ha : Admissible N q) (hi : i < N)
    (hg : DecimalDigits.carry q N = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (N - i) = 0)
    (hout : nextColumns q N i = 5) : q i = 2 := by
  have hp := folded_carry_transition q N i hi ha.2.2.2.1
  have he := next_column_no_overflow q N i hi ha.2.2.2.1 hg
  have hb := carry_bounded q N ha.2.2.1 (N - 1 - i) (by omega)
  rw [hl,hh] at hp he
  rw [hout] at he
  simp only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] at hp he
  have hc : DecimalDigits.carry q (i + 1) = 0 := by omega
  rw [hc] at he
  omega

theorem middle_return_eleven
    (t N m : Nat) (f : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m) (hfit : m + 6 ≤ N)
    (hcan : Canonical (orbit 196 t) f N)
    (hp : wordPrefix (columnSum f N) (m + 5) = middleRow m 5 9) :
    ∃ g h : Nat → Nat,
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
      columnSum h (N - 1) (m + 3) = 11 ∧
      (∀ i, i < N → nextColumns (columnSum g N) N i = columnSum f N i) ∧
      (∀ i, i < N →
        nextColumns (columnSum h (N - 1)) (N - 1) i = columnSum g N i) := by
  let a : Nat := 5
  let b : Nat := 9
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
  have hnextA : nextColumns qg N (m + 3) = 5 :=
    (hgcols (m + 3) (by omega)).trans
      (row_middle (columnSum f N) m 5 9 hp).1
  have htwo : qg (m + 3) = 2 :=
    nongrowth_five_zero_ports qg N (m + 3) hag (by omega) hcg hl hr hnextA
  obtain ⟨hn,hcl,hcr,_hcri⟩ := hrun.2 (m + 2) (by omega) (by omega)
  have hprev : qh (m + 3 - 1) = 9 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hn
  have hlow : DecimalDigits.carry qh (m + 3) = 1 := by
    simpa only [show m + 2 + 1 = m + 3 by omega] using hcl
  have hhigh : DecimalDigits.carry qh (N - 1 - (m + 3) + 1) = 1 := by
    simpa only [show N - 1 - (m + 3) + 1 = N - 1 - (m + 2) by omega] using hcr
  have hv : qh (m + 3) = 11 :=
    (overflow_return_after_nine qh (N - 1) (m + 3) 2 hah
      (by omega) (by omega) hch hprev hlow hhigh
      ((hhcols (m + 3) (by omega)).trans htwo) (Or.inl rfl)).1
  exact ⟨g,h,hgcan,hhcan,hcg,hch,hg0,hg1,hgz,hports,hrun.1,hrun.2,hv,hgcols,hhcols⟩

theorem actual_A11_return_eleven
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 11) :
    ∃ e f g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      DecimalDigits.carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      DecimalDigits.carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) = middleRow m 5 9 ∧
      columnSum g (L - 1) 0 = 7 ∧ columnSum g (L - 1) 1 = 7 ∧
      (∀ i, 2 ≤ i → i < m + 3 → columnSum g (L - 1) i = 0) ∧
      columnSum h (L - 2) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 → columnSum h (L - 2) i = 9) ∧
      columnSum h (L - 2) (m + 3) = 11 ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) i = columnSum f (L - 1) i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) i = columnSum g (L - 1) i) := by
  obtain ⟨e,he,hce,hsource,_hwidth⟩ :=
    ZeroGap196Strong.previous_A_prefix t L m 11 d
      (by omega) hcan (Or.inr rfl) (by omega) hp
  have hsource15 : wordPrefix (columnSum e L) (m + 5) =
      ZeroGapA.source m 15 := by
    rcases hsource with hz | hh
    · omega
    · exact hh.2
  obtain ⟨f,hf,hcf,hhead,hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix (t - 1) L m 15 e
      (by omega) hm (by omega) he (Or.inr rfl) hsource15
  rw [show (t - 1) - 1 = t - 2 by omega] at hf
  have heleven : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ZeroGapASecond.rowsEleven m := by
    rcases hrows with hz | hh
    · omega
    · exact hh.2
  have hmid := actual_eleven_middle (t - 2) (L - 1) m f
    (by omega) hf hhead heleven
  obtain ⟨g,h,hg,hh,hcg,hch,hg0,hg1,hgz,_hports,hh0,hrun,hret,hs3,hs4⟩ :=
    middle_return_eleven (t - 2) (L - 1) m f
      (by omega) hm (by omega) hf hmid
  have hw : L - 1 - 1 = L - 2 := by omega
  have ht3 : t - 2 - 1 = t - 3 := by omega
  have ht4 : t - 2 - 2 = t - 4 := by omega
  simp only [hw,ht3,ht4] at hg hh hch hh0 hrun hret hs4
  have hs1 := (canonical_link t L L e d (by omega) he hcan).2
  have hf' : Canonical (orbit 196 ((t - 1) - 1)) f (L - 1) := by
    simpa only [show (t - 1) - 1 = t - 2 by omega] using hf
  have hs2 := (canonical_link (t - 1) (L - 1) L f e
    (by omega) hf' he).2
  exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,hsource15,hmid,hg0,hg1,hgz,
    hh0,(fun i hi hj => (hrun i hi hj).1),hret,hs1,hs2,hs3,hs4⟩

theorem actual_A11_earlier_eleven
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 11) :
    ∃ h : Nat → Nat,
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      columnSum h (L - 2) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 → columnSum h (L - 2) i = 9) ∧
      columnSum h (L - 2) (m + 3) = 11 := by
  obtain ⟨_e,_f,_g,h,_he,_hf,_hg,hh,_ce,_cf,_cg,_ch,_se,_sf,_g0,_g1,_gz,
    h0,hn,hr,_s1,_s2,_s3,_s4⟩ :=
    actual_A11_return_eleven t L m d ht hm hwide hcan hp
  exact ⟨h,hh,h0,hn,hr⟩

end Actual196A11ReturnEleven

#print axioms Actual196A11ReturnEleven.middle_return_eleven
#print axioms Actual196A11ReturnEleven.actual_A11_return_eleven
#print axioms Actual196A11ReturnEleven.actual_A11_earlier_eleven
