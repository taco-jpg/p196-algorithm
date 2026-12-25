import P196.Direct196Nongrowth.FocusedTenIncomingDeepCases

namespace P196.Direct196Nongrowth.FocusedTenOlderRows
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def forcedRows : List (Word × Word) := [([18,7,4,5,2],[9,3,12,2,1]),([9,3,12,2,1],[4,11,15,10,10]),([18,7,4,5,11],[9,3,12,2,5]),([9,3,12,2,5],[4,11,15,10,12]),([18,16,13,5,2],[9,8,6,12,10]),([9,8,6,12,10],[4,14,2,16,4]),([4,14,2,16,4],[2,7,1,8,2]),([2,7,1,8,2],[1,3,10,13,10]),([18,16,13,5,11],[9,8,6,12,15]),([9,8,6,12,15],[4,14,2,16,7]),([4,14,2,16,7],[2,7,1,8,3]),([2,7,1,8,3],[1,3,10,13,11])]

theorem checked_forced_rows :
    forcedRows.all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
       item.1.length = 5 ∧ item.2.length = 5 ∧
       (item.2[0]! ≠ item.2[4]! ∨ item.2[1]! ≠ item.2[3]!) ∧
       (10 < item.1[0]! ∨ item.2[0]! ≤ 8))) = true := by
  decide

private theorem forced_row_spec (p s : Word)
    (hp : (p,s) ∈ forcedRows) :
    SevenColumn.prefixPredecessors p = [s] ∧
      p.length = 5 ∧ s.length = 5 ∧
      (s[0]! ≠ s[4]! ∨ s[1]! ≠ s[3]!) ∧
      (10 < p[0]! ∨ s[0]! ≤ 8) := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked_forced_rows) (p,s) hp)

theorem numeric_forced_nongrowth
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (hp : (p,s) ∈ forcedRows)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = s ∧
      carry (columnSum e W) W = 0 ∧ L = W := by
  obtain ⟨hrow,_hp5,_hs5,hne,htest⟩ := forced_row_spec p s hp
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  obtain ⟨f,hf,hrep⟩ := representation_next
    (orbit n (t-1)) e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hW5 : 5 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
      nextColumns q W 3,nextColumns q W 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
  have hmem : wordPrefix q 5 ∈ SevenColumn.prefixPredecessors p := by
    rw [← hcurrent,← hprefix]
    exact actual_mem_prefixPredecessors q W 5 ha (by decide) hW5
  have hsource : wordPrefix q 5 = s := by
    simpa only [hrow,List.mem_singleton] using hmem
  have hs0 := congrArg (fun w : Word => w[0]!) hsource
  have hs4 := congrArg (fun w : Word => w[4]!) hsource
  have hs1 := congrArg (fun w : Word => w[1]!) hsource
  have hs3 := congrArg (fun w : Word => w[3]!) hsource
  change q 0 = s[0]! at hs0
  change q 4 = s[4]! at hs4
  change q 1 = s[1]! at hs1
  change q 3 = s[3]! at hs3
  have hW6 : 6 ≤ W := by
    by_cases hwide : 6 ≤ W
    · exact hwide
    · have hW : W = 5 := by omega
      have hsym := ha.2.2.2.1 0 ha.1
      have h04 : q 0 = q 4 := by simpa only [hW] using hsym
      have hsym1 := ha.2.2.2.1 1 (by omega)
      have h13 : q 1 = q 3 := by simpa only [hW] using hsym1
      rcases hne with hne0 | hne1
      · exact False.elim (hne0 (hs0.symm.trans (h04.trans hs4)))
      · exact False.elim (hne1 (hs1.symm.trans (h13.trans hs3)))
  have hc0 := congrArg (fun w : Word => w[0]!) hcurrent
  change columnSum d L 0 = p[0]! at hc0
  have hout : nextColumns q W 0 = p[0]! :=
    (hagree 0 (by omega)).trans hc0
  have htestActual : 10 < nextColumns q W 0 ∨ q 0 ≤ 8 := by
    rcases htest with hlarge | hsmall
    · exact Or.inl (by simpa only [hout] using hlarge)
    · exact Or.inr (by simpa only [hs0] using hsmall)
  have hz : carry q W = 0 := by
    rcases htestActual with hlarge | hsmall
    · have hq := ha.2.2.1 0 ha.1
      have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
      have hone : carry q 1 = q 0 / 10 := rfl
      by_cases hzero : carry q W = 0
      · exact hzero
      · have hg : carry q W = 1 := by omega
        have hover := next_column_overflow_outer q W ha.1 hg
        omega
    · exact NormalizationBridge.outer_small_no_overflow q W ha hsmall
  have hLW : L = W := by simpa [nextWidth,hz] using hw.symm
  exact ⟨hW6,hsource,hz,hLW⟩

def twoCases : List (Word × Word × Word) := [([18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10]),([18,7,4,5,11],[9,3,12,2,5],[4,11,15,10,12])]

def fourCases : List (Word × Word × Word × Word × Word) := [([18,16,13,5,2],[9,8,6,12,10],[4,14,2,16,4],[2,7,1,8,2],[1,3,10,13,10]),([18,16,13,5,11],[9,8,6,12,15],[4,14,2,16,7],[2,7,1,8,3],[1,3,10,13,11])]

private theorem two_case_spec (p q r : Word) (hp : (p,q,r) ∈ twoCases) :
    (p,q) ∈ forcedRows ∧ (q,r) ∈ forcedRows := by
  have checked : twoCases.all (fun x => decide
      ((x.1,x.2.1) ∈ forcedRows ∧ (x.2.1,x.2.2) ∈ forcedRows)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,q,r) hp)

private theorem four_case_spec (p q r s z : Word)
    (hp : (p,q,r,s,z) ∈ fourCases) :
    (p,q) ∈ forcedRows ∧ (q,r) ∈ forcedRows ∧
      (r,s) ∈ forcedRows ∧ (s,z) ∈ forcedRows := by
  have checked : fourCases.all (fun x => decide
      ((x.1,x.2.1) ∈ forcedRows ∧
       (x.2.1,x.2.2.1) ∈ forcedRows ∧
       (x.2.2.1,x.2.2.2.1) ∈ forcedRows ∧
       (x.2.2.2.1,x.2.2.2.2) ∈ forcedRows)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,q,r,s,z) hp)

def TwoHistory (c e : Nat → Nat) (C W L : Nat) (q r : Word) : Prop :=
  6 ≤ C ∧ 6 ≤ W ∧
  wordPrefix (columnSum c C) 5 = r ∧ wordPrefix (columnSum e W) 5 = q ∧
  C = L ∧ W = L ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0

def FourHistory (a b c e : Nat → Nat) (A B C W L : Nat) (q r s z : Word) : Prop :=
  6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ W ∧
  wordPrefix (columnSum a A) 5 = z ∧ wordPrefix (columnSum b B) 5 = s ∧
  wordPrefix (columnSum c C) 5 = r ∧ wordPrefix (columnSum e W) 5 = q ∧
  A = L ∧ B = L ∧ C = L ∧ W = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0

theorem numeric_two_nongrowth
    (n t : Nat) (ht : 2 ≤ t)
    (c e d : Nat → Nat) (C W L : Nat)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r : Word) (hp : (p,q,r) ∈ twoCases)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    TwoHistory c e C W L q r := by
  obtain ⟨hrow1,hrow2⟩ := two_case_spec p q r hp
  obtain ⟨hW,hep,hce,hWL⟩ := numeric_forced_nongrowth
    n t (by omega) e d W L he hd hL p q hrow1 hcurrent
  have hct : Canonical (orbit n ((t-1)-1)) c C := by
    simpa only [show (t-1)-1 = t-2 by omega] using hc
  obtain ⟨hC,hcp,hcc,hCW⟩ := numeric_forced_nongrowth
    n (t-1) (by omega) c e C W hct he hW q r hrow2 hep
  exact ⟨hC,hW,hcp,hep,by omega,by omega,hcc,hce⟩

theorem numeric_four_nongrowth
    (n t : Nat) (ht : 4 ≤ t)
    (a b c e d : Nat → Nat) (A B C W L : Nat)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r s z : Word) (hp : (p,q,r,s,z) ∈ fourCases)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    FourHistory a b c e A B C W L q r s z := by
  obtain ⟨hrow1,hrow2,hrow3,hrow4⟩ := four_case_spec p q r s z hp
  obtain ⟨hW,hep,hce,hWL⟩ := numeric_forced_nongrowth
    n t (by omega) e d W L he hd hL
    p q hrow1 hcurrent
  have hct : Canonical (orbit n ((t-1)-1)) c C := by
    simpa only [show (t-1)-1 = t-2 by omega] using hc
  obtain ⟨hC,hcp,hcc,hCW⟩ := numeric_forced_nongrowth
    n (t-1) (by omega) c e C W hct he hW
    q r hrow2 hep
  have hbt : Canonical (orbit n ((t-2)-1)) b B := by
    simpa only [show (t-2)-1 = t-3 by omega] using hb
  obtain ⟨hB,hbp,hcb,hBC⟩ := numeric_forced_nongrowth
    n (t-2) (by omega) b c B C hbt hc hC
    r s hrow3 hcp
  have hat : Canonical (orbit n ((t-3)-1)) a A := by
    simpa only [show (t-3)-1 = t-4 by omega] using ha
  obtain ⟨hA,hap,hca,hAB⟩ := numeric_forced_nongrowth
    n (t-3) (by omega) a b A B hat hb hB
    s z hrow4 hbp
  exact ⟨hA,hB,hC,hW,hap,hbp,hcp,hep,
    by omega,by omega,by omega,by omega,hca,hcb,hcc,hce⟩

private theorem two_history_exists
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r : Word) (hp : (p,q,r) ∈ twoCases)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    ∃ (c : Nat → Nat) (C : Nat),
      Canonical (orbit n (t-2)) c C ∧ TwoHistory c e C W L q r := by
  obtain ⟨c,C,hc⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  exact ⟨c,C,hc,numeric_two_nongrowth n t ht c e d C W L
    hc he hd hL p q r hp hcurrent⟩

private theorem four_history_exists
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r s z : Word) (hp : (p,q,r,s,z) ∈ fourCases)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    ∃ (a b c : Nat → Nat) (A B C : Nat),
      Canonical (orbit n (t-4)) a A ∧
      Canonical (orbit n (t-3)) b B ∧ Canonical (orbit n (t-2)) c C ∧
      FourHistory a b c e A B C W L q r s z := by
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit n (t-4)) (orbit_positive n hn (t-4))
  obtain ⟨b,B,hb⟩ := canonical_exists (orbit n (t-3)) (orbit_positive n hn (t-3))
  obtain ⟨c,C,hc⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  exact ⟨a,b,c,A,B,C,ha,hb,hc,numeric_four_nongrowth n t ht a b c e d
    A B C W L ha hb hc he hd hL p q r s z hp hcurrent⟩

private theorem retained_prefix_cases
    (p s z w : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases)
    (hw : w ∈ options) :
    w.take 5 = [18,7,4,5,2] ∨ w.take 5 = [18,7,4,5,11] ∨
    w.take 5 = [18,16,13,5,2] ∨ w.take 5 = [18,16,13,5,11] := by
  have checked : FocusedTenIncomingDeepCases.focusedCases.all (fun item =>
    item.2.2.2.all (fun v => decide
      (v.take 5 = [18,7,4,5,2] ∨ v.take 5 = [18,7,4,5,11] ∨
       v.take 5 = [18,16,13,5,2] ∨ v.take 5 = [18,16,13,5,11]))) = true := by
    decide
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked) (p,s,z,options) hp)) w hw)

def OlderHistory (t : Nat) (e f : Nat → Nat) (E F : Nat) : Prop :=
  (∃ (q r : Word) (c : Nat → Nat) (C : Nat),
    (wordPrefix (columnSum f F) 5,q,r) ∈ twoCases ∧
    Canonical (orbit 196 (t-5)) c C ∧ TwoHistory c e C E F q r) ∨
  (∃ (q r u v : Word) (a b c : Nat → Nat) (A B C : Nat),
    (wordPrefix (columnSum f F) 5,q,r,u,v) ∈ fourCases ∧
    Canonical (orbit 196 (t-7)) a A ∧ Canonical (orbit 196 (t-6)) b B ∧
    Canonical (orbit 196 (t-5)) c C ∧ FourHistory a b c e A B C E F q r u v)

private theorem actual_older_history_of_prefix
    (t : Nat) (ht : 7 ≤ t)
    (e f : Nat → Nat) (E F : Nat)
    (he : Canonical (orbit 196 (t-4)) e E)
    (hf : Canonical (orbit 196 (t-3)) f F) (hF : 6 ≤ F)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases)
    (hfp : wordPrefix (columnSum f F) 6 ∈ options) :
    OlderHistory t e f E F := by
  have het : Canonical (orbit 196 ((t-3)-1)) e E := by
    simpa only [show (t-3)-1 = t-4 by omega] using he
  have hcases := retained_prefix_cases p s z (wordPrefix (columnSum f F) 6)
    options hp hfp
  rcases hcases with hprefix | hprefix | hprefix | hprefix
  · change wordPrefix (columnSum f F) 5 = [18,7,4,5,2] at hprefix
    have hrow : (wordPrefix (columnSum f F) 5,[9,3,12,2,1],[4,11,15,10,10]) ∈ twoCases := by
      simpa only [hprefix] using
        (show ([18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10]) ∈ twoCases by decide)
    obtain ⟨c,C,hc,hh⟩ := two_history_exists
      196 (t-3) (by decide) (by omega) e f E F het hf hF
      (wordPrefix (columnSum f F) 5) [9,3,12,2,1] [4,11,15,10,10] hrow rfl
    refine Or.inl ⟨[9,3,12,2,1],[4,11,15,10,10],c,C,hrow,?_,hh⟩
    simpa only [show (t-3)-2 = t-5 by omega] using hc
  · change wordPrefix (columnSum f F) 5 = [18,7,4,5,11] at hprefix
    have hrow : (wordPrefix (columnSum f F) 5,[9,3,12,2,5],[4,11,15,10,12]) ∈ twoCases := by
      simpa only [hprefix] using
        (show ([18,7,4,5,11],[9,3,12,2,5],[4,11,15,10,12]) ∈ twoCases by decide)
    obtain ⟨c,C,hc,hh⟩ := two_history_exists
      196 (t-3) (by decide) (by omega) e f E F het hf hF
      (wordPrefix (columnSum f F) 5) [9,3,12,2,5] [4,11,15,10,12] hrow rfl
    refine Or.inl ⟨[9,3,12,2,5],[4,11,15,10,12],c,C,hrow,?_,hh⟩
    simpa only [show (t-3)-2 = t-5 by omega] using hc
  · change wordPrefix (columnSum f F) 5 = [18,16,13,5,2] at hprefix
    have hrow : (wordPrefix (columnSum f F) 5,[9,8,6,12,10],[4,14,2,16,4],[2,7,1,8,2],[1,3,10,13,10]) ∈ fourCases := by
      simpa only [hprefix] using
        (show ([18,16,13,5,2],[9,8,6,12,10],[4,14,2,16,4],[2,7,1,8,2],[1,3,10,13,10]) ∈ fourCases by decide)
    obtain ⟨a,b,c,A,B,C,ha,hb,hc,hh⟩ := four_history_exists
      196 (t-3) (by decide) (by omega) e f E F het hf hF
      (wordPrefix (columnSum f F) 5) [9,8,6,12,10] [4,14,2,16,4] [2,7,1,8,2] [1,3,10,13,10] hrow rfl
    refine Or.inr ⟨[9,8,6,12,10],[4,14,2,16,4],[2,7,1,8,2],[1,3,10,13,10],a,b,c,A,B,C,hrow,?_,?_,?_,hh⟩
    · simpa only [show (t-3)-4 = t-7 by omega] using ha
    · simpa only [show (t-3)-3 = t-6 by omega] using hb
    · simpa only [show (t-3)-2 = t-5 by omega] using hc
  · change wordPrefix (columnSum f F) 5 = [18,16,13,5,11] at hprefix
    have hrow : (wordPrefix (columnSum f F) 5,[9,8,6,12,15],[4,14,2,16,7],[2,7,1,8,3],[1,3,10,13,11]) ∈ fourCases := by
      simpa only [hprefix] using
        (show ([18,16,13,5,11],[9,8,6,12,15],[4,14,2,16,7],[2,7,1,8,3],[1,3,10,13,11]) ∈ fourCases by decide)
    obtain ⟨a,b,c,A,B,C,ha,hb,hc,hh⟩ := four_history_exists
      196 (t-3) (by decide) (by omega) e f E F het hf hF
      (wordPrefix (columnSum f F) 5) [9,8,6,12,15] [4,14,2,16,7] [2,7,1,8,3] [1,3,10,13,11] hrow rfl
    refine Or.inr ⟨[9,8,6,12,15],[4,14,2,16,7],[2,7,1,8,3],[1,3,10,13,11],a,b,c,A,B,C,hrow,?_,?_,?_,hh⟩
    · simpa only [show (t-3)-4 = t-7 by omega] using ha
    · simpa only [show (t-3)-3 = t-6 by omega] using hb
    · simpa only [show (t-3)-2 = t-5 by omega] using hc

theorem actual196_older_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ FocusedTenIncomingDeepCases.currentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    14 ≤ L ∧ 21 ≤ t ∧ 2*L ≤ t+7 ∧ t+20 ≤ 4*L ∧
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit 196 (t-4)) e E ∧ Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧ Canonical (orbit 196 (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases ∧ FocusedTenIncomingDeepCases.History e f j k E F J K L s z options ∧
        OlderHistory t e f E F := by
  obtain ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
      hselected,hhistory⟩ :=
    FocusedTenIncomingDeepCases.actual196_history t d L hd hL p s zs hp hcurrent
  have hkeep := hhistory
  obtain ⟨_hE,hF,_hJ,_hK,_he0,_hf0,hfp,_hrest⟩ := hhistory
  have holder := actual_older_history_of_prefix t (by omega) e f E F
    he hf hF p s z options hselected hfp
  exact ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
    hselected,hkeep,holder⟩

#print axioms checked_forced_rows
#print axioms numeric_forced_nongrowth
#print axioms numeric_two_nongrowth
#print axioms numeric_four_nongrowth
#print axioms actual196_older_history
end P196.Direct196Nongrowth.FocusedTenOlderRows
