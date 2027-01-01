import P196.CarrySwitchRunNormalize
import P196.CarrySwitchPhysicalSeeds
import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-! Complete original paired output of arbitrary positive coefficient runs.
Both carry inlets, the overflow delay, the true center, and the actual terminal
remain literal. No edited word is asserted to occur on the original orbit. -/
namespace N152CarrySeparation.CarrySwitchRunPairing
open Agent109 PaperThreeRun
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The accepted list normalizers have identical digits and exit carry. -/
theorem norm_digits_exit (A : List Nat) (e : Nat) :
    norm A e = (N152CarrySeparation.digits A e, exitCarry A e) := by
  induction A generalizing e with
  | nil => rfl
  | cons a A ih =>
      simp only [norm, N152CarrySeparation.digits, exitCarry, ih]

private theorem digits_run (a m e : Nat) (ha : a ≤ 18) (he : e ≤ 1) :
    N152CarrySeparation.digits (List.replicate (m+1) a) e =
      (a+e)%10 :: List.replicate m (blockDigit a e) := by
  have h := congrArg Prod.fst (norm_run a m e ha he)
  simpa only [norm_digits_exit] using h

private theorem exit_run (a m e : Nat) (ha : a ≤ 18) (he : e ≤ 1) :
    exitCarry (List.replicate (m+1) a) e = blockCarry a e := by
  have h := congrArg Prod.snd (norm_run a m e ha he)
  simpa only [norm_digits_exit] using h

private theorem block_carry_bound (a e : Nat) (ha : a ≤ 18) (he : e ≤ 1) :
    blockCarry a e ≤ 1 := by
  unfold blockCarry
  omega

private theorem block_carry_stable (a e : Nat) (ha : a ≤ 18) (he : e ≤ 1) :
    blockCarry a (blockCarry a e) = blockCarry a e := by
  by_cases hLow : a ≤ 8
  · have hz : blockCarry a e = 0 := by unfold blockCarry; omega
    rw [hz]
    unfold blockCarry
    omega
  · by_cases hNine : a = 9
    · subst a
      have hi : blockCarry 9 e = e := by unfold blockCarry; omega
      simpa only [hi]
    · have ho : blockCarry a e = 1 := by unfold blockCarry; omega
      rw [ho]
      unfold blockCarry
      omega

private theorem block_digit_stable (a e : Nat) (ha : a ≤ 18) (he : e ≤ 1) :
    blockDigit a (blockCarry a e) = blockDigit a e := by
  unfold blockDigit
  rw [block_carry_stable a e ha he]

/-- The no-growth output keeps both boundary emissions, including m=0. -/
theorem aligned_run (a m l h : Nat) (ha : a ≤ 18)
    (hl : l ≤ 1) (hh : h ≤ 1) :
    aligned (List.replicate (m+2) a) l h =
      ((a+l)%10 + blockDigit a h) ::
        (List.replicate m (blockDigit a l + blockDigit a h) ++
          [blockDigit a l + (a+h)%10]) := by
  unfold aligned
  rw [List.reverse_replicate, digits_run a (m+1) l ha hl,
    digits_run a (m+1) h ha hh, List.reverse_cons,
    List.reverse_replicate]
  have hRight : List.replicate (m+1) (blockDigit a h) ++ [(a+h)%10] =
      blockDigit a h :: (List.replicate m (blockDigit a h) ++ [(a+h)%10]) := by
    rw [List.replicate_succ, List.cons_append]
  rw [hRight, List.zipWith_cons_cons, List.replicate_succ',
    List.zipWith_append (by simp only [List.length_replicate])]
  simp only [List.zipWith_replicate, Nat.min_self,
    List.zipWith_cons_cons, List.zipWith_nil_left]

/-- Overflow pairs low digits with a one-position delayed high word. -/
def shifted (A : List Nat) (l h delay : Nat) : List Nat :=
  List.zipWith (·+·) (N152CarrySeparation.digits A l)
    (delay :: (N152CarrySeparation.digits A.reverse h).reverse)

private theorem shifted_cons (a : Nat) (A : List Nat) (l h delay : Nat) :
    shifted (a::A) l h delay =
      ((a+l)%10+delay) ::
        shifted A ((a+l)/10) h ((a+exitCarry A.reverse h)%10) := by
  simp only [shifted, N152CarrySeparation.digits, List.reverse_cons,
    digits_append, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append,
    List.zipWith_cons_cons]

/-- The overflow block retains its entering and exiting delay.
Its arbitrary following word is not discarded. -/
theorem shifted_run_append (a m : Nat) (B : List Nat) (l h delay : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1) (hb : exitCarry B.reverse h ≤ 1) :
    shifted (List.replicate (m+1) a ++ B) l h delay =
      ((a+l)%10+delay) ::
        (List.replicate m
          (blockDigit a l + blockDigit a (exitCarry B.reverse h)) ++
          shifted B (blockCarry a l) h
            ((a+exitCarry B.reverse h)%10)) := by
  induction m generalizing l delay with
  | zero =>
      simp only [List.replicate_succ, List.replicate_zero,
        List.nil_append, List.cons_append, shifted_cons, blockCarry]
  | succ m ih =>
      have hExit :
          exitCarry (List.replicate (m+1) a ++ B).reverse h =
            blockCarry a (exitCarry B.reverse h) := by
        rw [List.reverse_append, List.reverse_replicate, exit_append,
          exit_run a m (exitCarry B.reverse h) ha hb]
      have hc : blockCarry a l ≤ 1 := block_carry_bound a l ha hl
      have hTail := ih (blockCarry a l)
        (blockDigit a (exitCarry B.reverse h)) hc
      rw [List.replicate_succ, List.cons_append, shifted_cons, hExit]
      change ((a+l)%10+delay) ::
        shifted (List.replicate (m+1) a ++ B)
          (blockCarry a l) h (blockDigit a (exitCarry B.reverse h)) = _
      rw [hTail, block_carry_stable a l ha hl,
        block_digit_stable a l ha hl]
      simp only [List.replicate_succ, List.cons_append, blockDigit]

private theorem expand_bounded (rs : List Run)
    (h : ∀ r ∈ rs, r.1 ≤ 18) :
    ∀ a ∈ expand rs, a ≤ 18 := by
  induction rs with
  | nil => intro a ha; exact False.elim (List.not_mem_nil ha)
  | cons r rs ih =>
      rcases r with ⟨b,n⟩
      intro a ha
      change a ∈ List.replicate n b ++ expand rs at ha
      rcases List.mem_append.mp ha with ha | ha
      · have he : a = b := List.eq_of_mem_replicate ha
        rw [he]
        exact h (b,n) List.mem_cons_self
      · exact ih (fun r hr => h r (List.mem_cons_of_mem (b,n) hr)) a ha

private theorem exit_runs (rs : List Run) (e : Nat)
    (hp : Positive rs) (h : ∀ r ∈ rs, r.1 ≤ 18) (he : e ≤ 1) :
    exitCarry (expand rs) e = labelExit (rs.map Prod.fst) e := by
  have hx := congrArg Prod.snd (norm_runs rs e hp h he)
  simpa only [norm_digits_exit] using hx

private theorem exit_reverse_runs (rs : List Run) (e : Nat)
    (hp : Positive rs) (h : ∀ r ∈ rs, r.1 ≤ 18) (he : e ≤ 1) :
    exitCarry (expand rs).reverse e =
      labelExit (rs.map Prod.fst).reverse e := by
  have hp' : Positive rs.reverse := by
    intro r hr
    exact hp r (List.mem_reverse.mp hr)
  have h' : ∀ r ∈ rs.reverse, r.1 ≤ 18 := by
    intro r hr
    exact h r (List.mem_reverse.mp hr)
  have hx := exit_runs rs.reverse e hp' h' he
  simpa only [expand_reverse, List.map_reverse] using hx

/-- All lengths are the literal input lengths.
A singleton F block has one emission, not overlapping boundary copies. -/
def runBlock (a n l b delay growth : Nat) : List Nat :=
  if n = 0 then []
  else if growth = 0 then
    if n = 1 then [(a+l)%10+(a+b)%10]
    else ((a+l)%10+blockDigit a b) ::
      (List.replicate (n-2) (blockDigit a l+blockDigit a b) ++
        [blockDigit a l+(a+b)%10])
  else ((a+l)%10+delay) ::
    List.replicate (n-1) (blockDigit a l+blockDigit a b)

/-- The high inlet of each block is derived from the complete remaining
label word. Its actual low exit and reflected final digit enter the tail. -/
def runOutput : List Run → Nat → Nat → Nat → Nat → List Nat
  | [], _, _, _, _ => []
  | (a,n)::rs, l, h, delay, growth =>
      let b := labelExit (rs.map Prod.fst).reverse h
      runBlock a n l b delay growth ++
        runOutput rs (blockCarry a l) h ((a+b)%10) growth

def pairedScan (A : List Nat) (l h delay growth : Nat) : List Nat :=
  if growth = 0 then aligned A l h else shifted A l h delay

theorem pairedScan_runs (rs : List Run) (l h delay growth : Nat)
    (hp : Positive rs) (hLetters : ∀ r ∈ rs, r.1 ≤ 18)
    (hl : l ≤ 1) (hh : h ≤ 1) :
    pairedScan (expand rs) l h delay growth = runOutput rs l h delay growth := by
  induction rs generalizing l delay with
  | nil => simp only [expand, pairedScan, aligned, shifted,
      N152CarrySeparation.digits, List.reverse_nil,
      List.zipWith_nil_left, ite_self, runOutput]
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      have hn : 0 < n := hp (a,n) List.mem_cons_self
      have ha : a ≤ 18 := hLetters (a,n) List.mem_cons_self
      have hpTail : Positive rs :=
        fun r hr => hp r (List.mem_cons_of_mem (a,n) hr)
      have hTail : ∀ r ∈ rs, r.1 ≤ 18 :=
        fun r hr => hLetters r (List.mem_cons_of_mem (a,n) hr)
      let b := exitCarry (expand rs).reverse h
      have hb : b ≤ 1 := exit_bound (expand rs).reverse h hh
        (fun x hx => expand_bounded rs hTail x (List.mem_reverse.mp hx))
      have hbLabels : b = labelExit (rs.map Prod.fst).reverse h :=
        exit_reverse_runs rs h hpTail hTail hh
      have hc : blockCarry a l ≤ 1 := block_carry_bound a l ha hl
      have hNext := ih (blockCarry a l) ((a+b)%10) hpTail hTail hc
      have hOutput : runOutput ((a,n)::rs) l h delay growth =
          runBlock a n l b delay growth ++
            runOutput rs (blockCarry a l) h ((a+b)%10) growth := by
        simp only [runOutput, ← hbLabels]
      rw [hOutput]
      cases n with
      | zero => omega
      | succ m =>
          have hN : m+1 ≠ 0 := by omega
          by_cases hg : growth = 0
          · simp only [pairedScan, if_pos hg] at hNext ⊢
            rw [expand, aligned_append, exit_run a m l ha hl]
            change aligned (List.replicate (m+1) a) l b ++
              aligned (expand rs) (blockCarry a l) h = _
            rw [hNext]
            have hBlock : aligned (List.replicate (m+1) a) l b =
                runBlock a (m+1) l b delay growth := by
              cases m with
              | zero =>
                  simp only [List.replicate_succ, List.replicate_zero,
                    aligned_cons, List.reverse_nil, exitCarry, aligned,
                    N152CarrySeparation.digits, List.zipWith_nil_left,
                    runBlock, Nat.one_ne_zero, if_false, if_pos hg, ite_true]
              | succ m =>
                  have hN0 : m+2 ≠ 0 := by omega
                  have hN1 : m+2 ≠ 1 := by omega
                  simpa only [runBlock, if_neg hN0, if_pos hg, if_neg hN1,
                    Nat.add_sub_cancel] using aligned_run a m l b ha hl hb
            rw [hBlock]
          · simp only [pairedScan, if_neg hg] at hNext ⊢
            rw [expand, shifted_run_append a m (expand rs) l h delay ha hl hb]
            change ((a+l)%10+delay) ::
              (List.replicate m (blockDigit a l+blockDigit a b) ++
                shifted (expand rs) (blockCarry a l) h ((a+b)%10)) = _
            rw [hNext]
            simp only [runBlock, if_neg hN, if_neg hg,
              Nat.add_sub_cancel, List.cons_append]

private theorem digits_get (A : List Nat) (e i : Nat) (hi : i < A.length) :
    (N152CarrySeparation.digits A e)[i]'(by simpa only [digits_length] using hi) =
      (A[i] + exitCarry (A.take i) e)%10 := by
  induction A generalizing e i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a A ih =>
      cases i with
      | zero => rfl
      | succ i =>
          exact ih ((a+e)/10) i (by simp only [List.length_cons] at hi; omega)

private theorem physical_low_digits (q : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L q) :
    N152CarrySeparation.digits (halfWord q L) 0 =
      List.ofFn (fun i : Fin (L/2) => DecimalDigits.output q i.val) := by
  have hp := physical_carry_tracks q L ha.2.2.2.1
  apply List.ext_getElem
  · simp only [digits_length, hp.half_length, List.length_ofFn]
  · intro i hi hj
    have hiA : i < (halfWord q L).length := by
      simpa only [digits_length] using hi
    have hiM : i < L/2 := by simpa only [List.length_ofFn] using hj
    rw [digits_get (halfWord q L) 0 i hiA,
      hp.low_prefix i (by omega)]
    simp only [halfWord, coefficientWord, List.getElem_ofFn,
      DecimalDigits.output]

private theorem physical_high_digit (q : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L q) (i : Nat) (hi : i < L/2) :
    ((N152CarrySeparation.digits (halfWord q L).reverse
      (exitCarry (halfWord q L ++ centerWord q L) 0)).reverse)[i]'(
        by simpa only [List.length_reverse, digits_length, halfWord,
          coefficientWord, List.length_ofFn] using hi) =
      (q i + DecimalDigits.carry q (L-1-i))%10 := by
  let A := halfWord q L
  let h := exitCarry (A ++ centerWord q L) 0
  let j := L/2-1-i
  have hp := physical_carry_tracks q L ha.2.2.2.1
  have hLength : A.length = L/2 := hp.half_length
  have hj : j < A.reverse.length := by
    simp only [List.length_reverse, hLength]
    dsimp only [j]
    omega
  have hiRev : i <
      (N152CarrySeparation.digits A.reverse h).reverse.length := by
    simpa only [List.length_reverse, digits_length, hLength] using hi
  have hReverse :
      ((N152CarrySeparation.digits A.reverse h).reverse)[i] =
        (N152CarrySeparation.digits A.reverse h)[j]'(
          by simpa only [digits_length] using hj) := by
    simpa only [digits_length, List.length_reverse, hLength, j] using
      (List.getElem_reverse hiRev)
  have hLetter : (A.reverse)[j] = q i := by
    rw [List.getElem_reverse]
    have hIndex : A.length-1-j = i := by
      rw [hLength]
      dsimp only [j]
      omega
    rw [hIndex]
    simp only [A, halfWord, coefficientWord, List.getElem_ofFn]
  have hCarry :
      exitCarry (A.reverse.take j) h = DecimalDigits.carry q (L-1-i) := by
    have hc := hp.high_prefix (i+1) (by omega)
    change exitCarry (A.reverse.take (L/2-(i+1))) h =
      DecimalDigits.carry q (L-(i+1)) at hc
    have hJ : L/2-(i+1) = j := by dsimp only [j]; omega
    have hIndex : L-(i+1) = L-1-i := by omega
    simpa only [hJ, hIndex] using hc
  change ((N152CarrySeparation.digits A.reverse h).reverse)[i] = _
  rw [hReverse, digits_get A.reverse h j hj, hLetter, hCarry]

private theorem physical_high_digits (q : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L q) :
    (N152CarrySeparation.digits (halfWord q L).reverse
      (exitCarry (halfWord q L ++ centerWord q L) 0)).reverse =
      List.ofFn (fun i : Fin (L/2) =>
        (q i.val + DecimalDigits.carry q (L-1-i.val))%10) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, digits_length, halfWord,
      coefficientWord, List.length_ofFn]
  · intro i hi hj
    have hiM : i < L/2 := by simpa only [List.length_ofFn] using hj
    simpa only [List.getElem_ofFn] using physical_high_digit q L ha i hiM

/-- The two list scans equal the original physical emissions before the
separate terminal contribution. The high inlet includes the true center. -/
theorem physical_pairing (q : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L q) :
    pairedScan (halfWord q L) 0
      (exitCarry (halfWord q L ++ centerWord q L) 0)
      (DecimalDigits.carry q L) (DecimalDigits.carry q L) =
      List.ofFn (fun i : Fin (L/2) => FoldedDecimal.nextColumns q L i.val) := by
  by_cases hg : DecimalDigits.carry q L = 0
  · rw [pairedScan, if_pos hg, aligned,
      physical_low_digits q L ha, physical_high_digits q L ha]
    apply List.ext_getElem
    · simp only [List.length_zipWith, List.length_ofFn, Nat.min_self]
    · intro i hi hj
      have hiM : i < L/2 := by simpa only [List.length_ofFn] using hj
      simp only [List.getElem_zipWith, List.getElem_ofFn, DecimalDigits.output]
      exact (FoldedDecimal.folded_emission_no_overflow q L i
        (by omega) ha.2.2.2.1 hg).symm
  · have hb : DecimalDigits.carry q L ≤ 1 :=
      DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have hg1 : DecimalDigits.carry q L = 1 := by omega
    rw [pairedScan, if_neg hg, shifted,
      physical_low_digits q L ha, physical_high_digits q L ha]
    apply List.ext_getElem
    · simp only [List.length_zipWith, List.length_cons, List.length_ofFn]
      omega
    · intro i hi hj
      have hiM : i < L/2 := by simpa only [List.length_ofFn] using hj
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      cases i with
      | zero =>
          have he := FoldedDecimal.folded_emission_overflow q L 0
            (by omega) hg1
          have hd : DecimalDigits.extended q L L = 1 := by
            simp only [DecimalDigits.extended, Nat.lt_irrefl, if_false, hg1]
          simpa only [List.getElem_cons_zero, DecimalDigits.output,
            Nat.sub_zero, hd, hg1] using he.symm
      | succ i =>
          have he := FoldedDecimal.folded_emission_overflow q L (i+1)
            (by omega) hg1
          have hd := FoldedDecimal.folded_delay_update q L i
            (by omega) ha.2.2.2.1
          rw [hd] at he
          simpa only [List.getElem_cons_succ, List.getElem_ofFn,
            DecimalDigits.output] using he.symm

private theorem labels_bounded_of_expand (rs : List Run)
    (hp : Positive rs) (h : ∀ a ∈ expand rs, a ≤ 18) :
    ∀ r ∈ rs, r.1 ≤ 18 := by
  induction rs with
  | nil => intro r hr; exact False.elim (List.not_mem_nil hr)
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      have hn : 0 < n := hp (a,n) List.mem_cons_self
      have ha : a ≤ 18 := by
        apply h a
        change a ∈ List.replicate n a ++ expand rs
        exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
      have hpTail : Positive rs :=
        fun r hr => hp r (List.mem_cons_of_mem (a,n) hr)
      have hTail : ∀ x ∈ expand rs, x ≤ 18 :=
        fun x hx => h x (List.mem_append_right _ hx)
      intro r hr
      rcases List.mem_cons.mp hr with he | hr
      · subst r
        exact ha
      · exact ih hpTail hTail r hr

/-- A complete original one-step word identity for ANY positive run list.
The overflow is the actual final carry. The center inlet contains the true
input center. The original terminal extra pair and output center are retained. -/
theorem original_complete_run_expansion
    (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q)
    (rs : List Run) (hp : Positive rs) (hExpand : expand rs = halfWord q L) :
    foldPrefix (FoldedDecimal.nextWidth q L) (FoldedDecimal.nextColumns q L) =
      ⟨runOutput rs 0 (exitCarry (halfWord q L ++ centerWord q L) 0)
          (DecimalDigits.carry q L) (DecimalDigits.carry q L) ++
        (terminalExtra (actualState L q (L/2)) (inputCenter L q)).toList,
       terminalCenter (actualState L q (L/2)) (inputCenter L q)⟩ := by
  let h := exitCarry (halfWord q L ++ centerWord q L) 0
  let g := DecimalDigits.carry q L
  have hWord : ∀ x ∈ expand rs, x ≤ 18 := by
    rw [hExpand]
    intro x hx
    change x ∈ List.ofFn (fun i : Fin (L/2) => q i.val) at hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact ha.2.2.1 i.val (by have := i.isLt; omega)
  have hLetters := labels_bounded_of_expand rs hp hWord
  have hPorts := physical_carry_tracks q L ha.2.2.2.1
  have hh : h ≤ 1 := by
    change exitCarry (halfWord q L ++ centerWord q L) 0 ≤ 1
    rw [hPorts.center_inlet]
    exact DecimalDigits.carry_bounded q L ha.2.2.1 (L-L/2) (by omega)
  have hRun : pairedScan (halfWord q L) 0 h g g = runOutput rs 0 h g g := by
    simpa only [hExpand] using
      pairedScan_runs rs 0 h g g hp hLetters (by decide) hh
  have hRows :
      List.ofFn (fun i : Fin (L/2) =>
        emit (actualState L q i.val) (q i.val)
          (actualState L q (i.val+1)).high) =
        runOutput rs 0 h g g := by
    calc
      _ = List.ofFn (fun i : Fin (L/2) =>
          FoldedDecimal.nextColumns q L i.val) := by
        congr 1
        funext i
        exact actual_emit L q ha i.val i.isLt
      _ = pairedScan (halfWord q L) 0 h g g :=
        (physical_pairing q L ha).symm
      _ = runOutput rs 0 h g g := hRun
  rw [← actual_output L q ha]
  unfold pathOutput
  rw [hRows]

#print axioms norm_digits_exit
#print axioms aligned_run
#print axioms shifted_run_append
#print axioms pairedScan_runs
#print axioms physical_pairing
#print axioms original_complete_run_expansion
end N152CarrySeparation.CarrySwitchRunPairing
