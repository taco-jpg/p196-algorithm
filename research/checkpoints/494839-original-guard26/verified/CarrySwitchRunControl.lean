import P196.CarrySwitchRunPairing

/-! The complete original terminal output depends only on the fixed positive
run labels and the true center. The terminalState below records only fields
used by terminalExtra/terminalCenter; its started field is not asserted to
equal the original physical started flag. -/
namespace N152CarrySeparation.CarrySwitchRunControl
open Agent109 PaperThreeRun
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchRunPairing
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def centerInlet (labels : List Nat) (center : Option Nat) : Nat :=
  exitCarry center.toList (labelExit labels 0)

def finalCarry (labels : List Nat) (center : Option Nat) : Nat :=
  labelExit labels.reverse (centerInlet labels center)

def finalDelay (labels : List Nat) (center : Option Nat) : Nat :=
  if labels = [] then finalCarry labels center
  else (labels.reverse.headD 0 + centerInlet labels center)%10

def terminalState (labels : List Nat) (center : Option Nat) : State :=
  let g := finalCarry labels center
  ⟨g, labelExit labels 0, centerInlet labels center,
    if g=0 then -1 else Int.ofNat (finalDelay labels center), false⟩

def completeOutput (rs : List Run) (center : Option Nat) : Agent107.FoldedTransducer.Word :=
  let labels := rs.map Prod.fst
  let g := finalCarry labels center
  let h := centerInlet labels center
  ⟨runOutput rs 0 h g g ++ (terminalExtra (terminalState labels center) center).toList,
    terminalCenter (terminalState labels center) center⟩

private theorem inputCenter_toList (q : Nat → Nat) (L : Nat) :
    (inputCenter L q).toList = centerWord q L := by
  unfold inputCenter centerWord
  by_cases he : L%2=0 <;> simp only [he,if_true,if_false,Option.toList]

/-- Reuse the accepted complete normalizer, including its exact final carry. -/
theorem exit_positive_runs (rs : List Run) (e : Nat)
    (hp : Positive rs) (hLetters : ∀ r ∈ rs, r.1≤18) (he : e≤1) :
    exitCarry (expand rs) e = labelExit (rs.map Prod.fst) e := by
  have h := congrArg Prod.snd (norm_runs rs e hp hLetters he)
  simpa only [norm_digits_exit] using h

private theorem exit_reverse_positive_runs (rs : List Run) (e : Nat)
    (hp : Positive rs) (hLetters : ∀ r ∈ rs, r.1≤18) (he : e≤1) :
    exitCarry (expand rs).reverse e = labelExit (rs.map Prod.fst).reverse e := by
  have hpR : Positive rs.reverse :=
    fun r hr => hp r (List.mem_reverse.mp hr)
  have hlR : ∀ r ∈ rs.reverse, r.1≤18 :=
    fun r hr => hLetters r (List.mem_reverse.mp hr)
  simpa only [expand_reverse,List.map_reverse] using
    exit_positive_runs rs.reverse e hpR hlR he

private theorem positive_expand_nil_iff (rs : List Run) (hp : Positive rs) :
    expand rs=[] ↔ rs=[] := by
  cases rs with
  | nil => simp only [expand]
  | cons r rs =>
      rcases r with ⟨a,n⟩
      have hn := hp (a,n) List.mem_cons_self
      cases n with
      | zero => omega
      | succ n =>
          simp only [expand,List.replicate_succ,List.cons_append,List.cons_ne_nil]

private theorem expand_headD (rs : List Run) (hp : Positive rs) :
    (expand rs).headD 0 = (rs.map Prod.fst).headD 0 := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨a,n⟩
      have hn := hp (a,n) List.mem_cons_self
      cases n with
      | zero => omega
      | succ n =>
          simp only [expand,List.replicate_succ,List.cons_append,
            List.headD_cons,List.map_cons]

private theorem expand_reverse_headD (rs : List Run) (hp : Positive rs) :
    (expand rs).reverse.headD 0 = (rs.map Prod.fst).reverse.headD 0 := by
  have hpR : Positive rs.reverse :=
    fun r hr => hp r (List.mem_reverse.mp hr)
  simpa only [expand_reverse,List.map_reverse] using expand_headD rs.reverse hpR

private theorem headD_zero_get (A : List Nat) (h : 0<A.length) :
    A.headD 0 = A[0] := by
  cases A with
  | nil => simp only [List.length_nil] at h; omega
  | cons a A => rfl

private theorem halfWord_last (q : Nat → Nat) (L : Nat) (hm : 0<L/2) :
    (halfWord q L).reverse.headD 0 = q (L/2-1) := by
  have h0 : 0 < (halfWord q L).reverse.length := by
    simpa only [List.length_reverse,halfWord,coefficientWord,List.length_ofFn] using hm
  rw [headD_zero_get _ h0,List.getElem_reverse]
  simp only [Nat.sub_zero,halfWord,coefficientWord,
    List.length_ofFn,List.getElem_ofFn]

private theorem original_labels_bound (q : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L q) (rs : List Run)
    (hp : Positive rs) (hExpand : expand rs=halfWord q L) :
    ∀ r ∈ rs, r.1≤18 := by
  have hWord : ∀ a ∈ expand rs, a≤18 := by
    rw [hExpand]
    intro a haMem
    change a ∈ List.ofFn (fun i : Fin (L/2) => q i.val) at haMem
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp haMem
    rw [← hi]
    exact ha.2.2.1 i.val (by have := i.isLt; omega)
  clear hExpand
  induction rs with
  | nil => intro r hr; exact False.elim (List.not_mem_nil hr)
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      have hn := hp (a,n) List.mem_cons_self
      have ha0 : a≤18 := by
        apply hWord a
        change a ∈ List.replicate n a ++ expand rs
        exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
      have hpTail : Positive rs := fun r hr =>
        hp r (List.mem_cons_of_mem (a,n) hr)
      have hwTail : ∀ b ∈ expand rs, b≤18 := fun b hb =>
        hWord b (List.mem_append_right _ hb)
      intro r hr
      rcases List.mem_cons.mp hr with he | hr
      · subst r
        exact ha0
      · exact ih hpTail hwTail r hr

/-- Actual terminal carries and delay are determined by the fixed labels and
true center. The empty half-word is handled separately. -/
theorem original_terminal_control
    (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q)
    (rs : List Run) (hp : Positive rs) (hExpand : expand rs=halfWord q L) :
    DecimalDigits.carry q (L/2) = labelExit (rs.map Prod.fst) 0 ∧
    exitCarry (halfWord q L ++ centerWord q L) 0 =
      centerInlet (rs.map Prod.fst) (inputCenter L q) ∧
    DecimalDigits.carry q L = finalCarry (rs.map Prod.fst) (inputCenter L q) ∧
    terminalExtra (actualState L q (L/2)) (inputCenter L q) =
      terminalExtra (terminalState (rs.map Prod.fst) (inputCenter L q))
        (inputCenter L q) ∧
    terminalCenter (actualState L q (L/2)) (inputCenter L q) =
      terminalCenter (terminalState (rs.map Prod.fst) (inputCenter L q))
        (inputCenter L q) := by
  let labels := rs.map Prod.fst
  let c := inputCenter L q
  let h := centerInlet labels c
  let g := finalCarry labels c
  have hLetters := original_labels_bound q L ha rs hp hExpand
  have hPorts := physical_carry_tracks q L ha.2.2.2.1
  have hExitLow : exitCarry (halfWord q L) 0 = labelExit labels 0 := by
    rw [← hExpand]
    exact exit_positive_runs rs 0 hp hLetters (by decide)
  have hLow : DecimalDigits.carry q (L/2) = labelExit labels 0 := by
    have he := hPorts.low_prefix (L/2) (Nat.le_refl (L/2))
    have hTake : (halfWord q L).take (L/2) = halfWord q L := by
      rw [← hPorts.half_length,List.take_length]
    rw [hTake] at he
    exact he.symm.trans hExitLow
  have hHigh : exitCarry (halfWord q L ++ centerWord q L) 0 = h := by
    rw [exit_append,hExitLow]
    change exitCarry (centerWord q L) (labelExit labels 0) =
      exitCarry (inputCenter L q).toList (labelExit labels 0)
    rw [inputCenter_toList]
  have hh : h≤1 := by
    rw [← hHigh,hPorts.center_inlet]
    exact DecimalDigits.carry_bounded q L ha.2.2.1 (L-L/2) (by omega)
  have hGrowth : DecimalDigits.carry q L = g := by
    calc
      DecimalDigits.carry q L = exitCarry (coefficientWord q L) 0 :=
        hPorts.whole_exit.symm
      _ = exitCarry (halfWord q L).reverse h := by
        rw [hPorts.whole_word,exit_append,hHigh]
      _ = labelExit labels.reverse h := by
        rw [← hExpand]
        exact exit_reverse_positive_runs rs h hp hLetters hh
      _ = g := rfl
  have hEmpty : labels=[] ↔ L/2=0 := by
    calc
      labels=[] ↔ rs=[] := List.map_eq_nil_iff
      _ ↔ expand rs=[] := (positive_expand_nil_iff rs hp).symm
      _ ↔ (halfWord q L).length=0 := by
        rw [hExpand,List.length_eq_zero_iff]
      _ ↔ L/2=0 := by rw [hPorts.half_length]
  have hDelay (hg : DecimalDigits.carry q L ≠ 0) :
      (actualState L q (L/2)).delay.toNat = finalDelay labels c := by
    change (if DecimalDigits.carry q L=0 then (-1 : Int) else
      Int.ofNat (DecimalDigits.extended q L (L-L/2))).toNat =
        finalDelay labels c
    rw [if_neg hg]
    change DecimalDigits.extended q L (L-L/2) = finalDelay labels c
    by_cases hm : L/2=0
    · have hl : labels=[] := hEmpty.mpr hm
      rw [hm,Nat.sub_zero]
      change DecimalDigits.extended q L L =
        if labels=[] then g else (labels.reverse.headD 0+h)%10
      rw [if_pos hl]
      simpa only [DecimalDigits.extended,Nat.lt_irrefl,if_false] using hGrowth
    · have hmPos : 0<L/2 := by omega
      have hLast : q (L/2-1)=labels.reverse.headD 0 := by
        calc
          q (L/2-1)=(halfWord q L).reverse.headD 0 :=
            (halfWord_last q L hmPos).symm
          _=(expand rs).reverse.headD 0 := by rw [hExpand]
          _=labels.reverse.headD 0 := expand_reverse_headD rs hp
      have hCenter : DecimalDigits.carry q (L-L/2)=h :=
        hPorts.center_inlet.symm.trans hHigh
      have hStep := FoldedDecimal.folded_delay_update q L (L/2-1)
        (by omega) ha.2.2.2.1
      have hi1 : L-(L/2-1+1)=L-L/2 := by omega
      have hi2 : L-1-(L/2-1)=L-L/2 := by omega
      rw [hi1,hi2,hLast,hCenter] at hStep
      change DecimalDigits.extended q L (L-L/2) =
        if labels=[] then g else (labels.reverse.headD 0+h)%10
      rw [if_neg (fun hl => hm (hEmpty.mp hl))]
      exact hStep
  refine ⟨hLow,hHigh,hGrowth,?_,?_⟩
  · change terminalExtra (actualState L q (L/2)) c =
      terminalExtra (terminalState labels c) c
    by_cases hg : DecimalDigits.carry q L=0
    · have hgz : finalCarry labels c=0 := hGrowth.symm.trans hg
      simp only [terminalExtra,actualState,terminalState,
        hg,if_true,hgz]
    · have hgn : finalCarry labels c≠0 := fun h0 => hg (hGrowth.trans h0)
      change (if DecimalDigits.carry q L=0 then none else
        c.map (fun v => (v+DecimalDigits.carry q (L/2))%10+
          (actualState L q (L/2)).delay.toNat)) =
        terminalExtra (terminalState labels c) c
      rw [if_neg hg,hLow,hDelay hg]
      simp only [terminalExtra,terminalState,if_neg hgn,Int.toNat]
  · change terminalCenter (actualState L q (L/2)) c =
      terminalCenter (terminalState labels c) c
    by_cases hg : DecimalDigits.carry q L=0
    · have hgz : finalCarry labels c=0 := hGrowth.symm.trans hg
      simp only [terminalCenter,actualState,terminalState,
        hg,if_true,hgz,hLow]
    · have hgn : finalCarry labels c≠0 := fun h0 => hg (hGrowth.trans h0)
      have hd := hDelay hg
      simp only [actualState,if_neg hg,Int.toNat] at hd
      simp only [terminalCenter,actualState,terminalState,
        if_neg hg,if_neg hgn,Int.toNat,hd]

/-- The entire original one-step output is the fixed-control run formula.
Changing positive run lengths changes only the displayed run-block lengths. -/
theorem original_complete_control_expansion
    (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q)
    (rs : List Run) (hp : Positive rs) (hExpand : expand rs=halfWord q L) :
    foldPrefix (FoldedDecimal.nextWidth q L) (FoldedDecimal.nextColumns q L) =
      completeOutput rs (inputCenter L q) := by
  have h := original_terminal_control q L ha rs hp hExpand
  have hWord := original_complete_run_expansion q L ha rs hp hExpand
  rw [h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2] at hWord
  exact hWord

#print axioms exit_positive_runs
#print axioms original_terminal_control
#print axioms original_complete_control_expansion
end N152CarrySeparation.CarrySwitchRunControl
