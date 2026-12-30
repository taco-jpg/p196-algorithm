import P196.NeutralNineCap.UnboundedTrimActualRows
import P196.NeutralNineCap.GrowingBulkSuffixTerminal
import Lean.PrivateName

/-! A terminal bound for the cap cut from one SAME actual growing row.
Two adjacent original resetting cells identify the Charge.step output
with a trimmed actual prefix. The original charge identity excludes an
empty output; the existing backward-residual theorem bounds its last cell.
No mirror realization, persistent stock, or entry from196 is assumed. -/
namespace NeutralNineCap.ActualGrowingCapTerminal
open DecimalDigits FoldedDecimal
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.UnboundedTrimActualRows
open NeutralNineCap.GrowingBulkSuffixTerminal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "originalCapPrefixOfTrim" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.prefix_of_trim))
macro "originalCapSliceLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.slice_length))
macro "originalCapSliceGetD" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.slice_getD))
macro "originalCapAppendLeft" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.getD_append_left))
macro "originalCapAppendRight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.getD_append_right))
macro "originalCapReplicate" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.getD_replicate))

private theorem trim_idempotent (c : Nat) (w : List Nat) :
    Charge.trim c (Charge.trim c w)=Charge.trim c w := by
  have hd (v : List Nat) :
      (v.dropWhile (fun x=>x==c)).dropWhile (fun x=>x==c)=
        v.dropWhile (fun x=>x==c) := by
    induction v with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x=c
      · subst x
        simpa [List.dropWhile_cons] using ih
      · simp [List.dropWhile_cons,hx]
  simpa only [Charge.trim,List.reverse_reverse] using
    congrArg List.reverse (hd w.reverse)

private theorem growing_cap_nonempty
    (c : Nat) (B : List Nat) (hc : c=6 ∨ c=12)
    (hg : (Charge.normalize B.reverse (if c<9 then 0 else 1)).2=1) :
    (Charge.step c B).2≠[] := by
  have hc0 : 1≤c := by rcases hc with h|h <;> omega
  have hc1 : c≤17 := by rcases hc with h|h <;> omega
  have hc9 : c≠9 := by rcases hc with h|h <;> omega
  have hz:=Charge.step_charge_overflow c B hc0 hc1 hc9 hg
  intro he
  rcases hc with rfl|rfl
  · have hfirst : (Charge.step 6 B).1=12 := rfl
    rw [hfirst,he] at hz
    change (1 : Int)=0 at hz
    omega
  · have hfirst : (Charge.step 12 B).1=6 := rfl
    rw [hfirst,he] at hz
    change (6 : Int)=0 at hz
    omega

/-- The cap and every removed cell are identified in the SAME actual
successor. The last-cell bounds cover both bulk/clock alignments.
The getD index is proved in range by nonemptiness, so its default is
irrelevant. No free reverse inlet or future-history premise is used. -/
theorem actual_growing_cap_terminal_bounds
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (k c : Nat) (hk : k+1<L) (hc : c=6 ∨ c=12)
    (hfirst : q k=c) (hsecond : q (k+1)=c) (hg : carry q L=1) :
    let B:=rowSlice q 0 k
    let Q:=nextColumns q L
    let c':=(Charge.step c B).1
    let C:=(Charge.step c B).2
    nextWidth q L=L+1 ∧ Admissible (L+1) Q ∧
    0<C.length ∧ C.length≤k+1 ∧ Charge.trim c' C=C ∧
    (∀ i,i<C.length→C.getD i 0=Q i) ∧
    (∀ i,C.length≤i→i≤k→Q i=c') ∧
    ((c=12 ∧ c'=6 ∧ 2≤C.getD (C.length-1) 0 ∧
        C.getD (C.length-1) 0≤13) ∨
     (c=6 ∧ c'=12 ∧ 5≤C.getD (C.length-1) 0 ∧
        C.getD (C.length-1) 0≤16)) := by
  let B:=rowSlice q 0 k
  let Q:=nextColumns q L
  let c':=(Charge.step c B).1
  let C:=(Charge.step c B).2
  change nextWidth q L=L+1 ∧ Admissible (L+1) Q ∧
    0<C.length ∧ C.length≤k+1 ∧ Charge.trim c' C=C ∧
    (∀ i,i<C.length→C.getD i 0=Q i) ∧
    (∀ i,C.length≤i→i≤k→Q i=c') ∧
    ((c=12 ∧ c'=6 ∧ 2≤C.getD (C.length-1) 0 ∧
        C.getD (C.length-1) 0≤13) ∨
     (c=6 ∧ c'=12 ∧ 5≤C.getD (C.length-1) 0 ∧
        C.getD (C.length-1) 0≤16))
  have hclock : (Charge.normalize B.reverse (if c<9 then 0 else 1)).2=1 :=
    (actual_local_reset_clock L q hAd k c (by omega) hc hfirst).trans hg
  have hne : C≠[] := growing_cap_nonempty c B hc hclock
  have hpos : 0<C.length := List.length_pos_iff.mpr hne
  have hlocal : Charge.step c B=
      (2*(c-9*(c/10)),
       Charge.trim (2*(c-9*(c/10))) (rowSlice Q 0 (k+1))) :=
    actual_local_reset_cap_step L q hAd k c hk hc hfirst hsecond
  have htrim : Charge.trim c' (rowSlice Q 0 (k+1))=C := by
    change Charge.trim (Charge.step c B).1 (rowSlice Q 0 (k+1))=
      (Charge.step c B).2
    rw [hlocal]
  have hpre : rowSlice Q 0 (k+1)=
      C++List.replicate (k+1-C.length) c' :=
    originalCapPrefixOfTrim Q (k+1) c' C htrim
  have hlen : C.length≤k+1 := by
    have h:=congrArg List.length hpre
    rw [originalCapSliceLength Q 0 (k+1),
      List.length_append,List.length_replicate] at h
    omega
  have hcanonical : Charge.trim c' C=C := by
    rw [←htrim]
    exact trim_idempotent c' (rowSlice Q 0 (k+1))
  have hread : ∀ i,i<C.length→C.getD i 0=Q i := by
    intro i hi
    have he:=congrArg (fun w : List Nat=>w.getD i 0) hpre
    rw [originalCapSliceGetD Q 0 (k+1) i (by omega),
      originalCapAppendLeft C _ i hi] at he
    simpa only [Nat.zero_add] using he.symm
  have hsuffix : ∀ i,C.length≤i→i≤k→Q i=c' := by
    intro i hi hik
    have he:=congrArg (fun w : List Nat=>w.getD i 0) hpre
    rw [originalCapSliceGetD Q 0 (k+1) i (by omega),
      originalCapAppendRight C _ i hi,
      originalCapReplicate (k+1-C.length) c' (i-C.length) (by omega)] at he
    simpa only [Nat.zero_add] using he
  have hjk : C.length-1≤k := by omega
  have hlast : C.getD (C.length-1) 0=nextColumns q L (C.length-1) :=
    hread (C.length-1) (by omega)
  have hcases :
      (c=12 ∧ c'=6 ∧ 2≤C.getD (C.length-1) 0 ∧
        C.getD (C.length-1) 0≤13) ∨
      (c=6 ∧ c'=12 ∧ 5≤C.getD (C.length-1) 0 ∧
        C.getD (C.length-1) 0≤16) := by
    rcases hc with rfl|rfl
    · have hbulk : c'=12 := rfl
      have hs : ∀ i,C.length-1<i→i≤k→nextColumns q L i=12 := by
        intro i hi hik
        exact (hsuffix i (by omega) hik).trans hbulk
      have hb:=growing_six_twelve_suffix_bounds L q hAd hg
        (C.length-1) k hjk (by omega) hfirst hs
      exact Or.inr ⟨rfl,hbulk,by rw [hlast]; exact hb.1,
        by rw [hlast]; exact hb.2⟩
    · have hbulk : c'=6 := rfl
      have hs : ∀ i,C.length-1<i→i≤k→nextColumns q L i=6 := by
        intro i hi hik
        exact (hsuffix i (by omega) hik).trans hbulk
      have hb:=growing_twelve_six_suffix_bounds L q hAd hg
        (C.length-1) k hjk (by omega) hfirst hs
      exact Or.inl ⟨rfl,hbulk,by rw [hlast]; exact hb.1,
        by rw [hlast]; exact hb.2⟩
  have hwidth : nextWidth q L=L+1 := by simp [nextWidth,hg]
  have hAQ : Admissible (L+1) Q := by
    simpa only [hwidth] using NormalizationBridge.admissible_next q L hAd
  exact ⟨hwidth,hAQ,hpos,hlen,hcanonical,hread,hsuffix,hcases⟩

#print axioms actual_growing_cap_terminal_bounds
end NeutralNineCap.ActualGrowingCapTerminal
