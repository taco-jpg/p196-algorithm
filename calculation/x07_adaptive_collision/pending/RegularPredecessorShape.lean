import P196.X07AdaptiveZeros.RegularPredecessor
import P196.PaperX07ShortReturns.Rows

/-!
UNVERIFIED RESEARCH DRAFT.  The complete immediate-predecessor folded word
is unique once the existing decoder fixes its width.  The candidate word,
its normalization and its numerical value are already established in
PaperX07ShortReturns.Rows.  Only list adapters and the existing fixed-width
symmetric-value injectivity theorem are used here.

This is uniqueness of paired columns, not uniqueness of the ordinary
predecessor integer or of its individual decimal digits.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open Agent105DecoderTarget9df76b
open MultiCounterJunction PaperX07Renewal PaperX07ShortReturns

def regularPredecessorWord (s : Nat) : List Nat := rowWord 2 (s-2)

/-- Public list layout already used locally in Rows.final_normalization. -/
theorem regular_predecessor_word_shape (s : Nat) :
    regularPredecessorWord s=
      [10,9] ++ (List.replicate (s-2) 9 ++
        ([8,18,8] ++ (List.replicate (s-2) 9 ++ [9,10]))) := by
  unfold regularPredecessorWord rowWord word half
  rw [short_blocks]
  simp [shortRow,optList,List.reverse_append,List.reverse_replicate,List.append_assoc]

theorem regular_predecessor_word_length (s : Nat) (hs : 2≤s) :
    (regularPredecessorWord s).length=2*s+3 := by
  rw [regular_predecessor_word_shape]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

private theorem regular_predecessor_word_reverse (s : Nat) :
    (regularPredecessorWord s).reverse=regularPredecessorWord s := by
  unfold regularPredecessorWord rowWord word
  simp [shortRow,optList,List.reverse_append,List.append_assoc]

theorem regular_predecessor_word_bounded (s i : Nat)
    (hi : i<(regularPredecessorWord s).length) :
    digitAt (regularPredecessorWord s) i≤18 := by
  have hm : digitAt (regularPredecessorWord s) i∈regularPredecessorWord s := by
    simp only [digitAt,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  rw [regular_predecessor_word_shape] at hm
  simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,List.mem_replicate,
    or_false] at hm
  omega

theorem regular_predecessor_word_symmetric (s i : Nat)
    (hi : i<(regularPredecessorWord s).length) :
    digitAt (regularPredecessorWord s) i=
      digitAt (regularPredecessorWord s) ((regularPredecessorWord s).length-1-i) := by
  have hreverse := congrArg (fun D : List Nat => digitAt D i)
    (regular_predecessor_word_reverse s)
  have hindex := congrArg (fun o : Option Nat => o.getD 0)
    (List.getElem?_reverse hi)
  exact hreverse.symm.trans hindex

/-- Reuses the existing value theorem; no carry-normalization proof is copied. -/
theorem regular_predecessor_word_value (s : Nat) (hs : 2≤s) :
    DecimalDigits.value (digitAt (regularPredecessorWord s))
      (regularPredecessorWord s).length=val 10 (W 10 s) := by
  rw [←Agent422DecimalCompatibility.value_eq,list_value]
  unfold regularPredecessorWord
  rw [PaperX07ShortReturns.final_value,W_value]
  rw [show s-2+4=s+2 by omega,show s-2+2=s by omega]
  ac_rfl

/-- All complete physical payloads of the regular target have this one
folded word.  Numerical equality alone is used only after width, symmetry
and coefficient bounds have been established. -/
theorem regular_predecessor_payload_shape (q : Nat → Nat) (L s h : Nat)
    (hs : 2≤s)
    (hw : WidthChoice (digitAt (W 10 s)) (W 10 s).length L h)
    (hp : PayloadSpec (digitAt (W 10 s)) L h q) :
    L=2*s+3 ∧ ∀ i, i<L → q i=digitAt (regularPredecessorWord s) i := by
  obtain ⟨_,hlength,_⟩ := regular_predecessor_output_data q L s h hs hw hp
  have ha := hp.1
  have ht : DecimalDigits.Canonical (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    apply (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  obtain ⟨n,d,_,hc,hrep,hstep⟩ := realize_payload (val 10 (W 10 s))
    (digitAt (W 10 s)) (W 10 s).length L h q ht hw hp
  have hvalue : DecimalDigits.value q L=val 10 (W 10 s) :=
    (step_eq_word_value n d q L hc hrep).symm.trans hstep
  have hrawLength : (regularPredecessorWord s).length=L :=
    (regular_predecessor_word_length s hs).trans hlength.symm
  have hrawValue : DecimalDigits.value (digitAt (regularPredecessorWord s)) L=
      val 10 (W 10 s) := by
    rw [←hrawLength]
    exact regular_predecessor_word_value s hs
  refine ⟨hlength,?_⟩
  apply ReverseAddInverse.symmetric_value_injective q
    (digitAt (regularPredecessorWord s)) L ha.2.2.1 _ ha.2.2.2.1 _
    (hvalue.trans hrawValue.symm)
  · intro i hi
    exact regular_predecessor_word_bounded s i (by omega)
  · intro i hi
    have hh := regular_predecessor_word_symmetric s i (by omega)
    simpa only [hrawLength] using hh

/-- The source profile belongs to every ordinary predecessor of N_s.
This retains the actual canonical model, with no free inverse carry ports. -/
theorem regular_predecessor_model_shape (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (he : Lychrel196.step n=val 10 (W 10 s)) :
    L=2*s+3 ∧ ∀ i, i<L → q i=digitAt (regularPredecessorWord s) i := by
  have ht : DecimalDigits.Canonical (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    apply (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  obtain ⟨h,hw,hp⟩ := canonical_predecessor_payload (val 10 (W 10 s)) n
    (digitAt (W 10 s)) d (W 10 s).length L ht hc he
  have hpq := payload_congr (digitAt (W 10 s)) L h
    (DecimalDigits.columnSum d L) q hp hrep
  exact regular_predecessor_payload_shape q L s h hs hw hpq

#print axioms regular_predecessor_word_shape
#print axioms regular_predecessor_word_length
#print axioms regular_predecessor_word_bounded
#print axioms regular_predecessor_word_symmetric
#print axioms regular_predecessor_word_value
#print axioms regular_predecessor_payload_shape
#print axioms regular_predecessor_model_shape
end X07AdaptiveZeros
