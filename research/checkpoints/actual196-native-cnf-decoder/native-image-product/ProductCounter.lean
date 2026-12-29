import ProductFast
import ProductSafety
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedDFA Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}
def pathCheck (M : DFA N) (a : Node N) (c : Option Nat) : List Nat → List (Node N) → Bool
  | [],[] => stop M c a
  | q::qs,b::bs => move M q a b && pathCheck M b c qs bs
  | _,_ => false
theorem path_sound (M : DFA N) (a : Node N) (c : Option Nat)
    (xs : List Nat) (ps : List (Node N)) (h : pathCheck M a c xs ps = true) : Tail M a xs c := by
  induction xs generalizing a ps with
  | nil =>
    cases ps with
    | nil => exact h
    | cons _ _ => simp [pathCheck] at h
  | cons q qs ih =>
    cases ps with
    | nil => simp [pathCheck] at h
    | cons b bs =>
      obtain ⟨he,ht⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨b,he,ih b bs ht⟩
theorem path_complete (M : DFA N) (a : Node N) (c : Option Nat)
    (xs : List Nat) (h : Tail M a xs c) : ∃ ps, pathCheck M a c xs ps = true := by
  induction xs generalizing a with
  | nil => exact ⟨[],h⟩
  | cons q qs ih =>
    obtain ⟨b,he,ht⟩ := h
    obtain ⟨bs,hb⟩ := ih b ht
    exact ⟨b::bs,Bool.and_eq_true_iff.mpr ⟨he,hb⟩⟩
def checkCounter (M : DFA N) (P : DFA K) (w : Word) (ps : List (Node N)) : Bool :=
  pathCheck M (.row 0 M.start) w.center w.pairs ps && !(P.final (P.run P.start w.pairs) w.center)
theorem checkCounter_sound (M : DFA N) (P : DFA K) (w : Word) (ps : List (Node N))
    (h : checkCounter M P w ps = true) : (image M).accepts w ∧ ¬ P.accepts w := by
  simp only [checkCounter,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ⟨(accepts_iff M w).2 (path_sound M _ _ _ _ h.1),fun hf => Bool.false_ne_true (h.2.symm.trans hf)⟩
theorem checkCounter_complete (M : DFA N) (P : DFA K) (w : Word)
    (h : (image M).accepts w ∧ ¬ P.accepts w) :
    ∃ ps, checkCounter M P w ps = true := by
  obtain ⟨ps,hp⟩ := path_complete M _ _ _ ((accepts_iff M w).1 h.1)
  refine ⟨ps,?_⟩
  simp only [checkCounter,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨hp,?_⟩
  cases hf : P.final (P.run P.start w.pairs) w.center with
  | false => rfl
  | true => exact False.elim (h.2 hf)
theorem checkSparse_eq_check (M : DFA N) (P : DFA K) :
    checkSparse M P = checkImageInclusion M P :=
  Bool.eq_iff_iff.mpr ((checkSparse_iff M P).trans (checkImageInclusion_iff M P).symm)
theorem checkSparse_false_iff (M : DFA N) (P : DFA K) :
    checkSparse M P = false ↔ ∃ w ps, checkCounter M P w ps = true := by
  rw [checkSparse_eq_check,checkImageInclusion_false]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨ps,hp⟩ := checkCounter_complete M P w h
    exact ⟨w,ps,hp⟩
  · rintro ⟨w,ps,hp⟩
    exact ⟨w,checkCounter_sound M P w ps hp⟩
def checkSparseRepair (M : DFA N) : Bool :=
  checkSparse M M && checkSparse M safeMonitor
theorem checkSparseRepair_eq (M : DFA N) : checkSparseRepair M = checkRepair M := by
  simp [checkSparseRepair,checkRepair,checkImageSafety,checkSparse_eq_check]
theorem checkSparseRepair_decimal (M : DFA N) (h : checkSparseRepair M = true) :
    Lychrel196.Decimal196Conjecture :=
  checkRepair_decimal M ((checkSparseRepair_eq M) ▸ h)
#print axioms path_sound
#print axioms path_complete
#print axioms checkCounter_sound
#print axioms checkCounter_complete
#print axioms checkSparse_eq_check
#print axioms checkSparse_false_iff
#print axioms checkSparseRepair_eq
#print axioms checkSparseRepair_decimal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
