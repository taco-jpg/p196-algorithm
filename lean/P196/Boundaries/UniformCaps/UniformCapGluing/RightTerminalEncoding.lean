import P196.Boundaries.UniformCaps.UniformCapGluing.RightTerminalSuffix
import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherence
import P196.Boundaries.UniformCaps.NeutralNineCap.RootPenultimate

/-! Original-row Boolean consumers of the accepted uniform-six suffix
adapter. The penultimate alphabet identity is imported unchanged from
NeutralNineCap.root_penultimate_bits_exact; no suffix arithmetic or finite
classification is repeated. Only the root row has a specified width.
The full Right228 premise retains arbitrary scalar rotation and its actual
227-to-zero closing edge. No cap-only exit premise is introduced. -/
namespace N76RightTerminalEncoding
open N76UniformCapGluing N76RightInteriorCoherence N76RightTerminalSuffix

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The same unsigned, least-significant-first bit convention as the
existing rootPenultimateBits predicate. -/
def coefficientBit (x i : Nat) : Bool := decide (x / 2^i % 2 = 1)

/-- Five unit clauses fixing the last coefficient to four. -/
def terminalUnit (x : Nat) (k : Fin 5) : Bool :=
  if k.val=2 then coefficientBit x k.val else Bool.not (coefficientBit x k.val)

/-- The existing six-clause representation of the alphabet {1,10}:
two units and four binary clauses, with no auxiliary variable. -/
def penultimateClause (x : Nat) (k : Fin 6) : Bool :=
  match k.val with
  | 0 => Bool.not (coefficientBit x 4)
  | 1 => Bool.not (coefficientBit x 2)
  | 2 => Bool.not (coefficientBit x 1) || coefficientBit x 3
  | 3 => coefficientBit x 1 || Bool.not (coefficientBit x 3)
  | 4 => coefficientBit x 0 || coefficientBit x 1
  | _ => Bool.not (coefficientBit x 0) || Bool.not (coefficientBit x 1)

private theorem split_last_two (W : List Nat) (n : Nat)
    (hw : W.length=n+2) :
    W=W.take n++[coeff W n,coeff W (n+1)] := by
  have hl : (W.drop n).length=2 := by
    simp only [List.length_drop,hw]
    omega
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop n).length)
  have hlA : A.length=1 := by rw [ha,List.length_cons] at hl; omega
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hlA
  have hd : W.drop n=[a,b] := by rw [ha,hb]
  have h0 : coeff W n=a := by simp only [coeff,hd,List.headD_cons]
  have h1 : coeff W (n+1)=b := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  calc
    W=W.take n++W.drop n := (List.take_append_drop n W).symm
    _=W.take n++[coeff W n,coeff W (n+1)] := by rw [hd,h0,h1]

private theorem penultimate_clauses_of_options (x : Nat) (hx : x=1 ∨ x=10) :
    ∀ k : Fin 6, penultimateClause x k=true := by
  have hx32 : x<32 := by omega
  have hb := (NeutralNineCap.root_penultimate_bits_exact
    (⟨x,hx32⟩ : Fin 32)).mpr hx
  simpa [NeutralNineCap.rootPenultimateBits,penultimateClause,coefficientBit,
    Fin.forall_fin_succ,Bool.and_eq_true,and_assoc] using hb

/-- At width n+2 the actual last free-cap cell is at index n+1.
All five units follow from the accepted terminal-four endpoint. -/
theorem right228_root_terminal_units
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (n : Nat) (hw : (R 0).length=n+2) (k : Fin 5) :
    terminalUnit (coeff (R 0) (n+1)) k=true := by
  have hs := split_last_two (R 0) n hw
  have ha := (right228_root_terminal_four R rotation h
    ((R 0).take n++[coeff (R 0) n]) (coeff (R 0) (n+1))
    (by simpa only [List.append_assoc,List.singleton_append] using hs)).1
  rw [ha]
  exact (by decide +kernel : ∀ i : Fin 5, terminalUnit 4 i=true) k

/-- The actual penultimate free-cap cell is at index n. The imported
alphabet identity supplies its six original-variable clauses. -/
theorem right228_root_penultimate_clauses
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (n : Nat) (hw : (R 0).length=n+2) (k : Fin 6) :
    penultimateClause (coeff (R 0) n) k=true := by
  have hs := split_last_two (R 0) n hw
  have hx := right228_root_penultimate_options R rotation h ((R 0).take n)
    (coeff (R 0) n) (coeff (R 0) (n+1)) hs
  exact penultimate_clauses_of_options _ hx k

#print axioms right228_root_terminal_units
#print axioms right228_root_penultimate_clauses
end N76RightTerminalEncoding
