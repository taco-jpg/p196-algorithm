import P196.NeutralNineCap.EightBulkFiniteCertificate

/-! Complete canonical nineteen-fiber domain extension. Retained-index
storage is abstract: only its exact inverse on retained indices is used.
No saved rank, retained list, normalization output or graph is assumed. -/
namespace NeutralNineCap.EightBulkCanonicalDomain

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkFiniteCertificate
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

def parentIndex {k : Nat} (i : Fin (19*k)) : Fin k :=
  ⟨i.val/19,by have hi:=i.isLt; omega⟩

def fiberIndex {k : Nat} (i : Fin (19*k)) : Fin 19 :=
  ⟨i.val%19,Nat.mod_lt _ (by decide)⟩

def joinIndex {k : Nat} (j : Fin k) (e : Fin 19) : Fin (19*k) :=
  ⟨19*j.val+e.val,by have hj:=j.isLt; have he:=e.isLt; omega⟩

theorem parent_join {k : Nat} (j : Fin k) (e : Fin 19) :
    parentIndex (joinIndex j e)=j := by
  apply Fin.ext
  change (19*j.val+e.val)/19=j.val
  have he:=e.isLt
  omega

theorem fiber_join {k : Nat} (j : Fin k) (e : Fin 19) :
    fiberIndex (joinIndex j e)=e := by
  apply Fin.ext
  change (19*j.val+e.val)%19=e.val
  have he:=e.isLt
  omega

theorem join_split {k : Nat} (i : Fin (19*k)) :
    joinIndex (parentIndex i) (fiberIndex i)=i := by
  apply Fin.ext
  change 19*(i.val/19)+i.val%19=i.val
  omega

def bitFin {depth : Nat} (D : Domain depth) (i : Fin D.count) : Fin 2 :=
  ⟨(D.vertex i).bit,by have h:=(D.shape i).2.2; omega⟩

def liftVertex {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count) (i : Fin (19*k)) : Vertex :=
  let p := D.vertex (kept (parentIndex i))
  let b := bitFin D (kept (parentIndex i))
  let e := fiberIndex i
  ⟨p.phase,p.cells++[fiberCell b e],fiberBit b e⟩

def eraseLast (depth : Nat) (s : Vertex) : Vertex :=
  ⟨s.phase,s.cells.take depth,(s.cells.getD depth 0+s.bit)/10⟩

private theorem append_getD (P : List Nat) (z : Nat) :
    (P++[z]).getD P.length 0=z := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

/-- The parent inlet is the quotient from the same appended cell and bit. -/
theorem erase_lift {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count) (i : Fin (19*k)) :
    eraseLast depth (liftVertex D kept i)=D.vertex (kept (parentIndex i)) := by
  let p := D.vertex (kept (parentIndex i))
  let b := bitFin D (kept (parentIndex i))
  let e := fiberIndex i
  have hl : p.cells.length=depth := (D.shape _).1
  have ht : (p.cells++[fiberCell b e]).take depth=p.cells :=
    List.take_left' hl
  have hg : (p.cells++[fiberCell b e]).getD depth 0=fiberCell b e := by
    rw [←hl]
    exact append_getD _ _
  have hq : (fiberCell b e+fiberBit b e)/10=p.bit :=
    (carry_fiber_sound b e).2.2
  change (⟨p.phase,(p.cells++[fiberCell b e]).take depth,
    ((p.cells++[fiberCell b e]).getD depth 0+fiberBit b e)/10⟩ : Vertex)=p
  rw [ht,hg,hq]

private theorem fiber_code (b : Fin 2) (e : Fin 19) :
    2*fiberCell b e+fiberBit b e-19*b.val=e.val := by
  unfold fiberCell fiberBit
  omega

def liftLookup {depth k : Nat} (D : Domain depth)
    (keptLookup : Fin D.count → Option (Fin k)) (s : Vertex) :
    Option (Fin (19*k)) :=
  match D.lookup (eraseLast depth s) with
  | none => none
  | some p =>
    match keptLookup p with
    | none => none
    | some j =>
      let e := 2*(s.cells.getD depth 0)+s.bit-19*(D.vertex p).bit
      if he : e<19 then some (joinIndex j ⟨e,he⟩) else none

/-- Complete domain lookup inversion is symbolic, independent of rank data. -/
theorem liftLookup_vertex {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count)
    (keptLookup : Fin D.count → Option (Fin k))
    (keep_inverse : ∀ j, keptLookup (kept j)=some j)
    (i : Fin (19*k)) :
    liftLookup D keptLookup (liftVertex D kept i)=some i := by
  have hl := (D.shape (kept (parentIndex i))).1
  have hg : (liftVertex D kept i).cells.getD depth 0=
      fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i) := by
    change ((D.vertex (kept (parentIndex i))).cells++[_]).getD depth 0=_
    simpa only [hl] using
      (append_getD (D.vertex (kept (parentIndex i))).cells
        (fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)))
  simp only [liftLookup,erase_lift,D.inverse,keep_inverse]
  rw [hg]
  change (if he : 2*fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)+
      fiberBit (bitFin D (kept (parentIndex i))) (fiberIndex i)-
      19*(bitFin D (kept (parentIndex i))).val<19 then
    some (joinIndex (parentIndex i) ⟨_,he⟩) else none)=some i
  rw [fiber_code]
  simp only [dif_pos (fiberIndex i).isLt]
  exact congrArg some (join_split i)

theorem liftVertex_shape {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count) (i : Fin (19*k)) :
    (liftVertex D kept i).cells.length=depth+1 ∧
      bounded (liftVertex D kept i).cells ∧ (liftVertex D kept i).bit≤1 := by
  let p := D.vertex (kept (parentIndex i))
  let b := bitFin D (kept (parentIndex i))
  let e := fiberIndex i
  have hl : p.cells.length=depth := (D.shape _).1
  have hp : bounded p.cells := (D.shape _).2.1
  have hf := carry_fiber_sound b e
  refine ⟨?_,?_,hf.2.1⟩
  · change (p.cells++[fiberCell b e]).length=depth+1
    rw [List.length_append,hl]
    rfl
  · intro z hz
    change z∈p.cells++[fiberCell b e] at hz
    rcases List.mem_append.mp hz with h | h
    · exact hp z h
    · have he : z=fiberCell b e := by simpa only [List.mem_singleton] using h
      rw [he]
      exact hf.1

def liftDomain {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count)
    (keptLookup : Fin D.count → Option (Fin k))
    (keep_inverse : ∀ j, keptLookup (kept j)=some j) : Domain (depth+1) where
  count := 19*k
  vertex := liftVertex D kept
  lookup := liftLookup D keptLookup
  inverse := liftLookup_vertex D kept keptLookup keep_inverse
  shape := liftVertex_shape D kept

/-- Every bounded same-carry extension of every retained parent is covered.
No assertion that an arbitrary parent is retained is hidden in this lemma. -/
theorem retained_fiber_covers {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count)
    (keptLookup : Fin D.count → Option (Fin k))
    (keep_inverse : ∀ j, keptLookup (kept j)=some j)
    (j : Fin k) (z d : Nat) (hz : z≤18) (hd : d≤1)
    (hc : (z+d)/10=(D.vertex (kept j)).bit) :
    ∃ i : Fin (liftDomain D kept keptLookup keep_inverse).count,
      (liftDomain D kept keptLookup keep_inverse).vertex i=
        ⟨(D.vertex (kept j)).phase,(D.vertex (kept j)).cells++[z],d⟩ := by
  obtain ⟨e,hz',hd'⟩ := carry_fiber_complete (bitFin D (kept j)) z d hz hd hc
  refine ⟨joinIndex j e,?_⟩
  change liftVertex D kept (joinIndex j e)=_
  simp only [liftVertex,parent_join,fiber_join,hz',hd']

#print axioms erase_lift
#print axioms liftLookup_vertex
#print axioms liftVertex_shape
#print axioms retained_fiber_covers
end NeutralNineCap.EightBulkCanonicalDomain
