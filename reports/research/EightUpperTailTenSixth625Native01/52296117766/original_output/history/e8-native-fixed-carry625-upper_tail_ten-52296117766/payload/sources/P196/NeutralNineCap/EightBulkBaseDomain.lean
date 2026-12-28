import P196.NeutralNineCap.EightBulkFiniteCertificate

/-! Symbolic complete depth-two domain. All304 independent phases,
bounded coefficient pairs and binary inlets are included. -/
namespace NeutralNineCap.EightBulkBaseDomain
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkFiniteCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

def vertex (i : Fin 219488) : Vertex :=
  ⟨⟨i.val/722,by have hi:=i.isLt; omega⟩,
    [i.val%722/38,i.val%722%38/2],i.val%722%2⟩

def lookup (s : Vertex) : Option (Fin 219488) :=
  match s.cells with
  | [x,y] =>
    if h : x<19 ∧ y<19 ∧ s.bit<2 then
      some ⟨722*s.phase.val+38*x+2*y+s.bit,by
        have ht:=s.phase.isLt
        omega⟩
    else none
  | _ => none

theorem lookup_vertex (i : Fin 219488) : lookup (vertex i)=some i := by
  have hi:=i.isLt
  have hx : i.val%722/38<19 := by omega
  have hy : i.val%722%38/2<19 := by omega
  have hb : i.val%722%2<2 := by omega
  unfold vertex lookup
  dsimp only
  rw [dif_pos ⟨hx,hy,hb⟩]
  congr 1
  apply Fin.ext
  dsimp only
  omega

theorem vertex_shape (i : Fin 219488) :
    (vertex i).cells.length=2 ∧ bounded (vertex i).cells ∧
      (vertex i).bit≤1 := by
  have hi:=i.isLt
  refine ⟨rfl,?_,?_⟩
  · intro x hx
    change x∈[i.val%722/38,i.val%722%38/2] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · change i.val%722%2≤1
    omega

def domain : Domain 2 where
  count := 219488
  vertex := vertex
  lookup := lookup
  inverse := lookup_vertex
  shape := vertex_shape

/-- Every bounded base state has its canonical index. -/
theorem base_covers (t : Fin 304) (x y b : Nat)
    (hx : x≤18) (hy : y≤18) (hb : b≤1) :
    ∃ i : Fin domain.count, domain.vertex i=⟨t,[x,y],b⟩ := by
  have ht:=t.isLt
  let a := 722*t.val+38*x+2*y+b
  have ha : a<219488 := by dsimp only [a]; omega
  refine ⟨⟨a,ha⟩,?_⟩
  have hp : a/722=t.val := by dsimp only [a]; omega
  have hxx : a%722/38=x := by dsimp only [a]; omega
  have hyy : a%722%38/2=y := by dsimp only [a]; omega
  have hbb : a%722%2=b := by dsimp only [a]; omega
  change (⟨⟨a/722,_⟩,[a%722/38,a%722%38/2],a%722%2⟩ : Vertex)=⟨t,[x,y],b⟩
  rw [hxx,hyy,hbb]
  congr 1
  apply Fin.ext
  exact hp

#print axioms lookup_vertex
#print axioms vertex_shape
#print axioms base_covers
end NeutralNineCap.EightBulkBaseDomain
