import P196.UniformCapGluing.RightInteriorCoherence
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightPeriodSplit

/-! Consume the generic two-edge rule at every eligible original228 phase
and every interior free-cap index, with the actual uniform collars. -/
namespace N76RightInteriorCoherence
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def nextPhase (t : Fin 228) : Fin 228 := cycNext 228 (by decide) t

def InteriorClock (t : Fin 228) : Prop :=
  Six.high t=true ∧ Six.moving t=false ∧
    Six.high (nextPhase t)=false ∧ Six.moving (nextPhase t)=true

instance (t : Fin 228) : Decidable (InteriorClock t) := by
  unfold InteriorClock
  infer_instance

def interiorStarts : List Nat :=
  [6,14,36,44,52,74,82,90,112,120,128,150,158,166,188,196,204,226]

theorem interior_clock_exact : ∀ t : Fin 228,
    InteriorClock t ↔ t.val∈interiorStarts := by
  decide +kernel

private theorem split_at (W : List Nat) (k : Nat) (hw : k+2≤W.length) :
    ∃ P q T, W=P++coeff W k::q::T ∧ P.length=k := by
  have hl : 2≤(W.drop k).length := by simp only [List.length_drop]; omega
  obtain ⟨a,U,he⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop k).length)
  have hu : 0<U.length := by simpa only [he,List.length_cons] using hl
  obtain ⟨q,T,ht⟩ := List.exists_cons_of_length_pos hu
  have hd : W.drop k=a::q::T := by simpa only [ht] using he
  have ha : coeff W k=a := by simp only [coeff,hd,List.headD_cons]
  refine ⟨W.take k,q,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W = W.take k++W.drop k := (List.take_append_drop k W).symm
    _ = W.take k++coeff W k::q::T := by rw [hd,ha]

/-- Free-cap source column j+1 and its following column j+2 are genuine
coefficients, after two uniform collar cells. Both transitions include the
actual227-to0 seam when applicable. Every scalar rotation is covered. -/
theorem right228_interior_rule (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (j : Nat)
    (hclock : InteriorClock t)
    (hw : ∀ p : Fin 228, j+3≤(R p).length)
    (hdouble : coeff (R (nextPhase (nextPhase t))) j=
      2*coeff (R (nextPhase t)) (j+1))
    (hzero : coeff (R (nextPhase (nextPhase t))) (j+1)=0) :
    coeff (R t) (j+1)=0 ∨ coeff (R t) (j+1)=9 ∨ coeff (R t) (j+1)=10 := by
  let tn := nextPhase t
  let tnn := nextPhase tn
  let f := tableFrame (t.val%76)
  let g := tableFrame (tn.val%76)
  let u0 := sixValue rotation t.val
  let u1 := sixValue rotation tn.val
  let u2 := sixValue rotation tnn.val
  obtain ⟨P,q,T,hA,hP⟩ := split_at (R t) (j+1) (by have hh := hw t; omega)
  obtain ⟨S,r,U,hB,hS⟩ := split_at (R tn) (j+1) (by have hh := hw tn; omega)
  rcases hclock with ⟨hH0,hM0,hH1,hM1⟩
  have gf := original_prefix_geometry t
  have gg := original_prefix_geometry tn
  have hfH : f.highLeft0.length=1 := by simpa [f,hH0] using gf.1
  have hfM : f.targetLeft.length=0 := by simpa [f,hM0] using gf.2
  have hgH : g.highLeft0.length=0 := by simpa [g,tn,hH1] using gg.1
  have hgM : g.targetLeft.length=1 := by simpa [g,tn,hM1] using gg.2
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hghi : g.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc1 : sixCarry rotation tn.val≤1 := by
    have hh := six_bound rotation tn.val
    unfold sixCarry
    omega
  have first := h t.val t.isLt
  have second := h tn.val tn.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) u1)
    ([u0,u0]++R t) ([u1,u1]++R tn) at first
  change Accept (rightFrame g (sixCarry rotation tn.val) (sixDigit rotation tn.val) u2)
    ([u1,u1]++R tn) ([u2,u2]++R tnn) at second
  rw [hA,hB] at first
  rw [hB] at second
  have hPc : ([u0,u0]++P).length=(j+2)+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hSc : ([u1,u1]++S).length=(j+2)+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hC : (j+2)+1<([u2,u2]++R tnn).length := by
    have hh := hw tnn
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hd : coeff ([u2,u2]++R tnn) (j+2)=2*coeff (R tn) (j+1) := by
    simpa only [coeff,List.cons_append,List.nil_append,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.drop_succ_cons] using hdouble
  have hz : coeff ([u2,u2]++R tnn) ((j+2)+1)=0 := by
    simpa only [coeff,List.cons_append,List.nil_append,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.drop_succ_cons] using hzero
  exact physical_two_edge_interior_rule f g ([u0,u0]++P) ([u1,u1]++S) T U
    ([u2,u2]++R tnn) (coeff (R t) (j+1)) q (coeff (R tn) (j+1)) r (j+2)
    (sixCarry rotation t.val) (sixDigit rotation t.val) u1
    (sixCarry rotation tn.val) (sixDigit rotation tn.val) u2
    hPc hSc hfhi hghi hc1 hfH hfM hgH hgM hC hd hz
    (by simpa only [List.append_assoc] using first)
    (by simpa only [List.append_assoc] using second)

/-- Concrete original phase list for the universal interior rule. -/
theorem right228_listed_interior_rule (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (j : Nat)
    (ht : t.val∈interiorStarts)
    (hw : ∀ p : Fin 228, j+3≤(R p).length)
    (hdouble : coeff (R (nextPhase (nextPhase t))) j=
      2*coeff (R (nextPhase t)) (j+1))
    (hzero : coeff (R (nextPhase (nextPhase t))) (j+1)=0) :
    coeff (R t) (j+1)=0 ∨ coeff (R t) (j+1)=9 ∨ coeff (R t) (j+1)=10 :=
  right228_interior_rule R rotation h t j ((interior_clock_exact t).mpr ht) hw hdouble hzero

#print axioms interior_clock_exact
#print axioms right228_interior_rule
#print axioms right228_listed_interior_rule
end N76RightInteriorCoherence
