import P196.InterfaceDynamics.Multiband.Global

/-! The exterior weighted residue uses the actual full width and the actual
overflow. Both are derived from the literal legal multiband transition. -/

namespace PaperMultiBand

open Agent109

def exteriorWeight (l : Layer) (ls : List Layer) (C : Word) : Int :=
  2 * exteriorCharge l.symbol l.block +
    (l.symbol : Int) * ((source (l :: ls) C).length : Int)

theorem legal_width (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (h : LegalStep l ls C l' ls' C') :
    (source (l' :: ls') C').length = (source (l :: ls) C).length +
      Agent2Exterior.overflow l.symbol l.block := by
  obtain ⟨j,κ,ht,hs,hn,hi⟩ := h
  have hh := valid_tail l ls hl
  have hg := actual_overflow_bit l.symbol l.block hh.1.1 hh.1.2.1
  have he := literal_exterior_length l.symbol _ j l.block l'.block ht
  have hc := hi.length_identity hh.2 hC hg
  simp only [source,wrap_length]
  omega

theorem exterior_weight_step (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (h : LegalStep l ls C l' ls' C') :
    exteriorWeight l' ls' C' = 2 * exteriorWeight l ls C +
      18 * ((kOf l.symbol : Int) *
        (2 * (l.block.length : Int) - (source (l :: ls) C).length) -
        carryMass l.block 0 - carryMass l.block.reverse (kOf l.symbol)) := by
  have hw := legal_width l ls C l' ls' C' hl hC h
  obtain ⟨j,κ,ht,hs,hn,hi⟩ := h
  have hh := valid_tail l ls hl
  have hg := actual_overflow_bit l.symbol l.block hh.1.1 hh.1.2.1
  have hcarry : (norm l.block.reverse (kOf l.symbol)).2 =
      Agent2Exterior.overflow l.symbol l.block := by
    simp only [Agent2Exterior.overflow,norm_agrees,kOf_eq_div l.symbol hh.1.2.1]
  have hc := exterior_charge_raw l.symbol l.block _ hg hcarry
  have he := exterior_charge_trim (phase l.symbol) j _ l'.block ht
  rw [he] at hc
  simp only [exteriorWeight,hs,hw,hc,phase_int,Int.natCast_add,
    Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have twice (x y : Int) : x * (y * 2) = 2 * (x * y) := by ac_rfl
  simp only [twice,show (2 * 9 : Int)=18 by decide]
  omega

theorem exterior_weight_step_mod (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (h : LegalStep l ls C l' ls' C') :
    exteriorWeight l' ls' C' % 9 = (2 * exteriorWeight l ls C) % 9 := by
  rw [exterior_weight_step l ls C l' ls' C' hl hC h]
  omega

end PaperMultiBand

#print axioms PaperMultiBand.legal_width
#print axioms PaperMultiBand.exterior_weight_step
