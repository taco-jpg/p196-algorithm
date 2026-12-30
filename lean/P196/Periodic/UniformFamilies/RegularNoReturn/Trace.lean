import P196.Periodic.UniformFamilies.RegularNoReturn.Table
import P196.Nondecimal.KnownFamilies.CarryItineraryRigidity.CenterItinerary
import P196.Periodic.Bulk.BulkArithmetic.Scalar

/-! Complete actual carry words for the sixteen symbolic edges. The finite
block traces are literal computations; each unbounded neutral run retains
its proved entering carry. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily

def outgoing (b : Nat) (w : List Nat) (c : Nat) : List Nat := (Paper213.carries b w c).tail

theorem carries_cons_outgoing (b : Nat) (w : List Nat) (c : Nat) :
    Paper213.carries b w c=c::outgoing b w c := by cases w <;> rfl

theorem outgoing_nil (b c : Nat) : outgoing b [] c=[] := rfl

theorem outgoing_cons (b v c : Nat) (w : List Nat) :
    outgoing b (v::w) c=((v+c)/b)::outgoing b w ((v+c)/b) := by
  exact carries_cons_outgoing b w ((v+c)/b)

theorem outgoing_append (b : Nat) (u w : List Nat) (c : Nat) :
    outgoing b (u++w) c=outgoing b u c++outgoing b w (norm b u c).2 := by
  induction u generalizing c with
  | nil => rfl
  | cons v u ih => rw [List.cons_append,outgoing_cons,outgoing_cons,norm_cons,ih,List.cons_append]

theorem outgoing_neutral (n c : Nat) (hc : c≤1) :
    outgoing 10 (List.replicate n 9) c=List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have he : (9+c)/10=c := (PaperBulkArithmetic.neutral_column 10 c (by omega) hc).1
      rw [List.replicate_succ,outgoing_cons,he,ih]
      rw [List.replicate_succ]

theorem outgoing_neutral_band (n e f g : Nat) (L C R DL DC DR : List Nat)
    (he : e≤1) (hf : f≤1) (hL : norm 10 L 0=(DL,e))
    (hC : norm 10 C e=(DC,f)) (hR : norm 10 R f=(DR,g)) :
    outgoing 10 (band L 9 C 9 R n) 0=
      outgoing 10 L 0++(List.replicate n e++(outgoing 10 C e++
        (List.replicate n f++outgoing 10 R f))) := by
  unfold band
  rw [outgoing_append,hL]
  simp only
  rw [outgoing_append,outgoing_neutral n e he,
    norm_replicate_neutral 10 (by omega) n e he]
  simp only
  rw [outgoing_append,hC]
  simp only
  rw [outgoing_append,outgoing_neutral n f hf,
    norm_replicate_neutral 10 (by omega) n f hf]

def carryWord (t r : Nat) : List Nat :=
  let a:=balancedRow t
  0::(outgoing 10 a.loQ 0++(List.replicate (r-a.cut) a.e++
    (outgoing 10 a.midQ a.e++(List.replicate (r-a.cut) a.f++outgoing 10 a.hiQ a.f))))

theorem phase_complete_carries (t r : Nat) (ht : t<16) (hr : 20≤r) :
    Paper213.carries 10 (pairs (phaseWord t r)) 0=carryWord t r := by
  have h := edge_data ⟨t,ht⟩
  rw [←balanced_phase t r (by omega) hr,row_pairs _ _ h.1,h.2.1,
    show (balancedRow t).y+(balancedRow t).x=9 by simpa only [Nat.add_comm] using h.2.1,
    carries_cons_outgoing]
  unfold carryWord
  congr 1
  exact outgoing_neutral_band _ _ _ _ _ _ _ _ _ _ h.2.2.1 h.2.2.2.1 rfl rfl rfl

theorem actual_overflow (t r : Nat) (ht : t<16) (hr : 20≤r) :
    (norm 10 (pairs (phaseWord t r)) 0).2=(balancedRow t).g := by
  have h := edge_data ⟨t,ht⟩
  rw [←balanced_phase t r (by omega) hr,row_norm _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1]

theorem overflow_table : ∀ t : Fin 16,
    (balancedRow t.val).g=([0,0,0,0,1,0,1,0,1,0,0,1,0,1,0,1][t.val]?).getD 0 := by
  decide +kernel

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.phase_complete_carries
#print axioms PaperRegularNoReturn.actual_overflow
#print axioms PaperRegularNoReturn.overflow_table
