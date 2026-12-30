import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackwardAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackward
open Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source56_ports (s r b y : Nat) (hr : r≤18) (hb : b≤1)
    (source : s=7 ∨ s=16) (future : y=11 ∨ y=15)
    (image : y=(r+(s+1)/10)%10+(s+(r+b)/10)%10) :
    ((r=4 ∨ r=13) ∧ y=11) ∨ ((r=8 ∨ r=17) ∧ y=15) := by
  have quotient : (r+b)/10≤1 := by omega
  have quotient_values : (r+b)/10=0 ∨ (r+b)/10=1 := by omega
  rcases source with seven | sixteen
  · rw [seven] at image
    change y=r%10+(7+(r+b)/10)%10 at image
    have remainder : (7+(r+b)/10)%10=7+(r+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [remainder] at image
    have source_quotient : r/10=0 ∨ r/10=1 := by omega
    rcases quotient_values with hq | hq <;>
      rcases source_quotient with hrq | hrq <;>
      rw [hq] at image <;> omega
  · rw [sixteen] at image
    change y=(r+1)%10+(16+(r+b)/10)%10 at image
    have remainder : (16+(r+b)/10)%10=6+(r+b)/10 := by omega
    rw [remainder] at image
    have source_quotient : (r+1)/10=0 ∨ (r+1)/10=1 := by omega
    rcases quotient_values with hq | hq <;>
      rcases source_quotient with hrq | hrq <;>
      rw [hq] at image <;> omega

def Selected (z l r out : Nat) : Prop :=
  (z=3 ∧ l=12 ∧ r=0 ∧ out=4) ∨
  (z=8 ∧ l=6 ∧ r=1 ∧ out=13) ∨
  (z=8 ∧ l=8 ∧ r=1 ∧ out=17)

theorem backward_selection (y a t z : Nat) (n : Fin 19) (p q r : Fin 2)
    (source : SourcePort y a t z)
    (gate53 : (n.val+p.val)/10=a)
    (gate55 : (next55 t n.val p.val q.val+r.val)/10=if z=3 then 1 else 0)
    (future : next56 t n.val p.val q.val r.val=4 ∨
      next56 t n.val p.val q.val r.val=13 ∨
      next56 t n.val p.val q.val r.val=8 ∨
      next56 t n.val p.val q.val r.val=17) :
    Selected z (next55 t n.val p.val q.val) r.val
      (next56 t n.val p.val q.val r.val) := by
  have checked : ∀ (i : Fin 6) (n : Fin 19) (p q r : Fin 2),
      let f := Families.getD i.val (0,0,0,0)
      (n.val+p.val)/10=f.2.1 →
      (next55 f.2.2.1 n.val p.val q.val+r.val)/10=(if f.2.2.2=3 then 1 else 0) →
      (next56 f.2.2.1 n.val p.val q.val r.val=4 ∨
       next56 f.2.2.1 n.val p.val q.val r.val=13 ∨
       next56 f.2.2.1 n.val p.val q.val r.val=8 ∨
       next56 f.2.2.1 n.val p.val q.val r.val=17) →
      Selected f.2.2.2 (next55 f.2.2.1 n.val p.val q.val) r.val
        (next56 f.2.2.1 n.val p.val q.val r.val) := by
    unfold Selected
    decide +kernel
  simp only [SourcePort,Families,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at source
  rcases source with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact checked 0 n p q r gate53 gate55 future
  · exact checked 1 n p q r gate53 gate55 future
  · exact checked 2 n p q r gate53 gate55 future
  · exact checked 3 n p q r gate53 gate55 future
  · exact checked 4 n p q r gate53 gate55 future
  · exact checked 5 n p q r gate53 gate55 future

theorem low55_separated (z l r out : Nat) (h : Selected z l r out) :
    (norm [7,6,3,5,8,6,z,l] (leftLow 55 (cut 55))).2 ≠ r := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> decide

#print axioms source56_ports
#print axioms backward_selection
#print axioms low55_separated
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackward
