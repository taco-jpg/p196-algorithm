import P196.Bands.Interfaces.InterfaceSymmetry.Cuts

/-! Complementation of actual quotient carries and isolated updates. -/

namespace PaperInterfaceSymmetry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

def complementRow (u : Row) : Row := fun i=>18-u i

theorem complement_carry_digit (s a : Nat) (hs : s≤18) (ha : a≤1) :
    f (18-s) (1-a)=1-f s a ∧ g (18-s) (1-a)=9-g s a := by
  unfold f g
  omega

def complemented (u : Profile) : Profile where
  row:=complementRow u.row
  bounded:=fun _=>by unfold complementRow; omega
  lo:=u.lo
  hi:=u.hi
  ordered:=u.ordered
  low:=18-u.low
  high:=18-u.high
  low_non9:=by have hs:=u.low_bound; have hn:=u.low_non9; omega
  high_non9:=by have hs:=u.high_bound; have hn:=u.high_non9; omega
  left_tail:=fun i hi=>by change 18-u.row i=18-u.low; rw [u.left_tail i hi]
  right_tail:=fun i hi=>by change 18-u.row i=18-u.high; rw [u.right_tail i hi]

theorem complemented_left (u : Profile) :
    (complemented u).left=fun i=>1-u.left i := by
  apply (complemented u).left_eq
  refine ⟨fun i=>show 1-u.left i≤1 from by omega,?_⟩
  intro i
  change 1-u.left (i+1)=f (18-u.row i) (1-u.left i)
  rw [u.left_spec.2,(complement_carry_digit _ _ (u.bounded i) (u.left_spec.1 i)).1]

theorem complemented_right (u : Profile) :
    (complemented u).right=fun i=>1-u.right i := by
  apply (complemented u).right_eq
  refine ⟨fun i=>show 1-u.right i≤1 from by omega,?_⟩
  intro i
  change 1-u.right (i-1)=f (18-u.row i) (1-u.right i)
  rw [u.right_spec.2,(complement_carry_digit _ _ (u.bounded i) (u.right_spec.1 i)).1]

theorem update_complement (u : Profile) (d : Bool) :
    ((complemented u).update d).row=complementRow (u.update d).row := by
  funext i
  change updateRow d (complemented u) i=18-updateRow d u i
  simp only [updateRow]
  rw [complemented_left,complemented_right]
  change g (18-u.row i) (1-u.left i)+
    g (18-u.row (i-offset d)) (1-u.right (i-offset d))=_
  rw [(complement_carry_digit _ _ (u.bounded i) (u.left_spec.1 i)).2,
    (complement_carry_digit _ _ (u.bounded _) (u.right_spec.1 _)).2]
  have ha : g (u.row i) (u.left i)<10:=Nat.mod_lt _ (by decide)
  have hb : g (u.row (i-offset d)) (u.right (i-offset d))<10:=Nat.mod_lt _ (by decide)
  omega

theorem run_complement (ds : List Bool) (u : Profile) :
    (run ds (complemented u)).row=complementRow (run ds u).row := by
  induction ds generalizing u with
  | nil => rfl
  | cons d ds ih =>
      change (run ds ((complemented u).update d)).row=_
      calc
        _=(run ds (complemented (u.update d))).row:=run_ext ds _ _ (update_complement u d)
        _=complementRow (run ds (u.update d)).row:=ih _

theorem complement_shift (v : Int) (u : Row) :
    complementRow (shiftRow v u)=shiftRow v (complementRow u) := rfl

theorem complement_reflect (u : Row) :
    complementRow (reflect u)=reflect (complementRow u) := rfl

theorem run_complement_reflection (ds : List Bool) (u : Profile) :
    (run ds (complemented u.reflected)).row=
      shiftRow (overflows ds) (complementRow (reflect (run ds u).row)) := by
  rw [run_complement,run_reflection,complement_shift]

end PaperInterfaceSymmetry

#print axioms PaperInterfaceSymmetry.complement_carry_digit
#print axioms PaperInterfaceSymmetry.update_complement
#print axioms PaperInterfaceSymmetry.run_complement
#print axioms PaperInterfaceSymmetry.run_complement_reflection
