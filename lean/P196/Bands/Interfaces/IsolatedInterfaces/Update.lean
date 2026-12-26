import P196.Bands.Interfaces.IsolatedInterfaces.Fields

/-! Both physical alignment modes preserve isolated profiles. The exact
core bounds and covariance are derived from the unique actual carry fields. -/

namespace PaperIsolatedInterfaces

open Agent109 PaperRunRewrite

def offset (d : Bool) : Int := if d then 1 else 0
def phase (s : Nat) : Nat := 2*tOf s

theorem phase_valid (s : Nat) (hs : s≤18) : phase s≤18 ∧ phase s≠9 := by
  unfold phase tOf kOf
  split <;> omega

noncomputable def updateRow (d : Bool) (u : Profile) : Row := fun i=>
  g (u.row i) (u.left i)+g (u.row (i-offset d)) (u.right (i-offset d))

theorem update_bounded (d : Bool) (u : Profile) : ∀ i,updateRow d u i≤18 := by
  intro i
  have ha:=Nat.mod_lt (u.row i+u.left i) (by decide : 0<10)
  have hb:=Nat.mod_lt (u.row (i-offset d)+u.right (i-offset d)) (by decide : 0<10)
  unfold updateRow g
  omega

theorem update_left_tail (d : Bool) (u : Profile) (i : Int)
    (hi : i<u.lo-1+offset d) : updateRow d u i=phase u.low := by
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  have hl:=reset_left u.row u.left u.left_spec i (u.bounded _)
    (by rw [u.left_tail (i-1) (by omega)]; exact u.low_non9)
  have hr:=reset_right u.row u.right u.right_spec (i-offset d) (u.bounded _)
    (by rw [u.left_tail (i-offset d+1) (by omega)]; exact u.low_non9)
  rw [u.left_tail (i-1) (by omega)] at hl
  rw [u.left_tail (i-offset d+1) (by omega)] at hr
  rw [updateRow,hl,hr,u.left_tail i (by omega),u.left_tail (i-offset d) (by omega),
    g_stable _ u.low_bound]
  unfold phase
  omega

theorem update_right_tail (d : Bool) (u : Profile) (i : Int)
    (hi : u.hi+1≤i) : updateRow d u i=phase u.high := by
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  have hl:=reset_left u.row u.left u.left_spec i (u.bounded _)
    (by rw [u.right_tail (i-1) (by omega)]; exact u.high_non9)
  have hr:=reset_right u.row u.right u.right_spec (i-offset d) (u.bounded _)
    (by rw [u.right_tail (i-offset d+1) (by omega)]; exact u.high_non9)
  rw [u.right_tail (i-1) (by omega)] at hl
  rw [u.right_tail (i-offset d+1) (by omega)] at hr
  rw [updateRow,hl,hr,u.right_tail i (by omega),u.right_tail (i-offset d) (by omega),
    g_stable _ u.high_bound]
  unfold phase
  omega

noncomputable def Profile.update (u : Profile) (d : Bool) : Profile where
  row:=updateRow d u
  bounded:=update_bounded d u
  lo:=u.lo-1+offset d
  hi:=u.hi+1
  ordered:=by have ho:=u.ordered; cases d <;> simp only [offset] <;> omega
  low:=phase u.low
  high:=phase u.high
  low_non9:=(phase_valid u.low u.low_bound).2
  high_non9:=(phase_valid u.high u.high_bound).2
  left_tail:=update_left_tail d u
  right_tail:=update_right_tail d u

def shiftRow (v : Int) (u : Row) : Row := fun i=>u (i-v)

def Profile.shift (u : Profile) (v : Int) : Profile where
  row:=shiftRow v u.row
  bounded:=fun i=>u.bounded (i-v)
  lo:=u.lo+v
  hi:=u.hi+v
  ordered:=by have h:=u.ordered; omega
  low:=u.low
  high:=u.high
  low_non9:=u.low_non9
  high_non9:=u.high_non9
  left_tail:=fun i hi=>u.left_tail (i-v) (by omega)
  right_tail:=fun i hi=>u.right_tail (i-v) (by omega)

def Profile.reflected (u : Profile) : Profile where
  row:=reflect u.row
  bounded:=fun i=>u.bounded (-i)
  lo:=1-u.hi
  hi:=1-u.lo
  ordered:=by have h:=u.ordered; omega
  low:=u.high
  high:=u.low
  low_non9:=u.high_non9
  high_non9:=u.low_non9
  left_tail:=fun i hi=>u.right_tail (-i) (by omega)
  right_tail:=fun i hi=>u.left_tail (-i) (by omega)

theorem update_ext (u v : Profile) (h : u.row=v.row) (d : Bool) :
    (u.update d).row=(v.update d).row := by
  have hl : u.left=v.left:=u.left_eq v.left (by rw [h]; exact v.left_spec)
  have hr : u.right=v.right:=u.right_eq v.right (by rw [h]; exact v.right_spec)
  funext i
  simp only [Profile.update,updateRow,h,hl,hr]

theorem shifted_left (u : Profile) (v : Int) :
    (u.shift v).left=shiftRow v u.left := by
  apply (u.shift v).left_eq
  refine ⟨fun i=>u.left_spec.1 (i-v),?_⟩
  intro i
  change u.left (i+1-v)=f (u.row (i-v)) (u.left (i-v))
  rw [show i+1-v=i-v+1 by omega,u.left_spec.2]

theorem shifted_right (u : Profile) (v : Int) :
    (u.shift v).right=shiftRow v u.right := by
  apply (u.shift v).right_eq
  refine ⟨fun i=>u.right_spec.1 (i-v),?_⟩
  intro i
  change u.right (i-1-v)=f (u.row (i-v)) (u.right (i-v))
  rw [show i-1-v=i-v-1 by omega,u.right_spec.2]

theorem reflected_left (u : Profile) : u.reflected.left=reflect u.right :=
  u.reflected.left_eq _ (reflect_right u.row u.right u.right_spec)

theorem reflected_right (u : Profile) : u.reflected.right=reflect u.left :=
  u.reflected.right_eq _ (reflect_left u.row u.left u.left_spec)

theorem update_translation (u : Profile) (v : Int) (d : Bool) :
    ((u.shift v).update d).row=shiftRow v (u.update d).row := by
  funext i
  change updateRow d (u.shift v) i=updateRow d u (i-v)
  simp only [updateRow]
  rw [shifted_left,shifted_right]
  simp only [Profile.shift,shiftRow]
  rw [show i-offset d-v=i-v-offset d by omega]

theorem update_reflection (u : Profile) (d : Bool) :
    (u.reflected.update d).row=shiftRow (offset d) (reflect (u.update d).row) := by
  funext i
  change updateRow d u.reflected i=updateRow d u (-(i-offset d))
  simp only [updateRow]
  rw [reflected_left,reflected_right]
  simp only [Profile.reflected,reflect]
  rw [show -(i-offset d)-offset d= -i by omega]
  exact Nat.add_comm _ _

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.update_left_tail
#print axioms PaperIsolatedInterfaces.update_right_tail
#print axioms PaperIsolatedInterfaces.update_translation
#print axioms PaperIsolatedInterfaces.update_reflection
