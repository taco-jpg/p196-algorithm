import P196.W20ScalarT240.Terminal17FifteenOuterAlgebra

namespace W20ScalarT240.Terminal17SixEightElevenTenEleven
open Terminal76Boundary Terminal17FifteenOuter Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (i a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,11,10+i.val] a.val).take 6
def row19 (i a b : Fin 2) : List Nat := (step 18 (row18 i a) b.val).take 6
def row20 (i a b c : Fin 2) : List Nat := (step 19 (row19 i a b) c.val).take 6
def row21 (i a b c d : Fin 2) : List Nat := (step 20 (row20 i a b c) d.val).take 5

theorem trace : ∀ i a b c d : Fin 2,
    row18 i a=[1,15,12,17,3,1+2*i.val+a.val] ∧
    row19 i a b=[6,7,9,11,11,4+2*i.val+a.val] ∧
    row20 i a b c=[12,15,9,3,3,9+4*i.val+2*a.val+c.val] ∧
    row21 i a b c d=[9,5,13,6,
      (9+4*i.val+2*a.val+c.val)%10+3+
        (9+4*i.val+2*a.val+c.val+d.val)/10] := by
  decide +kernel

/-- Only the already accepted ZeroOutput projection is used here. -/
theorem ten_select (a c d e t : Nat)
    (ha : a≤1) (hc : c≤1) (hd : d≤1)
    (eq : t=(9+2*a+c)%10+3+(9+2*a+c+d)/10)
    (out : ZeroOutput t e) : a=0 ∧ c=1 ∧ t=4 ∧ e=0 := by
  have aa : a=0 ∨ a=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases aa with rfl | rfl <;> rcases cc with rfl | rfl
  all_goals
    unfold ZeroOutput at out
    omega

theorem eleven_select (a c d e t : Nat)
    (ha : a≤1) (hc : c≤1) (hd : d≤1)
    (eq : t=(13+2*a+c)%10+3+(13+2*a+c+d)/10)
    (out : ZeroOutput t e) :
    (a=0 ∧ c=0 ∧ t=7) ∨ (a=0 ∧ c=1 ∧ t=8) ∨
    (a=1 ∧ c=0 ∧ t=9 ∧ e=0) := by
  have aa : a=0 ∨ a=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases aa with rfl | rfl <;> rcases cc with rfl | rfl
  all_goals
    unfold ZeroOutput at out
    omega

theorem ten_tail_rows (t : Fin 19) (e f g h : Fin 2)
    (selected : TailSelected 0 t.val e.val f.val g.val h.val)
    (tv : t.val=4) (ev : e.val=0) :
    g.val=1 ∧ tail23 0 t e f=[16,11,8,10,12] ∧
      tail24 0 t e f g=[14,3,18,1,6] ∧
      tail25 0 t e f g h=[8,12,10,7] := by
  have values : ZeroValues t.val e.val :=
    Or.inr (Or.inr (Or.inr ⟨tv,ev⟩))
  have gone := zero_selection_last _ _ _ _ _ selected values
  have gg : g=(1 : Fin 2) := Fin.ext gone
  have rows := zero_tail_certificate t e f h values
  rcases rows with r | r | r | r
  · omega
  · omega
  · omega
  · exact ⟨gone,r.2.2.1,by simpa only [gg] using r.2.2.2.1,
      by simpa only [gg] using r.2.2.2.2⟩

#print axioms trace
#print axioms ten_select
#print axioms eleven_select
#print axioms ten_tail_rows
end W20ScalarT240.Terminal17SixEightElevenTenEleven
