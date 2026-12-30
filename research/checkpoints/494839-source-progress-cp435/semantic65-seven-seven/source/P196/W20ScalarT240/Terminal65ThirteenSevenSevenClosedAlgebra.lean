import P196.W20ScalarT240.Terminal65SeventeenTwoThreeFutureAlgebra

namespace W20ScalarT240.Terminal65ThirteenSevenSevenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem moving68_six_zero (w d : Nat) (hw : w≤18) (hd : d≤1)
    (image : ((step 68 [3,18,5,6,w] d).take 4).getD 3 0=6) : w=0 := by
  have quotient : (w+d)/10≤1 := by omega
  change w%10+(6+(w+d)/10)%10=6 at image
  have reduced : (6+(w+d)/10)%10=6+(w+d)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [reduced] at image
  omega

theorem moving68_zero_next (w k : Nat) (hw : w≤18) (hk : k≤1) :
    ((step 68 [3,18,5,6,0,w] k).take 5).getD 4 0=
      w%10+(w+k)/10 ∧ w%10+(w+k)/10≤10 := by
  have quotient : (w+k)/10≤1 := by omega
  have residue := Nat.mod_lt w (by decide : 0<10)
  constructor
  · change w%10+((w+k)/10)%10=w%10+(w+k)/10
    rw [Nat.mod_eq_of_lt (by omega : (w+k)/10<10)]
  · omega

theorem scalar68_nonzero (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+68)≠0 := by
  rcases hb with rfl | rfl | rfl
  all_goals decide

def row70 (v : Fin 11) (a : Fin 2) : List Nat :=
  (step 69 [12,14,11,6,v.val] a.val).take 5
def row71 (v : Fin 11) (a b : Fin 2) : List Nat :=
  (step 70 (row70 v a) b.val).take 5
def row72 (v : Fin 11) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 v a b) c.val).take 5
def row73 (v : Fin 11) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 v a b c) d.val).take 4

def LateResult (q : List Nat) : Prop :=
  (q.take 3=[11,12,13] ∧ 4≤q.getD 3 0 ∧ q.getD 3 0≤14) ∨
  q.take 3=[11,12,14] ∨
  (q.take 3=[11,12,15] ∧ q.getD 3 0∈[6,7,8,9,10,11,15])

private instance (q : List Nat) : Decidable (LateResult q) := by
  unfold LateResult
  infer_instance

/-- New fifth-column extension only: eleven source values and four fresh bits.
The earlier fourth-column certificate is imported without recomputation. -/
private theorem new_fifth_cells : ∀ v : Fin 11, ∀ a b c d : Fin 2,
    LateResult (row73 v a b c d) := by
  decide +kernel

theorem fifth_certificate (v : Fin 11) (a b c d : Fin 2) :
    LateResult (row73 v a b c d) :=
  new_fifth_cells v a b c d

#print axioms moving68_six_zero
#print axioms moving68_zero_next
#print axioms scalar68_nonzero
#print axioms fifth_certificate
end W20ScalarT240.Terminal65ThirteenSevenSevenClosed
