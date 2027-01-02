import Std
namespace ImmediateBirthRankBudget
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def pot (q : Nat) : Nat :=
  if q<2 then 0 else if q<4 then 1 else if q<8 then 2
  else if q<16 then 3 else 4

theorem flat_finite : ∀ q : Fin 19, ∀ h : Fin 2,
    0<q.val → 2*q.val+h.val≤18 →
    pot q.val+1≤pot (2*q.val+h.val) := by decide

theorem growth_finite : ∀ q : Fin 19, 9≤q.val →
    pot q.val≤3+pot (1+q.val%10) := by decide

theorem flat_gain (q h : Nat) (hq : 0<q ∧ q≤18)
    (hh : h≤1) (hf : 2*q+h≤18) :
    pot q+1≤pot (2*q+h) := by
  exact flat_finite ⟨q,by omega⟩ ⟨h,by omega⟩ hq.1 hf

theorem growth_loss (q : Nat) (hq : 9≤q ∧ q≤18) :
    pot q≤3+pot (1+q%10) := by
  exact growth_finite ⟨q,by omega⟩ hq.1

/-- Exact inner cap pair with nonborrow: G preserves q and ordinary F
    emits normalized low/high digits with center incoming carry one. -/
theorem inner_G (q : Nat) (h : 10≤q ∧ q≤17) :
    9+(q+1)%10=q := by omega

theorem inner_F (q a : Nat) (hq : 10≤q ∧ q≤17) (ha : a≤1) :
    (q+a-10)+(q+1-10)=2*q+a-19 := by omega

theorem cooldown_two_flats (a b : Nat) (ha : a≤1) (hb : b≤1) :
    let q1 := 2*17+a-19
    let q2 := 2*q1+b-19
    15≤q1 ∧ q1≤16 ∧ 11≤q2 ∧ q2≤14 := by
  dsimp
  omega

inductive Event where
  | F | B | G

def flats : List Event → Nat
  | [] => 0
  | .G::xs => flats xs
  | .F::xs => 1+flats xs
  | .B::xs => 1+flats xs

def growths : List Event → Nat
  | [] => 0
  | .G::xs => 1+growths xs
  | .F::xs => growths xs
  | .B::xs => growths xs

def borrows : List Event → Nat
  | [] => 0
  | .B::xs => 1+borrows xs
  | .F::xs => borrows xs
  | .G::xs => borrows xs

/-- Cooldown is the number of nonborrow flat clocks still required after
    the most recent B before another B or the final low-q contact. -/
inductive Cooldown : Nat → Nat → List Event → Prop
  | nil (d : Nat) : Cooldown d d []
  | flat {d e : Nat} {xs : List Event} :
      Cooldown (d-1) e xs → Cooldown d e (.F::xs)
  | grow {d e : Nat} {xs : List Event} :
      Cooldown d e xs → Cooldown d e (.G::xs)
  | borrow {e : Nat} {xs : List Event} :
      Cooldown 3 e xs → Cooldown 0 e (.B::xs)

theorem recovery_budget {d e : Nat} {xs : List Event}
    (h : Cooldown d e xs) : 4*borrows xs+d ≤ flats xs+e := by
  induction h with
  | nil d => simp [flats,borrows]
  | flat h ih => simp only [flats,borrows]; omega
  | grow h ih => simpa only [flats,borrows] using ih
  | borrow h ih => simp only [flats,borrows]; omega

/-- Physical outer head transitions; the two types of flat have the
    same formula because B is a borrowing event only at the center. -/
inductive HeadPath : Nat → Nat → List Event → Prop
  | nil (q : Nat) : HeadPath q q []
  | flat {q h e : Nat} {xs : List Event} :
      0<q ∧ q≤18 → h≤1 → 2*q+h≤18 →
      HeadPath (2*q+h) e xs → HeadPath q e (.F::xs)
  | borrow {q h e : Nat} {xs : List Event} :
      0<q ∧ q≤18 → h≤1 → 2*q+h≤18 →
      HeadPath (2*q+h) e xs → HeadPath q e (.B::xs)
  | grow {q e : Nat} {xs : List Event} :
      9≤q ∧ q≤18 → HeadPath (1+q%10) e xs →
      HeadPath q e (.G::xs)

theorem head_budget {q e : Nat} {xs : List Event}
    (h : HeadPath q e xs) :
    flats xs+pot q ≤ 3*growths xs+pot e := by
  induction h with
  | nil q => simp [flats,growths]
  | @flat q h e xs hq hh hf hp ih =>
    have hg := flat_gain q h hq hh hf
    simp only [flats,growths]
    omega
  | @borrow q h e xs hq hh hf hp ih =>
    have hg := flat_gain q h hq hh hf
    simp only [flats,growths]
    omega
  | @grow q e xs hq hp ih =>
    have hg := growth_loss q hq
    simp only [flats,growths]
    omega

theorem multiplicative_rank (r r' F G B : Nat)
    (stock : 2*r=G+2*B)
    (width : 2*r'=2*r+G)
    (four : ∃ j : Nat, G=4*j)
    (recover : 4*B≤F) (head : F≤3*G+1)
    (borrowed : 1≤B) :
    7*r≤5*r' ∧ r'+1≤2*r := by
  rcases four with ⟨j,hj⟩
  omega

#print axioms flat_finite
#print axioms growth_finite
#print axioms flat_gain
#print axioms growth_loss
#print axioms inner_G
#print axioms inner_F
#print axioms cooldown_two_flats
#print axioms recovery_budget
#print axioms head_budget
#print axioms multiplicative_rank
end ImmediateBirthRankBudget
