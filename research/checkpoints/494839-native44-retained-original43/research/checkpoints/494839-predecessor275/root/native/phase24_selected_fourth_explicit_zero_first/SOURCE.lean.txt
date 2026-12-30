import P196.W20ScalarT240.Terminal21SelectedFutureAlgebra
import P196.W20ScalarT240.Terminal25TripleFutureAlgebra

namespace W20ScalarT240.Terminal24SelectedFourth
open ExceptionalPrefix Terminal76Boundary Terminal21SelectedFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def LinkProfile (c d v r a t u : Nat) : Prop :=
  Terminal25TripleFuture.Entry r a t u ∧
  v+9=r+9*d ∧ (d=1 → c=1)

theorem step24_third (c : Fin 2) (v a : Nat) :
    ((step 24 [14,3,9+9*c.val,v] a).take 3).getD 2 0 =
      (v+c.val)%10+(9+9*c.val+(v+a)/10)%10 := by
  have ccases : c.val=0 ∨ c.val=1 := by omega
  rcases ccases with h | h <;> simp only [h] <;> rfl

theorem scalar_link (c d v a r : Nat)
    (hc : c≤1) (hd : d≤1) (hv : v≤18) (ha : a≤1)
    (zero : c=0 → d=0) (cut : (v+a)/10=d)
    (row : r=(v+c)%10+(9+9*c+d)%10)
    (cover : r=10 ∨ r=11 ∨ r=14 ∨ r=15 ∨ r=16) :
    v+9=r+9*d := by
  have rlow : 10≤r := by omega
  have ccases : c=0 ∨ c=1 := by omega
  rcases ccases with rfl | rfl
  · have d0 := zero rfl
    rw [d0] at row cut ⊢
    change r=v%10+9 at row
    have vsmall : v<10 := by omega
    have vmod : v%10=v := Nat.mod_eq_of_lt vsmall
    omega
  · have dcases : d=0 ∨ d=1 := by omega
    rcases dcases with rfl | rfl
    · change r=(v+1)%10+8 at row
      have vsmall : v+1<10 := by omega
      have vmod : (v+1)%10=v+1 := Nat.mod_eq_of_lt vsmall
      omega
    · change r=(v+1)%10+9 at row
      have vlarge : 10≤v := by omega
      have vmod : (v+1)%10+10=v+1 := by omega
      omega

theorem future_phase24
    (r e c d : Nat) (q22 q23 q24 q25 : List Nat)
    (profile : FutureProfile r e c d q22 q23 q24 q25) :
    q24=[14,3,9+9*c] := by
  rcases profile with p | p | p | p | p
  · rcases p with ⟨_,_,rfl,_,_,_,q,_⟩
    exact q
  · rcases p with ⟨_,_,rfl,_,_,q,_⟩
    exact q
  · rcases p with ⟨_,_,rfl,_,_,_,q,_⟩
    exact q
  · rcases p with ⟨_,_,rfl,_,_,q,_⟩
    exact q
  · rcases p with ⟨_,_,rfl,_,_,_,q,_⟩
    exact q

theorem selected_phase24_link
    (r21 e21 : Nat) (c23 d24 : Fin 2) (q22 q23 q24 q25pair : List Nat)
    (future : FutureProfile r21 e21 c23.val d24.val q22 q23 q24 q25pair)
    (v : Fin 19) (a24 : Fin 2) (r25 a25 t29 u29 : Nat)
    (cut : (v.val+a24.val)/10=d24.val)
    (entry : Terminal25TripleFuture.Entry r25 a25 t29 u29)
    (edge24 : r25=((step 24 (q24++[v.val]) a24.val).take 3).getD 2 0) :
    LinkProfile c23.val d24.val v.val r25 a25 t29 u29 := by
  have q24eq := future_phase24 r21 e21 c23.val d24.val q22 q23 q24 q25pair future
  have third : r25=(v.val+c23.val)%10+
      (9+9*c23.val+(v.val+a24.val)/10)%10 := by
    calc
      r25=((step 24 (q24++[v.val]) a24.val).take 3).getD 2 0 := edge24
      _=(v.val+c23.val)%10+(9+9*c23.val+(v.val+a24.val)/10)%10 := by
        rw [q24eq]
        exact step24_third c23 v.val a24.val
  rw [cut] at third
  have zero : c23.val=0 → d24.val=0 :=
    profile_cut24 r21 e21 c23.val d24.val q22 q23 q24 q25pair future
  have hc : c23.val≤1 := Nat.le_of_lt_succ c23.isLt
  have hd : d24.val≤1 := Nat.le_of_lt_succ d24.isLt
  have hv : v.val≤18 := Nat.le_of_lt_succ v.isLt
  have ha : a24.val≤1 := Nat.le_of_lt_succ a24.isLt
  have cover := Terminal25TripleFuture.entry_third_cover r25 a25 t29 u29 entry
  have link := scalar_link c23.val d24.val v.val a24.val r25
    hc hd hv ha zero cut third cover
  refine ⟨entry,link,?_⟩
  intro high
  omega

theorem link_fourth_cover
    (c d v r a t u : Nat) (profile : LinkProfile c d v r a t u) (hd : d≤1) :
    (d=0 ∧ (v=1 ∨ v=2 ∨ v=5 ∨ v=6 ∨ v=7)) ∨
    (d=1 ∧ c=1 ∧ (v=10 ∨ v=11 ∨ v=14 ∨ v=15 ∨ v=16)) := by
  rcases profile with ⟨entry,link,high⟩
  rcases entry with p | p | p | p | p | p <;> omega

theorem link_phase29_carry
    (c d v r a t u : Nat) (profile : LinkProfile c d v r a t u) (hd : d≤1) :
    (u=1 ↔ v=1 ∨ v=5 ∨ v=10 ∨ v=14) ∧
    (u=0 ↔ v=2 ∨ v=6 ∨ v=7 ∨ v=11 ∨ v=15 ∨ v=16) := by
  rcases profile with ⟨entry,link,_⟩
  rcases entry with p | p | p | p | p | p <;> omega

theorem link_phase25_carry
    (c d v r a t u : Nat) (profile : LinkProfile c d v r a t u) (hd : d≤1) :
    ((v=1 ∨ v=7 ∨ v=10 ∨ v=16) → a=0) ∧
    ((v=5 ∨ v=6 ∨ v=14 ∨ v=15) → a=1) := by
  rcases profile with ⟨entry,link,_⟩
  rcases entry with p | p | p | p | p | p <;> omega

theorem selected_high_fourth_entry
    (r21 e21 c d v r25 a25 t29 u29 : Nat) (q22 q23 q24 q25pair : List Nat)
    (future : FutureProfile r21 e21 c d q22 q23 q24 q25pair)
    (link : LinkProfile c d v r25 a25 t29 u29) (hd : d≤1) (hv : 10≤v) :
    (r21=13 ∧ e21=0) ∨ r21=17 := by
  have cover := link_fourth_cover c d v r25 a25 t29 u29 link hd
  have c1 : c=1 := by omega
  exact (profile_cut23 r21 e21 c d q22 q23 q24 q25pair future).mp c1

#print axioms step24_third
#print axioms scalar_link
#print axioms selected_phase24_link
#print axioms link_fourth_cover
#print axioms link_phase29_carry
#print axioms link_phase25_carry
#print axioms selected_high_fourth_entry
end W20ScalarT240.Terminal24SelectedFourth
