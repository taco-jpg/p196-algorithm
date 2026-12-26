import P196.UniformSixRelaxationProbe.FinitePrefixMonitor
import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor

/-! Singleton proper-prefix counters for the three original inherited machines.
The generic local proof reuses the accepted stream induction. Concrete predicates
retain all-offset parity, original low inlets, and original terminal tests.
No saved tuple, graph completeness, physical Entry, or original196 claim follows. -/
namespace UniformSixRelaxationProbe.FiniteSingletonPrefixCodec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

universe u

abbrev State (m : Nat) := Fin m

def decode {m : Nat} (q : State m) (k : Nat) : Prop :=
  0<k ∧ k<m ∧ k=q.val

def reset {m : Nat} (hm : 2≤m) : State m := ⟨0,by omega⟩

/-- A later proper-prefix token cannot also be a fresh head token.
No restriction on the terminal token is required. -/
def HeadSeparated {α : Type u} (m : Nat) (p : Nat → α → Prop) : Prop :=
  ∀ j, 0<j → j+1<m → ∀ x, p 0 x → ¬p j x

def delta {α : Type u} {m : Nat} (hm : 2≤m)
    (p : Nat → α → Prop) [∀ j x, Decidable (p j x)]
    (q : State m) (x : α) : State m :=
  if p 0 x then ⟨1,by omega⟩
  else if hq : 0<q.val ∧ q.val+1<m then
    if p q.val x then ⟨q.val+1,hq.2⟩ else reset hm
  else reset hm

def monitorOK {α : Type u} {m : Nat}
    (p : Nat → α → Prop) (q : State m) (x : α) : Prop :=
  ¬(q.val=m-1 ∧ p (m-1) x)

theorem decode_reset {m : Nat} (hm : 2≤m) :
    decode (reset hm)=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  constructor
  · rintro ⟨hpos,_,heq⟩
    change k=0 at heq
    omega
  · intro h
    exact False.elim h

theorem decode_step {α : Type u} {m : Nat} (hm : 2≤m)
    (p : Nat → α → Prop) [∀ j x, Decidable (p j x)]
    (hs : HeadSeparated m p) (q : State m) (x : α) :
    decode (delta hm p q x)=
      FinitePrefixMonitor.step m p (decode q) x := by
  funext k
  apply propext
  change (0<k ∧ k<m ∧ k=(delta hm p q x).val) ↔
    (0<k ∧ k<m ∧ p (k-1) x ∧
      (k=1 ∨ (0<k-1 ∧ k-1<m ∧ k-1=q.val)))
  by_cases hhead : p 0 x
  · have hv : (delta hm p q x).val=1 := by simp [delta,hhead]
    rw [hv]
    constructor
    · rintro ⟨hpos,hlt,heq⟩
      subst k
      exact ⟨hpos,hlt,hhead,Or.inl rfl⟩
    · rintro ⟨hpos,hlt,hpk,hprev⟩
      rcases hprev with hone | ⟨hprevpos,_,_⟩
      · exact ⟨hpos,hlt,hone⟩
      · have hb : (k-1)+1<m := by omega
        exact False.elim (hs (k-1) hprevpos hb x hhead hpk)
  · by_cases hq : 0<q.val ∧ q.val+1<m
    · by_cases hp : p q.val x
      · have hv : (delta hm p q x).val=q.val+1 := by
          simp [delta,hhead,hq,hp]
        rw [hv]
        constructor
        · rintro ⟨hpos,hlt,heq⟩
          subst k
          exact ⟨hpos,hlt,hp,Or.inr ⟨hq.1,q.isLt,rfl⟩⟩
        · rintro ⟨hpos,hlt,hpk,hprev⟩
          rcases hprev with hone | ⟨_,_,hprevEq⟩
          · subst k
            exact False.elim (hhead hpk)
          · refine ⟨hpos,hlt,?_⟩
            omega
      · have hv : (delta hm p q x).val=0 := by
          simp [delta,reset,hhead,hq,hp]
        rw [hv]
        constructor
        · rintro ⟨hpos,_,heq⟩
          omega
        · rintro ⟨_hpos,_hlt,hpk,hprev⟩
          rcases hprev with hone | ⟨_,_,hprevEq⟩
          · subst k
            exact False.elim (hhead hpk)
          · rw [hprevEq] at hpk
            exact False.elim (hp hpk)
    · have hv : (delta hm p q x).val=0 := by
        simp [delta,reset,hhead,hq]
      rw [hv]
      constructor
      · rintro ⟨hpos,_,heq⟩
        omega
      · rintro ⟨hpos,hlt,hpk,hprev⟩
        rcases hprev with hone | ⟨hprevpos,_hprevlt,hprevEq⟩
        · subst k
          exact False.elim (hhead hpk)
        · have hq' : 0<q.val ∧ q.val+1<m := by
            constructor <;> omega
          exact False.elim (hq hq')

theorem monitorOK_iff {α : Type u} {m : Nat} (hm : 2≤m)
    (p : Nat → α → Prop) (q : State m) (x : α) :
    monitorOK p q x ↔
      ¬FinitePrefixMonitor.hit m p (decode q) x := by
  have hpos : 0<m-1 := by omega
  have hlt : m-1<m := by omega
  unfold monitorOK FinitePrefixMonitor.hit decode
  constructor
  · intro h hh
    exact h ⟨hh.1.2.2.symm,hh.2⟩
  · intro h hh
    exact h ⟨⟨hpos,hlt,hh.1.symm⟩,hh.2⟩

abbrev Token := FiniteFourteenStateEightWordMonitor.Token

def firstPredicate (j : Nat) (x : Token) : Prop :=
  x.phase.val%2=j%2 ∧
    (if j<7 then
      x.value.val=([11,2,4,6,14,9,0] : List Nat).getD j 0 ∧
      x.low.val=([0,0,0,1,0,1,0] : List Nat).getD j 0
    else if j=7 then (x.value.val<7 ∨ 9<x.value.val) else False)

def secondPredicate (j : Nat) (x : Token) : Prop :=
  x.phase.val%2=j%2 ∧
    (if j<7 then
      x.value.val=([8,16,14,9,0,0,0] : List Nat).getD j 0 ∧
      x.low.val=([0,1,0,1,0,0,0] : List Nat).getD j 0
    else if j=7 then (x.value.val<2 ∨ 6<x.value.val) else False)

def twelvePredicate (j : Nat) (x : Token) : Prop :=
  x.phase.val%2=j%2 ∧
    (if j<11 then
      x.value.val=([8,12,5,9,0,0,0,7,15,5,11] : List Nat).getD j 0 ∧
      x.low.val=([1,0,1,1,0,0,0,1,0,1,0] : List Nat).getD j 0
    else if j=11 then x.value.val=4 else False)

instance (j : Nat) (x : Token) : Decidable (firstPredicate j x) := by
  unfold firstPredicate
  infer_instance

instance (j : Nat) (x : Token) : Decidable (secondPredicate j x) := by
  unfold secondPredicate
  infer_instance

instance (j : Nat) (x : Token) : Decidable (twelvePredicate j x) := by
  unfold twelvePredicate
  infer_instance

theorem first_head_separated : HeadSeparated 8 firstPredicate := by
  intro j hj hjm x h0 hnext
  have hc : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [firstPredicate] at h0 hnext <;> omega

theorem second_head_separated : HeadSeparated 8 secondPredicate := by
  intro j hj hjm x h0 hnext
  have hc : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [secondPredicate] at h0 hnext <;> omega

theorem twelve_head_separated : HeadSeparated 12 twelvePredicate := by
  intro j hj hjm x h0 hnext
  have hc : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨
      j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [twelvePredicate] at h0 hnext <;> omega

#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms first_head_separated
#print axioms second_head_separated
#print axioms twelve_head_separated
end UniformSixRelaxationProbe.FiniteSingletonPrefixCodec
