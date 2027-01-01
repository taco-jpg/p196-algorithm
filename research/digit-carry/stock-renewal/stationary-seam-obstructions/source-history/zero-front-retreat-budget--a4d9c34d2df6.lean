import P196.FoldedCarryTransducer.Definitions
namespace Fusion196.ZeroFrontRetreatBudget
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true

def zeroPort (g:Nat):State:=⟨g,0,0,if g=0 then -1 else 0,true⟩
def credit (q:Nat):Nat:=if q≤1 then 0 else if q≤3 then 1 else if q≤7 then 2 else 3

def Front (g x y r:Nat) (s u:State):Prop :=
  g≤1 ∧ 0<x ∧ Transition (zeroPort g) 0 s ∧ Transition s x u ∧
  r=emit (zeroPort g) 0 s.high ∧ y=if r=1 then 1 else emit s x u.high

theorem flat_formula (x y r:Nat) (s u:State) (h:Front 0 x y r s u):
    (r=1∧9≤x∧y=1)∨(r=0∧y=2*x+u.high∧u.high≤1):=by
  rcases h with ⟨_,hx,h0,h1,hr,hy⟩
  rcases h0 with ⟨_,_,hb,_,hS⟩
  have hl:s.low=0:=by rw [hS];rfl
  have hg:s.overflow=0:=by rw [hS];rfl
  simp [zeroPort,emit] at hr
  have hR:r=s.high:=by omega
  rcases h1 with ⟨hX,_,hU,hHi,_⟩
  rcases (show s.high=0∨s.high=1 by omega) with hh|hh
  · right
    have hA:x+u.high<10:=by omega
    have hB:x<10:=by omega
    have hr0:r=0:=by omega
    rw [hr0] at hy
    simp [emit,hg,hl] at hy
    exact ⟨hr0,by omega,hU⟩
  · left
    have hr1:r=1:=by omega
    rw [hr1] at hy
    exact ⟨hr1,by omega,by simpa using hy⟩

theorem growth_formula (x y r:Nat) (s u:State) (h:Front 1 x y r s u):
    r=0 ∧ (x≤8→y=x):=by
  rcases h with ⟨_,hx,h0,h1,hr,hy⟩
  rcases h0 with ⟨_,_,hb,_,hS⟩
  have hl:s.low=0:=by rw [hS];rfl
  have hg:s.overflow=1:=by rw [hS];rfl
  simp [zeroPort,emit] at hr
  refine ⟨hr,?_⟩
  intro hX
  rcases h1 with ⟨_,_,hU,hHi,_⟩
  have hA:s.high=0:=by omega
  have hd:s.delay=0:=by rw [hS,hA];rfl
  rw [hr] at hy
  simp [emit,hl,hg,hd] at hy
  omega

theorem local_budget (g x y r:Nat) (s u:State) (h:Front g x y r s u):
    4*r+credit y≤1-g+credit x:=by
  rcases (show g=0∨g=1 by have:=h.1;omega) with rfl|rfl
  · rcases flat_formula _ _ _ _ _ h with ⟨rfl,hx,rfl⟩|⟨rfl,hy,hb⟩
    · simp [credit,show ¬x≤1 by omega,show ¬x≤3 by omega,show ¬x≤7 by omega]
    · by_cases hx1:x≤1 <;> by_cases hx3:x≤3 <;> by_cases hx7:x≤7 <;>
        by_cases hy1:y≤1 <;> by_cases hy3:y≤3 <;> by_cases hy7:y≤7 <;>
        simp [credit,hx1,hx3,hx7,hy1,hy3,hy7] <;> omega
  · obtain ⟨rfl,hy⟩:=growth_formula _ _ _ _ _ h
    by_cases hx:x≤8
    · rw [hy hx];simp
    · by_cases hx1:x≤1 <;> by_cases hx3:x≤3 <;> by_cases hx7:x≤7 <;>
        by_cases hy1:y≤1 <;> by_cases hy3:y≤3 <;> by_cases hy7:y≤7 <;>
        simp [credit,hx1,hx3,hx7,hy1,hy3,hy7] <;> omega

def total (f:Nat→Nat) : Nat→Nat
  |0=>0
  |n+1=>total f n+f n

theorem telescope (g q r:Nat→Nat) (s u:Nat→State) (T:Nat)
    (h:∀t,t<T→Front (g t) (q t) (q (t+1)) (r t) (s t) (u t)):
    4*total r T+credit (q T)≤total (fun t=>1-g t) T+credit (q 0):=by
  induction T with
  |zero=>simp [total]
  |succ T ih=>
    have h0:=ih (fun t ht=>h t (by omega))
    have h1:=local_budget _ _ _ _ _ _ (h T (by omega))
    simp only [total,Nat.succ_eq_add_one]
    omega

theorem cyclic (g q r:Nat→Nat) (s u:Nat→State) (T:Nat)
    (h:∀t,t<T→Front (g t) (q t) (q (t+1)) (r t) (s t) (u t))
    (hRet:q T=q 0):4*total r T≤total (fun t=>1-g t) T:=by
  have he:=telescope g q r s u T h
  rw [hRet] at he
  omega

#print axioms flat_formula
#print axioms growth_formula
#print axioms local_budget
#print axioms cyclic
end Fusion196.ZeroFrontRetreatBudget
