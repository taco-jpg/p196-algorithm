import VirtualPalindromicHalf

namespace Fusion196.VirtualPalindromicPhysical
open Agent107.FoldedTransducer Fusion196.VirtualPalindromicHalf
set_option autoImplicit false
set_option warningAsError true

def low (p:Nat→State) (i:Nat):Nat:=(p i).low
def high (p:Nat→State) (i:Nat):Nat:=(p i).high

theorem carry_data {L : Nat} {q : Nat→Nat} {p : Nat→State}
    (hA : Accepts L q p) :
    low p 0=0 ∧
    (∀ i,i<L/2→low p (i+1)=(q i+low p i)/10) ∧
    (∀ i,i<L/2→high p i=(q i+high p (i+1))/10) ∧
    (∀ i,i<L/2→q i≤18) ∧
    (∀ i,i≤L/2→low p i≤1) ∧
    (∀ i,i≤L/2→high p i≤1) ∧
    (∀ i,i≤L/2→(p i).overflow=(p 0).overflow) ∧
    high p 0=(p 0).overflow := by
  obtain ⟨⟨g,hg,h0⟩,ht,hterm⟩:=hA
  have hl0:low p 0=0:=by simp [low,h0,initial]
  have hl:∀i,i<L/2→low p (i+1)=(q i+low p i)/10:=by
    intro i hi
    obtain ⟨_,_,_,_,he⟩:=ht i hi
    have H := congrArg State.low he
    exact H
  have hh:∀i,i<L/2→high p i=(q i+high p (i+1))/10:=by
    intro i hi
    exact (ht i hi).2.2.2.1.symm
  have hq:∀i,i<L/2→q i≤18:=fun i hi=>(ht i hi).1
  have hlo:∀i,i≤L/2→low p i≤1:=by
    intro i hi
    induction i with
    |zero=>simp [hl0]
    |succ i ih=>
      have hi':i<L/2:=by omega
      have h1:=ih (by omega)
      have h2:=hl i hi'
      have h3:=hq i hi'
      omega
  have hhi:∀i,i≤L/2→high p i≤1:=by
    intro i hi
    cases i with
    |zero=>simpa [high,h0,initial] using hg
    |succ i=>exact (ht i (by omega)).2.2.1
  have ho:∀i,i≤L/2→(p i).overflow=(p 0).overflow:=by
    intro i hi
    induction i with
    |zero=>rfl
    |succ i ih=>
      obtain ⟨_,_,_,_,he⟩:=ht i (by omega)
      have H := congrArg State.overflow he
      exact H.trans (ih (by omega))
  exact ⟨hl0,hl,hh,hq,hlo,hhi,ho,by simp [high,h0,initial]⟩

theorem even_flat_output {m : Nat} {q : Nat→Nat} {p : Nat→State}
    (hA : Accepts (2*m) q p)
    (hPal : Pal m q) (hg : (p 0).overflow=0) :
    Pal m (fun i=>emit (p i) (q i) (p (i+1)).high) := by
  have hn:(2*m)/2=m:=by omega
  obtain ⟨hl0,hl,hh,hq,hlb,hhb,ho,hh0⟩:=carry_data hA
  rw [hn] at hl hh hq hlb hhb ho
  have he : high p m=low p m := by
    have ht:=hA.2.2
    have h' : low p m=high p m := by
      simpa [hn,inputCenter,show (2*m)%2=0 by omega,Terminal,high,low] using ht.2
    exact h'.symm
  have hM:=even_flat_pal m q (low p) (high p) hPal hl hh hl0
    (by rw [hh0,hg]) he
  intro i hi
  have hi':m-1-i<m:=by omega
  have hg1:=ho i (by omega)
  have hg2:=ho (m-1-i) (by omega)
  rw [hg] at hg1 hg2
  simpa [emit,hg1,hg2,FE,LD,HD,low,high] using hM i hi

def virtualOutput (m:Nat)(q:Nat→Nat)(p:Nat→State)(i:Nat):Nat:=
  if i=m then (terminalCenter (p m) none).getD 0 / 2
  else emit (p i) (q i) (p (i+1)).high

theorem even_grow_virtual_output {m : Nat} {q : Nat→Nat} {p : Nat→State}
    (hm:0<m) (hA : Accepts (2*m) q p) (hPal:Pal m q)
    (hg:(p 0).overflow=1) (hq0:10≤q 0) :
    Pal (m+1) (virtualOutput m q p) := by
  have hn:(2*m)/2=m:=by omega
  obtain ⟨hl0,hl,hh,hq,hlb,hhb,ho,hh0⟩:=carry_data hA
  rw [hn] at hl hh hq hlb hhb ho
  have he : high p m=low p m := by
    have ht:=hA.2.2
    unfold Terminal at ht
    have h' : low p m=high p m := by
      simpa [hn,inputCenter,show (2*m)%2=0 by omega,high,low] using ht.2
    exact h'.symm
  have hD:∀i,i<m→(p (i+1)).delay.toNat=HD q (high p) i:=by
    intro i hi
    obtain ⟨_,_,_,_,he⟩:=hA.2.1 i (by omega)
    have hg0:=ho i (by omega)
    rw [hg] at hg0
    have H := congrArg (fun s : State=>s.delay.toNat) he
    simpa [nextState,hg0,HD,high] using H
  have d0:(p 0).delay.toNat=1:=by
    obtain ⟨g,_,h0⟩:=hA.1
    have hg':g=1:=by simpa [h0,initial] using hg
    subst g
    simp [h0,initial]
  have H:=even_grow_virtual_pal m q (low p) (high p) hm hPal hl hh hl0 he
    hq0 hq hlb (hhb m (by omega))
  have eq:∀i,i≤m→virtualOutput m q p i=growVirtual m q (low p) (high p) i:=by
    intro i hi
    by_cases he:i=m
    · subst i
      have hg1:=ho m (by omega)
      rw [hg] at hg1
      have hd:=hD (m-1) (by omega)
      rw [show m-1+1=m by omega] at hd
      simp [virtualOutput,growVirtual,terminalCenter,hg1,hd]
    have hg1:=ho i (by omega)
    rw [hg] at hg1
    by_cases h0:i=0
    · subst i
      simp [virtualOutput,growVirtual,show 0≠m by omega,emit,hg,d0,LD,low]
    have hd:=hD (i-1) (by omega)
    rw [show i-1+1=i by omega] at hd
    simp [virtualOutput,growVirtual,he,h0,emit,hg1,LD,low,hd]
  intro i hi
  rw [eq i (by omega),eq (m+1-1-i) (by omega)]
  exact H i hi

#print axioms carry_data
#print axioms even_flat_output
#print axioms even_grow_virtual_output
end Fusion196.VirtualPalindromicPhysical
