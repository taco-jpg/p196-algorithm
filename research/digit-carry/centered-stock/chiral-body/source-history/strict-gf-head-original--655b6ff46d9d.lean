import StrictGFHeadSafety
namespace Fusion196.StrictGFHeadSafety
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

theorem low_next (p r:State)(q:Nat)(h:Transition p q r):
    r.low=(q+p.low)/10:=by
  have z:=congrArg State.low h.2.2.2.2
  simpa [nextState] using z

theorem overflow_next (p r:State)(q:Nat)(h:Transition p q r):
    r.overflow=p.overflow:=by
  have z:=congrArg State.overflow h.2.2.2.2
  simpa [nextState] using z

theorem delay_next (p r:State)(q:Nat)(h:Transition p q r):
    r.delay=(if p.overflow=0 then -1 else Int.ofNat ((q+r.high)%10)):=by
  have z:=congrArg State.delay h.2.2.2.2
  simpa [nextState] using z

theorem physical_head_step (g a b c:Nat)(p1 p2 p3:State)
    (hg:g≤1)
    (h0:Transition (initial g) a p1)
    (h1:Transition p1 b p2)
    (h2:Transition p2 c p3):
    (⟨1-g,emit (initial g) a p1.high,emit p1 b p2.high,emit p2 c p3.high⟩:Head)
      ∈nexts ⟨g,a,b,c⟩:=by
  have hh2:p2.high=(c+p3.high)/10:=h2.2.2.2.1.symm
  have hh1:p1.high=(b+p2.high)/10:=h1.2.2.2.1.symm
  have hh0:(a+p1.high)/10=g:=by simpa [initial] using h0.2.2.2.1
  have hl1:p1.low=a/10:=by simpa [initial] using low_next (initial g) p1 a h0
  have hl2:p2.low=(b+a/10)/10:=by
    rw [low_next p1 p2 b h1,hl1]
  have ho1:p1.overflow=g:=by simpa [initial] using overflow_next (initial g) p1 a h0
  have ho2:p2.overflow=g:=by rw [overflow_next p1 p2 b h1,ho1]
  have hd1:p1.delay=(if g=0 then -1 else Int.ofNat ((a+p1.high)%10)):=by
    simpa [initial] using delay_next (initial g) p1 a h0
  have hd2:p2.delay=(if g=0 then -1 else Int.ofNat ((b+p2.high)%10)):=by
    rw [delay_next p1 p2 b h1,ho1]
  have he:advance ⟨g,a,b,c⟩ p3.high=
      some (⟨1-g,emit (initial g) a p1.high,emit p1 b p2.high,emit p2 c p3.high⟩:Head):=by
    unfold advance
    simp only [Head.g,Head.a,Head.b,Head.c,←hh2,←hh1,hh0,ne_eq,not_true_eq_false,ite_false]
    have hg':g=0∨g=1:=by omega
    rcases hg' with rfl|rfl <;> simp [emit,initial,ho1,ho2,hl1,hl2,hd1,hd2] <;> omega
  have hb:p3.high≤1:=h2.2.2.1
  have hb':p3.high=0∨p3.high=1:=by omega
  rcases hb' with h|h
  · rw [h] at he ⊢
    simp [nexts,he]
  · rw [h] at he ⊢
    simp [nexts,he]

/-- All-time original local head safety: each row has three ordinary pairs,
their true ports start at initial g, and the actual calendar alternates.
An initial member of the exact eight-state cycle never departs it. -/
theorem original_infinite_high (q:Nat→Nat→Nat)(p:Nat→Nat→State)(g:Nat→Nat)
    (hg:∀t,g t≤1)(hAlt:∀t,g (t+1)=1-g t)
    (hInit:∀t,p t 0=initial (g t))
    (hW:∀t i,i<3→Transition (p t i) (q t i) (p t (i+1)))
    (hE:∀t i,i<3→emit (p t i) (q t i) (p t (i+1)).high=q (t+1) i)
    (h0:(⟨g 0,q 0 0,q 0 1,q 0 2⟩:Head)∈cycle):
    ∀t,∃i,i<3∧9<q t i∧q t i≠11:=by
  let S:Nat→Head:=fun t=>⟨g t,q t 0,q t 1,q t 2⟩
  have hStep:∀t,S (t+1)∈nexts (S t):=by
    intro t
    have h0:=hW t 0 (by omega)
    rw [hInit t] at h0
    have hh:=physical_head_step (g t) (q t 0) (q t 1) (q t 2) (p t 1) (p t 2) (p t 3)
      (hg t) h0 (hW t 1 (by omega)) (hW t 2 (by omega))
    rw [←hInit t,hE t 0 (by omega),hE t 1 (by omega),hE t 2 (by omega),←hAlt t] at hh
    exact hh
  intro t
  have hh:=infinite_high S hStep h0 t
  rcases hh with h|h|h
  · exact ⟨0,by omega,h.1,h.2⟩
  · exact ⟨1,by omega,h.1,h.2⟩
  · exact ⟨2,by omega,h.1,h.2⟩

#print axioms physical_head_step
#print axioms original_infinite_high
end Fusion196.StrictGFHeadSafety
