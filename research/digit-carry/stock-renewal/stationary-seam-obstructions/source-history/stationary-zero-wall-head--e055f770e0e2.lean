import P196.FoldedCarryTransducer.Definitions

namespace Fusion196.StationaryZeroWallHead
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true

def zeroPort (g:Nat):State:=⟨g,0,0,if g=0 then -1 else 0,true⟩
def liveHead (g:Nat):State:={initial g with started:=true}

/-- Two genuine columns: the last old zero persists as zero, and the
first old positive remains the first positive. -/
def Local (g x y:Nat) (s u:State):Prop :=
  0<x ∧ Transition (zeroPort g) 0 s ∧
  emit (zeroPort g) 0 s.high=0 ∧ Transition s x u ∧ emit s x u.high=y

theorem flat_head (x y:Nat) (s u:State) (h:Local 0 x y s u):
    s=liveHead 0 ∧ x≤9 ∧ 2*x≤y:=by
  rcases h with ⟨hx,h0,he0,h1,he1⟩
  rcases h0 with ⟨hb,hs,hb',hh,he⟩
  have hh0:s.high=0:=by
    simp [zeroPort,emit] at he0
    omega
  have hs0:s=liveHead 0:=by
    rw [he,hh0]
    rfl
  rw [hs0] at h1 he1
  rcases h1 with ⟨hX,hSt,hU,hHi,hNext⟩
  have hA:x+u.high<10:=by
    change (x+u.high)/10=0 at hHi
    omega
  refine ⟨hs0,by omega,?_⟩
  simp [liveHead,initial,emit] at he1
  omega

theorem growth_head (x y:Nat) (s u:State) (h:Local 1 x y s u):
    s=liveHead 1 ∨ (s.high=0 ∧ y=x):=by
  rcases h with ⟨hx,h0,he0,h1,he1⟩
  rcases h0 with ⟨hb,hs,hb',hh,he⟩
  by_cases h01:s.high=1
  · left
    rw [he,h01]
    rfl
  · have hh0:s.high=0:=by omega
    right
    refine ⟨hh0,?_⟩
    have hs0:s=⟨1,0,0,0,true⟩:=by rw [he,hh0];rfl
    rw [hs0] at h1 he1
    rcases h1 with ⟨hX,hSt,hU,hHi,hNext⟩
    have hA:x+u.high<10:=by
      change (x+u.high)/10=0 at hHi
      omega
    simp [emit] at he1
    omega

/-- A stationary exterior cap under three flats between growth clocks
has a genuinely overflowing local head at every mature growth. This
uses two old zero/positive columns only. -/
theorem mature_growth (q:Nat→Nat) (s u:Nat→State) (t:Nat)
    (hA:Local 0 (q t) (q (t+1)) (s t) (u t))
    (hB:Local 0 (q (t+1)) (q (t+2)) (s (t+1)) (u (t+1)))
    (hC:Local 0 (q (t+2)) (q (t+3)) (s (t+2)) (u (t+2)))
    (hG:Local 1 (q (t+3)) (q (t+4)) (s (t+3)) (u (t+3)))
    (hD:Local 0 (q (t+4)) (q (t+5)) (s (t+4)) (u (t+4)))
    (hE:Local 0 (q (t+5)) (q (t+6)) (s (t+5)) (u (t+5))):
    s (t+3)=liveHead 1:=by
  rcases growth_head _ _ _ _ hG with hh|⟨_,hr⟩
  · exact hh
  · have h1:=flat_head _ _ _ _ hA
    have h2:=flat_head _ _ _ _ hB
    have h3:=flat_head _ _ _ _ hC
    have h4:=flat_head _ _ _ _ hD
    have h5:=flat_head _ _ _ _ hE
    have hq:=hA.1
    omega

theorem at_initial (g x:Nat) (u:State) (h:0<x)
    (hT:Transition (liveHead g) x u):Transition (initial g) x u:=by
  rcases hT with ⟨hB,_,hU,hHi,hN⟩
  refine ⟨hB,fun _=>h,hU,?_,?_⟩
  · exact hHi
  · exact hN

theorem initial_emit (g x b:Nat):
    emit (liveHead g) x b=emit (initial g) x b:=rfl

#print axioms flat_head
#print axioms growth_head
#print axioms mature_growth
#print axioms at_initial
end Fusion196.StationaryZeroWallHead
