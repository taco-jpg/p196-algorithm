import P196.FoldedCarryTransducer.Definitions

namespace Fusion196.PureRingHeadObstruction
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

/-- A width-p circular port path whose cut zero is the genuine decimal
head at every clock. Its raw letters need not otherwise be periodic in time. -/
structure Ring (p:Nat) where
 q : Nat→Nat→Nat
 s : Nat→Nat→State
 g : Nat→Nat
 pos : 0<p
 clockBit : ∀t,g t≤1
 head : ∀t,s t 0=initial (g t)
 wrap : ∀t,s t p=s t 0
 step : ∀t i,i<p→Transition (s t i) (q t i) (s t (i+1))
 output : ∀t i,i<p→emit (s t i) (q t i) (s t (i+1)).high=q (t+1) i
 headPos : ∀t,0<q t 0

def Z {p:Nat}(R:Ring p)(t n:Nat):Prop:=∀j,j<n→R.q t (p-1-j)=0

theorem low_zero_back (s u:State)(q:Nat)(hT:Transition s q u)
  (hO:emit s q u.high=0)(hL:u.low=0):q=0∧s.low=0:=by
  have hl:=congrArg State.low hT.2.2.2.2
  simp [nextState,hL] at hl
  have hm:(q+s.low)%10=0:=by unfold emit at hO;split at hO <;> omega
  omega

theorem growth_delay_back (a s u:State)(x q:Nat)
  (h₁:Transition a x s)(h₂:Transition s q u)(hg:s.overflow=1)
  (hQ:q=0)(hL:s.low=0)(hO:emit s q u.high=0):x=0:=by
  have hhigh:=h₂.2.2.2.1
  have hb:=h₂.2.2.1
  have hs:s.high=0:=by omega
  have hG:=congrArg State.overflow h₁.2.2.2.2
  have ha:a.overflow=1:=by simp [nextState] at hG;omega
  have hd:=congrArg State.delay h₁.2.2.2.2
  simp [nextState,ha,hs] at hd
  have hf:=congrArg State.low h₁.2.2.2.2
  simp [nextState,hL] at hf
  unfold emit at hO
  rw [if_neg (by omega),hd] at hO
  simp at hO
  omega

theorem clock_port {p:Nat}(R:Ring p)(t i:Nat)(hi:i≤p):
  (R.s t i).overflow=R.g t:=by
  induction i with
  |zero=>simp [R.head,initial]
  |succ i ih=>
    have h:=congrArg State.overflow (R.step t i (by omega)).2.2.2.2
    simp [nextState] at h
    rw [h,ih (by omega)]

theorem head_growth_zero {p:Nat}(R:Ring p)(t:Nat)(hg:R.g t=1):Z R t 1:=by
  have hT:=R.step t (p-1) (by have:=R.pos;omega)
  have hEnd:R.s t (p-1+1)=initial 1:=by rw [show p-1+1=p by have:=R.pos;omega,R.wrap,R.head,hg]
  have hG:=clock_port R t (p-1) (by omega)
  have hl:=congrArg State.low hT.2.2.2.2
  have hd:=congrArg State.delay hT.2.2.2.2
  rw [hEnd] at hl hd
  simp [nextState,initial,hG,hg] at hl hd
  intro j hj
  have hj0:j=0:=by omega
  rw [hj0,Nat.sub_zero]
  omega

/-- Every final zero suffix has the same old zero suffix. The original
low carry is zero at its left edge as well. -/
theorem suffix_parent {p:Nat}(R:Ring p)(t n:Nat)(hn:n≤p)(hZ:Z R (t+1) n):
    Z R t n∧(R.s t (p-n)).low=0:=by
  induction n with
  |zero=>exact ⟨by intro i hi;omega,by simp [R.wrap,R.head,initial]⟩
  |succ n ih=>
    have h := ih (by omega) (fun j hj=>hZ j (by omega))
    let i:=p-(n+1)
    have hi:i<p:=by dsimp [i];omega
    have hix:i+1=p-n:=by dsimp [i];omega
    have hy:R.q (t+1) i=0:=by have hz:=hZ n (by omega);rw [show i=p-1-n by dsimp [i];omega];exact hz
    have he:=R.output t i hi
    rw [hy] at he
    have hL:(R.s t (i+1)).low=0:=by rw [hix];exact h.2
    have hp:=low_zero_back _ _ _ (R.step t i hi) he hL
    refine ⟨?_,hp.2⟩
    intro j hj
    by_cases hjn:j<n
    · exact h.1 j hjn
    · have hj0:j=n:=by omega
      rw [hj0,show p-1-n=i by dsimp [i];omega]
      exact hp.1

theorem growth_suffix_parent {p:Nat}(R:Ring p)(t n:Nat)(hn:0<n)(hp:n<p)
  (hg:R.g t=1)(hZ:Z R (t+1) n):Z R t (n+1):=by
  have H:=suffix_parent R t n (by omega) hZ
  let i:=p-n
  have hi:0<i ∧ i<p:=by dsimp [i];omega
  have hQ:R.q t i=0:=by have hz:=H.1 (n-1) (by omega);rw [show p-1-(n-1)=i by dsimp [i];omega] at hz;exact hz
  have hO:emit (R.s t i) (R.q t i) (R.s t (i+1)).high=0:=by
    rw [R.output t i hi.2]
    have hz:=hZ (n-1) (by omega)
    rw [show p-1-(n-1)=i by dsimp [i];omega] at hz
    exact hz
  have hTs:=R.step t i hi.2
  have hTp:=R.step t (i-1) (by omega)
  rw [show i-1+1=i by omega] at hTp
  have hG: (R.s t i).overflow=1:=(clock_port R t i (by omega)).trans hg
  have Hx:=growth_delay_back _ _ _ _ _ hTp hTs hG hQ H.2 hO
  intro j hj
  by_cases h:j<n
  · exact H.1 j h
  · have hj':j=n:=by omega
    rw [hj',show p-1-n=i-1 by dsimp [i];omega]
    exact Hx

theorem earlier_suffix {p:Nat}(R:Ring p)(t d n:Nat)(hn:n≤p)(hZ:Z R (t+d) n):Z R t n:=by
  induction d generalizing t with
  |zero=>simpa using hZ
  |succ d ih=>
    have hz:=ih (t+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hZ)
    exact (suffix_parent R t n hn hz).1

/-- The genuine G at the true exterior injects a backwards zero, and each
older G expands any existing backwards zero suffix by one. Thus a cyclic
word can never supply a genuine positive head forever, at ANY calendar
having cofinally many G clocks. No exterior collar hypothesis is made. -/
theorem no_ring_head {p:Nat}(R:Ring p)(hG:∀A,∃t,A≤t∧R.g t=1):False:=by
  have H : ∀ n, 0<n→n≤p→∀A,∃t,A≤t∧Z R t n := by
    intro n
    induction n with
    |zero=>omega
    |succ n ih=>
      intro hn hp A
      obtain ⟨u,hu,hg⟩:=hG A
      by_cases hz:n=0
      · subst n
        exact ⟨u,hu,head_growth_zero R u hg⟩
      · obtain ⟨v,hv,hZ⟩:=ih (by omega) (by omega) (u+1)
        have he:v=u+1+(v-(u+1)):=by omega
        rw [he] at hZ
        have hOld:=earlier_suffix R (u+1) (v-(u+1)) n (by omega) hZ
        exact ⟨u,hu,growth_suffix_parent R u n (by omega) (by omega) hg hOld⟩
  obtain ⟨t,_,hZ⟩:=H p R.pos (by omega) 0
  have hz:=hZ (p-1) (by have:=R.pos;omega)
  rw [Nat.sub_self] at hz
  exact (Nat.ne_of_gt (R.headPos t)) hz

#print axioms low_zero_back
#print axioms growth_delay_back
#print axioms head_growth_zero
#print axioms suffix_parent
#print axioms growth_suffix_parent
#print axioms no_ring_head
end Fusion196.PureRingHeadObstruction
