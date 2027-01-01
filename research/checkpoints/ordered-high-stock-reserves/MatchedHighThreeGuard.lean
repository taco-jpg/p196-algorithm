import SingletonRelay
namespace Fusion196.MatchedHighThreeGuard
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr
def flatTriple (w:Triple) (l h:Nat):Triple:=
  let l1:=(w.a+l)/10
  let l2:=(w.b+l1)/10
  let h2:=(w.c+h)/10
  let h1:=(w.b+h2)/10
  ⟨(w.a+l)%10+(w.a+h1)%10,
   (w.b+l1)%10+(w.b+h2)%10,
   (w.c+l2)%10+(w.c+h)%10⟩
def high (w:Triple):Prop:=w.a>9∨w.b>9∨w.c>9
def nonexception (w:Triple):Prop:=
  (w.a≠0∧w.a≠11)∨(w.b≠0∧w.b≠11)∨(w.c≠0∧w.c≠11)
def good (w:Triple):Prop:=high w∧nonexception w
instance (w:Triple):Decidable (good w):=by unfold good high nonexception;infer_instance
theorem finite_three_flat :
    ∀ x:Fin 11,∀ l0 h0 l1 h1 l2 h2:Fin 2,
    let w0:Triple:=⟨8+x.val,18,18⟩
    let w1:=flatTriple w0 l0.val h0.val
    let w2:=flatTriple w1 l1.val h1.val
    let w3:=flatTriple w2 l2.val h2.val
    good w0∧good w1∧good w2∧good w3:=by decide +kernel
theorem flat_real (s0 s1 s2 s3:State) (w:Triple)
    (ha:Transition s0 w.a s1) (hb:Transition s1 w.b s2) (hc:Transition s2 w.c s3)
    (hg:s0.overflow=0):
    flatTriple w s0.low s3.high=
      ⟨emit s0 w.a s1.high,emit s1 w.b s2.high,emit s2 w.c s3.high⟩:=by
  have l1:s1.low=(w.a+s0.low)/10:=congrArg State.low ha.2.2.2.2
  have l2:s2.low=(w.b+s1.low)/10:=congrArg State.low hb.2.2.2.2
  have h2:(w.c+s3.high)/10=s2.high:=hc.2.2.2.1
  have h1:(w.b+s2.high)/10=s1.high:=hb.2.2.2.1
  have g1:s1.overflow=0:=by
    have h:=congrArg State.overflow ha.2.2.2.2
    exact h.trans hg
  have g2:s2.overflow=0:=by
    have h:=congrArg State.overflow hb.2.2.2.2
    exact h.trans g1
  simp [flatTriple,emit,hg,g1,g2,l1,l2,h2,h1]
theorem grow_real (s0 s1 s2 s3:State)
    (ha:Transition s0 18 s1) (hb:Transition s1 18 s2) (hc:Transition s2 18 s3)
    (hg:s0.overflow=1) (hl:s0.low≤1) (hd:s0.delay.toNat≤9):
    ∃ x:Fin 11,
    (⟨emit s0 18 s1.high,emit s1 18 s2.high,emit s2 18 s3.high⟩:Triple)=
    ⟨8+x.val,18,18⟩:=by
  have l1:s1.low=(18+s0.low)/10:=congrArg State.low ha.2.2.2.2
  have l2:s2.low=(18+s1.low)/10:=congrArg State.low hb.2.2.2.2
  have b2:s2.high≤1:=hb.2.2.1
  have b3:s3.high≤1:=hc.2.2.1
  have h1:(18+s2.high)/10=s1.high:=hb.2.2.2.1
  have h2:(18+s3.high)/10=s2.high:=hc.2.2.2.1
  have H1:s1.high=1:=by omega
  have H2:s2.high=1:=by omega
  have L1:s1.low=1:=by omega
  have L2:s2.low=1:=by omega
  have g1:s1.overflow=1:=by
    have h:=congrArg State.overflow ha.2.2.2.2
    exact h.trans hg
  have g2:s2.overflow=1:=by
    have h:=congrArg State.overflow hb.2.2.2.2
    exact h.trans g1
  have hd1:=congrArg State.delay ha.2.2.2.2
  have hd2:=congrArg State.delay hb.2.2.2.2
  have d1:s1.delay=9:=by simpa [nextState,hg,H1] using hd1
  have d2:s2.delay=9:=by simpa [nextState,g1,H2] using hd2
  have hx0:8≤emit s0 18 s1.high:=by
    simp [emit,hg]
    omega
  have hx1:emit s0 18 s1.high-8<11:=by
    simp [emit,hg]
    omega
  refine ⟨⟨emit s0 18 s1.high-8,hx1⟩,?_⟩
  have he:8+(emit s0 18 s1.high-8)=emit s0 18 s1.high:=by omega
  simp [emit,hg,g1,g2,L1,L2,d1,d2]
  omega
theorem actual_three_flat_chain (w0 w1 w2 w3:Triple)
    (x:Fin 11) (l0 h0 l1 h1 l2 h2:Fin 2)
    (h0w:w0=⟨8+x.val,18,18⟩)
    (h1w:w1=flatTriple w0 l0.val h0.val)
    (h2w:w2=flatTriple w1 l1.val h1.val)
    (h3w:w3=flatTriple w2 l2.val h2.val):
    good w0∧good w1∧good w2∧good w3:=by
  subst w3;subst w2;subst w1;subst w0
  exact finite_three_flat x l0 h0 l1 h1 l2 h2
def matchedNine (s t:State) (q:Nat):Prop:=
  q-9*s.high=9 ∧ q-9*t.low=9
theorem matched_case (s t:State) (q:Nat) (ht:Transition s q t)
    (hl:s.low≤1) (hh:s.high≤1) (hm:matchedNine s t q):
    (q=9∧s.low=0∧s.high=0∧t.low=0∧t.high=0)∨
    (q=18∧s.high=1∧t.low=1):=by
  have hL:t.low=(q+s.low)/10:=congrArg State.low ht.2.2.2.2
  have hH:(q+t.high)/10=s.high:=ht.2.2.2.1
  have hb:t.high≤1:=ht.2.2.1
  have hq:q≤18:=ht.1
  unfold matchedNine at hm
  by_cases h:s.high=0
  · left
    omega
  · right
    omega
theorem grow_three_matched (s0 s1 s2 s3:State) (a b c:Nat)
    (ha:Transition s0 a s1) (hb:Transition s1 b s2) (hc:Transition s2 c s3)
    (ma:matchedNine s0 s1 a) (mb:matchedNine s1 s2 b) (mc:matchedNine s2 s3 c)
    (hg:s0.overflow=1) (hl:s0.low≤1) (hh:s0.high≤1) (hd:s0.delay.toNat≤9):
    ∃ x:Fin 11,
    (⟨emit s0 a s1.high,emit s1 b s2.high,emit s2 c s3.high⟩:Triple)=
    ⟨8+x.val,18,18⟩:=by
  have hl1:s1.low≤1:=by
    have h:s1.low=(a+s0.low)/10:=congrArg State.low ha.2.2.2.2
    have hq:=ha.1
    omega
  have hl2:s2.low≤1:=by
    have h:s2.low=(b+s1.low)/10:=congrArg State.low hb.2.2.2.2
    have hq:=hb.1
    omega
  have hh1:s1.high≤1:=ha.2.2.1
  have hh2:s2.high≤1:=hb.2.2.1
  rcases matched_case s0 s1 a ha hl hh ma with A|A <;>
    rcases matched_case s1 s2 b hb hl1 hh1 mb with B|B <;>
    rcases matched_case s2 s3 c hc hl2 hh2 mc with C|C
  · obtain ⟨ha0,al,ah,bl,bh⟩:=A
    obtain ⟨hb0,_,_,cl,ch⟩:=B
    obtain ⟨hc0,_,_,_,dh⟩:=C
    subst a;subst b;subst c
    have g1:s1.overflow=1:=by
      have h:=congrArg State.overflow ha.2.2.2.2
      exact h.trans hg
    have g2:s2.overflow=1:=by
      have h:=congrArg State.overflow hb.2.2.2.2
      exact h.trans g1
    have d1:=congrArg State.delay ha.2.2.2.2
    have d2:=congrArg State.delay hb.2.2.2.2
    have hD1:s1.delay=9:=by simpa [nextState,hg,bh] using d1
    have hD2:s2.delay=9:=by simpa [nextState,g1,ch] using d2
    refine ⟨⟨1+s0.delay.toNat,by omega⟩,?_⟩
    simp [emit,hg,g1,g2,al,bl,cl,hD1,hD2]
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨ha0,_,_⟩:=A
    obtain ⟨hb0,_,_⟩:=B
    obtain ⟨hc0,_,_⟩:=C
    subst a;subst b;subst c
    exact grow_real s0 s1 s2 s3 ha hb hc hg hl hd
theorem flat_head_ge (q:Nat) (t:State) (h:Transition (initial 0) q t):
    0<q∧2*q≤emit (initial 0) q t.high:=by
  have hpos:=h.2.1 (by rfl)
  have hH:(q+t.high)/10=0:=h.2.2.2.1
  have hb:=h.2.2.1
  refine ⟨hpos,?_⟩
  simp [emit,initial]
  omega
theorem four_flat_heads (q0 q1 q2 q3:Nat) (t0 t1 t2 t3:State)
    (h0:Transition (initial 0) q0 t0)
    (h1:Transition (initial 0) q1 t1)
    (h2:Transition (initial 0) q2 t2)
    (h3:Transition (initial 0) q3 t3)
    (e1:q1=emit (initial 0) q0 t0.high)
    (e2:q2=emit (initial 0) q1 t1.high)
    (e3:q3=emit (initial 0) q2 t2.high):
    16≤emit (initial 0) q3 t3.high:=by
  have a:=flat_head_ge q0 t0 h0
  have b:=flat_head_ge q1 t1 h1
  have c:=flat_head_ge q2 t2 h2
  have d:=flat_head_ge q3 t3 h3
  omega
#print axioms grow_three_matched
#print axioms four_flat_heads
#print axioms finite_three_flat
#print axioms flat_real
#print axioms grow_real
#print axioms actual_three_flat_chain
end Fusion196.MatchedHighThreeGuard
