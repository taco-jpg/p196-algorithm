import P196.Foundations.LychrelDigitSums
namespace Recovery962StrictFGNonextreme
open FoldedDecimal DecimalDigits
set_option linter.unusedVariables false
def NE (q:Nat):Prop:=0<q ∧ q≤17 ∧ q≠9
def hi (q:Nat):Nat:=q/10
def base (q:Nat):Nat:=q%9
theorem ne_fields {q:Nat}(h:NE q):1≤base q ∧ base q≤8 ∧ hi q≤1 ∧ q=base q+9*hi q:=by
  unfold NE at h
  unfold base hi
  omega
theorem ne_carry {q c:Nat}(h:NE q)(hc:c≤1):(q+c)/10=hi q:=by
  unfold NE at h
  unfold hi
  omega
theorem ne_digit {q c:Nat}(h:NE q)(hc:c≤1):
    (q+c)%10+hi q=base q+c:=by
  have he:=ne_fields h
  have hh:=ne_carry h hc
  omega
theorem growth_head (q:Nat→Nat)(L:Nat)(hL:0<L)(ha:Admissible L q)
    (hG:carry q L=1)(h0:q 0=17):nextColumns q L 0=8:=by
  have h:=next_column_overflow_outer q L hL hG
  have e:carry q 1=1:=by simp [carry,h0]
  omega
theorem growth_pair (q:Nat→Nat)(L i:Nat)(ha:Admissible L q)(hG:carry q L=1)
    (hi0:0<i)(hiL:i<L)(hn:NE (q i))(hp:NE (q (i-1))) :
    nextColumns q L i=base (q i)+base (q (i-1)):=by
  have hs:=ha.2.2.2.1
  have hb:=carry_bounded q L ha.2.2.1
  have hl:carry q i=hi (q (i-1)):=by
    have he:i=(i-1)+1:=by omega
    have h:=ne_carry hp (hb (i-1) (by omega))
    conv => lhs;rw [he,carry]
    exact h
  have hh:carry q (L-i)=hi (q i):=by
    have h:=(folded_carry_transition q L i hiL hs).2
    rw [h]
    exact ne_carry hn (hb _ (by omega))
  have hdy:=folded_delay_update q L (i-1) (by omega) hs
  have he:L-(i-1+1)=L-i:=by omega
  have he':L-1-(i-1)=L-i:=by omega
  rw [he,he'] at hdy
  have h:=folded_emission_overflow q L i hiL hG
  rw [hdy,hl,hh] at h
  have dl:=ne_digit hn (ne_fields hp).2.2.1
  have dr:=ne_digit hp (ne_fields hn).2.2.1
  omega
theorem flat_pair (q:Nat→Nat)(L i:Nat)(ha:Admissible L q)(hF:carry q L=0)
    (hiL:i+1<L)(hn:NE (q i))(hn':NE (q (i+1)))
    (hp:0<i→NE (q (i-1))):
    nextColumns q L i+2*hi (q i)=2*base (q i)+(if i=0 then 0 else hi (q (i-1)))+hi (q (i+1)):=by
  have hs:=ha.2.2.2.1
  have hb:=carry_bounded q L ha.2.2.1
  have hl:carry q i=(if i=0 then 0 else hi (q (i-1))):=by
    by_cases h0:i=0
    · subst i;simp [carry]
    · rw [if_neg h0]
      have h:=ne_carry (hp (by omega)) (hb (i-1) (by omega))
      have he:i=(i-1)+1:=by omega
      conv => lhs;rw [he,carry]
      exact h
  have hh:carry q (L-1-i)=hi (q (i+1)):=by
    have h:=(folded_carry_transition q L (i+1) hiL hs).2
    have he:L-(i+1)=L-1-i:=by omega
    rw [he] at h
    rw [h]
    exact ne_carry hn' (hb _ (by omega))
  have h:=folded_emission_no_overflow q L i (by omega) hs hF
  rw [hh] at h
  have d0:=ne_digit hn (hb i (by omega))
  have d1:=ne_digit hn (ne_fields hn').2.2.1
  omega

def good(a b x:Nat):Prop :=
  1≤a ∧ a≤8 ∧ 1≤b ∧ b≤8 ∧ 1≤x ∧ x≤8 ∧
  10≤8+a ∧ NE (8+a) ∧ NE (a+b) ∧ NE (b+x)
def y1 (a b:Nat):Nat:=2*base (8+a)+hi (a+b)-2*hi (8+a)
def y2 (a b x:Nat):Nat:=2*base (a+b)+hi (8+a)+hi (b+x)-2*hi (a+b)
def gate(a b x:Nat):Prop:=good a b x ∧ NE (y1 a b) ∧ NE (y2 a b x)
instance (a b x:Nat):Decidable (gate a b x):=by unfold gate good NE;infer_instance
def rnk (a b:Nat):Nat:=([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,2,0,2,2,6,5,3,4,0,2,2,3,1,1,1,0,2,2,3,2,8,2,0,0,0,0,0,0,1,0,1,1,1,2,1,1,0,7,5,3,4,7,6,1]:List Nat).getD ((a-1)*8+(b-1)) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank_gate : ∀a b x:Fin 9,gate a.val b.val x.val→
    rnk (base (y1 a.val b.val)) (base (y2 a.val b.val x.val))<rnk a.val b.val := by decide
theorem actual_rank_gate (a b x:Nat)(hg:gate a b x):
    rnk (base (y1 a b)) (base (y2 a b x))<rnk a b:=by
  rcases hg with ⟨h,hy1,hy2⟩
  have hA:=h.2.1
  have hB:=h.2.2.2.1
  have hX:=h.2.2.2.2.2.1
  exact rank_gate ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨x,by omega⟩ ⟨h,hy1,hy2⟩

theorem macro_rank
    (q:Nat→Nat)(L L':Nat)(hL:8≤L)(hL':8≤L')
    (ha:Admissible L q)(hG:carry q L=1)(h0:q 0=17)
    (hn:∀i,i<4→NE (q i))
    (ha':Admissible L' (nextColumns q L))
    (hF:carry (nextColumns q L) L'=0)
    (hn':∀i,i<4→NE (nextColumns q L i))
    (h17:nextColumns (nextColumns q L) L' 0=17)
    (hn'':∀i,i<3→NE (nextColumns (nextColumns q L) L' i)):
    rnk (base (nextColumns (nextColumns q L) L' 1))
      (base (nextColumns (nextColumns q L) L' 2)) <
    rnk (base (q 1)) (base (q 2)) := by
  let a:=base (q 1);let b:=base (q 2);let x:=base (q 3)
  have aB:=ne_fields (hn 1 (by decide))
  have bB:=ne_fields (hn 2 (by decide))
  have xB:=ne_fields (hn 3 (by decide))
  have q0:=growth_head q L (by omega) ha hG h0
  have q1:=growth_pair q L 1 ha hG (by decide) (by omega) (hn 1 (by decide)) (hn 0 (by decide))
  have q2:=growth_pair q L 2 ha hG (by decide) (by omega) (hn 2 (by decide)) (hn 1 (by decide))
  have q3:=growth_pair q L 3 ha hG (by decide) (by omega) (hn 3 (by decide)) (hn 2 (by decide))
  change nextColumns q L 1=a+base (q 0) at q1
  have hb0:base (q 0)=8:=by simp [base,h0]
  rw [hb0,Nat.add_comm] at q1
  change nextColumns q L 2=b+a at q2
  rw [Nat.add_comm] at q2
  change nextColumns q L 3=x+b at q3
  rw [Nat.add_comm] at q3
  have f0:=flat_pair (nextColumns q L) L' 0 ha' hF (by omega)
    (hn' 0 (by decide)) (hn' 1 (by decide)) (by omega)
  have f1:=flat_pair (nextColumns q L) L' 1 ha' hF (by omega)
    (hn' 1 (by decide)) (hn' 2 (by decide)) (fun _=>hn' 0 (by decide))
  have f2:=flat_pair (nextColumns q L) L' 2 ha' hF (by omega)
    (hn' 2 (by decide)) (hn' 3 (by decide)) (fun _=>hn' 1 (by decide))
  simp only [if_pos,if_false,Nat.one_ne_zero,Nat.reduceEqDiff,Nat.reduceSub] at f0 f1 f2
  rw [h17,q0,q1] at f0
  have hk:10≤8+a:=by unfold hi base at f0;omega
  rw [q0,q1,q2] at f1
  rw [q1,q2,q3] at f2
  have e1:nextColumns (nextColumns q L) L' 1=y1 a b:=by
    unfold y1
    have hz:hi 8=0:=by decide
    rw [hz] at f1
    omega
  have e2:nextColumns (nextColumns q L) L' 2=y2 a b x:=by unfold y2;omega
  have g1:=hn' 1 (by decide);have g2:=hn' 2 (by decide);have g3:=hn' 3 (by decide)
  rw [q1] at g1;rw [q2] at g2;rw [q3] at g3
  have f1n:=hn'' 1 (by decide);have f2n:=hn'' 2 (by decide)
  rw [e1] at f1n;rw [e2] at f2n
  have hg:gate a b x:=⟨⟨aB.1,aB.2.1,bB.1,bB.2.1,xB.1,xB.2.1,hk,g1,g2,g3⟩,f1n,f2n⟩
  rw [e1,e2]
  exact actual_rank_gate a b x hg
set_option maxRecDepth 100000 in
theorem rank_bound : ∀a b:Fin 9,rnk a.val b.val≤8:=by decide
theorem no_nine_macros (L:Nat→Nat) (q:Nat→Nat→Nat)
    (hL:∀t,t<9→8≤L t)
    (ha:∀t,t<9→Admissible (L t) (q t))
    (hG:∀t,t<9→carry (q t) (L t)=1)
    (h0:∀t,t≤9→q t 0=17)
    (hn:∀t,t≤9→∀i,i<4→NE (q t i))
    (ha':∀t,t<9→Admissible (L t+1) (nextColumns (q t) (L t)))
    (hF:∀t,t<9→carry (nextColumns (q t) (L t)) (L t+1)=0)
    (hn':∀t,t<9→∀i,i<4→NE (nextColumns (q t) (L t) i))
    (hs:∀t,t<9→q (t+1)=nextColumns (nextColumns (q t) (L t)) (L t+1)) : False := by
  let r:=fun t=>rnk (base (q t 1)) (base (q t 2))
  have hstep:∀t,t<9→r (t+1)<r t:=by
    intro t ht
    have h1:=h0 (t+1) (by omega)
    rw [hs t ht] at h1
    have h2:∀i,i<3→NE (nextColumns (nextColumns (q t) (L t)) (L t+1) i):=by
      intro i hi
      rw [←hs t ht]
      exact hn (t+1) (by omega) i (by omega)
    have hm:=macro_rank (q t) (L t) (L t+1) (hL t ht) (by have := hL t ht;omega)
      (ha t ht) (hG t ht) (h0 t (by omega)) (hn t (by omega)) (ha' t ht)
      (hF t ht) (hn' t ht) h1 h2
    simpa [r,hs t ht] using hm
  have hr:∀t,t≤9→r t+t≤r 0:=by
    intro t
    induction t with
    |zero=>simp
    |succ t ih=>
      intro ht
      have a:=ih (by omega)
      have b:=hstep t (by omega)
      omega
  have hA:=ne_fields (hn 0 (by omega) 1 (by omega))
  have hB:=ne_fields (hn 0 (by omega) 2 (by omega))
  have hmax:r 0≤8:=rank_bound ⟨base (q 0 1),by omega⟩ ⟨base (q 0 2),by omega⟩
  have h:=hr 9 (by omega)
  omega
#print axioms no_nine_macros
#print axioms rank_gate
#print axioms macro_rank
end Recovery962StrictFGNonextreme
