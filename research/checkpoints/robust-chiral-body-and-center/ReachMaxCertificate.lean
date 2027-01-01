import GuardedClockMask
namespace Fusion196.ReachMaxCertificate
set_option autoImplicit false
set_option warningAsError true

inductive Reach {α:Type}(Start:α→Prop)(Edge:α→α→Prop):α→Nat→Prop
  |zero {a:α}:Start a→Reach Start Edge a 0
  |succ {a b:α}{n:Nat}:Reach Start Edge a n→Edge a b→Reach Start Edge b (n+1)

def Safe {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(Bad:α→Prop)(K:Nat):Prop :=
  ∀a n,Reach Start Edge a n→K≤n→¬Bad a

/-- 0 means unreachable; positive values encode one plus the saturated
maximum path length. These finite local inequalities exactly characterize
absence of a reachable bad terminal of length at least K. -/
def Rank {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(Bad:α→Prop)(K:Nat)(r:α→Nat):Prop :=
  (∀a,r a≤K+1) ∧
  (∀a,Start a→1≤r a) ∧
  (∀a b,Edge a b→0<r a→min (K+1) (r a+1)≤r b) ∧
  (∀a,Bad a→r a<K+1)

theorem reach_rank {α:Type}{Start:α→Prop}{Edge:α→α→Prop}{Bad:α→Prop}{K:Nat}{r:α→Nat}
    (h:Rank Start Edge Bad K r){a:α}{n:Nat}(hr:Reach Start Edge a n):
    1+min K n≤r a:=by
  induction hr with
  |zero hs=>simpa using h.2.1 _ hs
  | @succ a b n ha he ih=>
    have hpos:0<r a:=by omega
    have hn:=h.2.2.1 a b he hpos
    omega

theorem rank_sound {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(Bad:α→Prop)(K:Nat)
    (r:α→Nat)(h:Rank Start Edge Bad K r):
    Safe Start Edge Bad K:=by
  intro a n hr hn hb
  have hrank:=reach_rank h hr
  have hb':r a<K+1:=h.2.2.2 a hb
  omega

theorem maximal_bounded (P:Nat→Prop)(N:Nat)(h0:P 0)(hb:∀x,P x→x≤N):
    ∃r,P r∧∀x,P x→x≤r:=by
  classical
  induction N with
  |zero=>exact ⟨0,h0,hb⟩
  |succ N ih=>
    by_cases h:P (N+1)
    · exact ⟨N+1,h,hb⟩
    · apply ih
      intro x hx
      have hbx:=hb x hx
      by_cases hn:x≤N
      · exact hn
      · exfalso
        apply h
        have he:x=N+1:=by omega
        rwa [←he]

def Realized {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(K:Nat)(a:α)(r:Nat):Prop :=
  r=0 ∨ ∃n,Reach Start Edge a n∧r=1+min K n

theorem exists_max {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(K:Nat)(a:α):
    ∃r,Realized Start Edge K a r∧∀x,Realized Start Edge K a x→x≤r:=by
  apply maximal_bounded (Realized Start Edge K a) (K+1)
  · exact Or.inl rfl
  · intro x hx
    rcases hx with rfl|⟨n,_,rfl⟩ <;> omega

noncomputable def maxRank {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(K:Nat)(a:α):Nat :=
  Classical.choose (exists_max Start Edge K a)

theorem maxRank_spec {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(K:Nat)(a:α):
  Realized Start Edge K a (maxRank Start Edge K a)∧
  ∀x,Realized Start Edge K a x→x≤maxRank Start Edge K a :=
  Classical.choose_spec (exists_max Start Edge K a)

theorem rank_complete {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(Bad:α→Prop)(K:Nat)
    (h:Safe Start Edge Bad K): ∃r,Rank Start Edge Bad K r:=by
  let r:=maxRank Start Edge K
  have hs:∀a,Realized Start Edge K a (r a)∧
      ∀x,Realized Start Edge K a x→x≤r a:=maxRank_spec Start Edge K
  refine ⟨r,?_,?_,?_,?_⟩
  · intro a
    rcases (hs a).1 with h0|⟨n,hr,he⟩ <;> omega
  · intro a ha
    have hz:Realized Start Edge K a 1:=Or.inr ⟨0,Reach.zero ha,by simp⟩
    exact (hs a).2 _ hz
  · intro a b he hpos
    rcases (hs a).1 with h0|⟨n,hr,hn⟩
    · omega
    · have hnext:Realized Start Edge K b (1+min K (n+1)):=Or.inr ⟨n+1,Reach.succ hr he,rfl⟩
      have hle:1+min K (n+1)≤r b:=(hs b).2 _ hnext
      omega
  · intro a hb
    rcases (hs a).1 with h0|⟨n,hr,hn⟩
    · omega
    · have hlt:n<K:=by
        by_cases hk:n<K
        · exact hk
        · exfalso
          exact h a n hr (by omega) hb
      omega

theorem max_rank_iff {α:Type}(Start:α→Prop)(Edge:α→α→Prop)(Bad:α→Prop)(K:Nat):
    Safe Start Edge Bad K ↔ ∃r,Rank Start Edge Bad K r :=
  ⟨rank_complete Start Edge Bad K,fun ⟨r,h⟩=>rank_sound Start Edge Bad K r h⟩

#print axioms rank_sound
#print axioms rank_complete
#print axioms max_rank_iff
end Fusion196.ReachMaxCertificate
