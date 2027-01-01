import P196.Certificates.Graphs.ClosedWalkBound.Counts

/-! Euler reconstruction from balanced edge copies with the support of
an actual closed walk. Parallel labels and repeated copies are preserved
by a list permutation, rather than only by a support equality. -/

namespace PaperClosedWalkBound

open P196.PaperAdjacentTransferCounts

namespace Euler

variable {V E : Type} [DecidableEq V] [DecidableEq E] (G : FiniteGraph V E)

theorem sumOn_perm {α : Type} (f : α→Int) {xs ys : List α} (h : xs.Perm ys) :
    sumOn xs f=sumOn ys f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [sumOn,ih]
  | swap a b xs => simp only [sumOn]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem chain_append {s u t : V} {a b : List E}
    (ha : G.Chain s u a) (hb : G.Chain u t b) : G.Chain s t (a++b) := by
  have _vertexDecidableEq : DecidableEq V := inferInstance
  have _edgeDecidableEq : DecidableEq E := inferInstance
  induction a generalizing s with
  | nil => have he : s=u := ha; subst s; exact hb
  | cons e es ih => exact ⟨ha.1,ha.2.1,ih ha.2.2⟩

theorem split_edge {s t : V} {xs : List E} {e : E}
    (hc : G.Chain s t xs) (he : e∈xs) :
    ∃ a b,xs=a++e::b ∧ G.Chain s (G.source e) a ∧ e∈G.edges ∧ G.Chain (G.target e) t b := by
  have _vertexDecidableEq : DecidableEq V := inferInstance
  have _edgeDecidableEq : DecidableEq E := inferInstance
  induction xs generalizing s with
  | nil => simp at he
  | cons d ds ih =>
    rcases List.mem_cons.mp he with heq|hem
    · subst d
      exact ⟨[],ds,rfl,hc.2.1.symm,hc.1,hc.2.2⟩
    · obtain ⟨a,b,hab,ha,hed,hb⟩:=ih hc.2.2 hem
      refine ⟨d::a,b,?_,⟨hc.1,hc.2.1,ha⟩,hed,hb⟩
      simp only [List.cons_append,hab]

def OnClosed (s : V) (xs : List E) (v : V) : Prop :=
  ∃ a b,xs=a++b ∧ G.Chain s v a ∧ G.Chain v s b

theorem onClosed_start {s : V} {xs : List E} (hc : G.Chain s s xs) : OnClosed G s xs s := by
  have _vertexDecidableEq : DecidableEq V := inferInstance
  have _edgeDecidableEq : DecidableEq E := inferInstance
  exact ⟨[],xs,rfl,rfl,hc⟩

theorem onClosed_source {s : V} {xs : List E} (hc : G.Chain s s xs) {e : E} (he : e∈xs) :
    OnClosed G s xs (G.source e) := by
  obtain ⟨a,b,hab,ha,he',hb⟩:=split_edge G hc he
  exact ⟨a,e::b,hab,ha,he',rfl,hb⟩

theorem onClosed_target {s : V} {xs : List E} (hc : G.Chain s s xs) {e : E} (he : e∈xs) :
    OnClosed G s xs (G.target e) := by
  obtain ⟨a,b,hab,ha,he',hb⟩:=split_edge G hc he
  refine ⟨a++[e],b,?_,chain_append G ha ⟨he',rfl,rfl⟩,hb⟩
  simpa only [List.append_assoc,List.singleton_append] using hab

def Balanced (xs : List E) : Prop := ∀ v,sumOn xs (flow G v)=0

theorem balanced_of_filters (xs : List E)
    (h : ∀ v,(xs.filter (fun e=>decide (G.source e=v))).length=
      (xs.filter (fun e=>decide (G.target e=v))).length) : Balanced G xs := by
  have _edgeDecidableEq : DecidableEq E := inferInstance
  intro v
  rw [flow_filter_balance,h v,Int.sub_self]

theorem closed_balance {s : V} {xs : List E} (h : G.Chain s s xs) : Balanced G xs := by
  have _edgeDecidableEq : DecidableEq E := inferInstance
  intro v
  rw [chain_flow G s s v xs h,Int.sub_self]

theorem remaining_balance {s : V} {xs rest copies : List E}
    (h : G.Chain s s xs) (hp : (xs++rest).Perm copies) (hb : Balanced G copies) :
    Balanced G rest := by
  intro v
  have hh:=sumOn_perm (flow G v) hp
  rw [sumOn_append,closed_balance G h v,hb v] at hh
  simpa only [Int.zero_add] using hh

theorem no_out_count (rest : List E) (t : V)
    (h : ∀ e,e∈rest → G.source e≠t) :
    (rest.filter (fun e=>decide (G.source e=t))).length=0 := by
  have _edgeDecidableEq : DecidableEq E := inferInstance
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro e he
  simpa only [decide_eq_true_eq] using h e he

theorem maximal_trail (copies : List E) (s : V) (hcopies : copies⊆G.edges) :
    ∃ t xs rest,G.Chain s t xs ∧ (xs++rest).Perm copies ∧
      ∀ e,e∈rest → G.source e≠t := by
  let Good (n : Nat) := ∃ t xs rest,xs.length=n ∧ G.Chain s t xs ∧ (xs++rest).Perm copies
  have hinit : ∃ n,n≤copies.length ∧ Good n :=
    ⟨0,Nat.zero_le _,s,[],copies,rfl,rfl,List.Perm.refl _⟩
  obtain ⟨n,hn,⟨t,xs,rest,hlen,hchain,hperm⟩,hmax⟩:=bounded_max_exists Good copies.length hinit
  refine ⟨t,xs,rest,hchain,hperm,?_⟩
  intro e he hs
  have heg : e∈G.edges := hcopies (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr he)))
  have hsingle : G.Chain t (G.target e) [e] := ⟨heg,hs,rfl⟩
  have hcnew := chain_append G hchain hsingle
  have hp : ([e]++rest.erase e).Perm rest := (List.perm_cons_erase he).symm
  have hpnew : ((xs++[e])++rest.erase e).Perm copies := by
    simpa only [List.append_assoc] using (hp.append_left xs).trans hperm
  have hlennew : (xs++[e]).length=n+1 := by simp only [List.length_append,List.length_singleton,hlen]
  have hbound : n+1≤copies.length := by
    have hh:=hpnew.length_eq
    simp only [List.length_append,hlennew] at hh
    omega
  have hh:=hmax (n+1) hbound ⟨G.target e,xs++[e],rest.erase e,hlennew,hcnew,hpnew⟩
  omega

theorem stopped_trail_closed {copies xs rest : List E} {s t : V}
    (hb : Balanced G copies) (hc : G.Chain s t xs) (hp : (xs++rest).Perm copies)
    (hstop : ∀ e,e∈rest → G.source e≠t) : s=t := by
  by_cases hst : s=t
  · exact hst
  · have hflow := chain_flow G s t t xs hc
    simp only [hst,if_false,if_true,Int.zero_sub] at hflow
    have hrest := flow_filter_balance G rest t
    rw [no_out_count G rest t hstop] at hrest
    have hnonpos : sumOn rest (flow G t)≤0 := by omega
    have hsum := sumOn_perm (flow G t) hp
    rw [sumOn_append,hflow,hb t] at hsum
    omega

theorem closed_subtour (copies : List E) (s : V) (hcopies : copies⊆G.edges)
    (hb : Balanced G copies) :
    ∃ xs rest,G.Chain s s xs ∧ (xs++rest).Perm copies ∧
      ∀ e,e∈rest → G.source e≠s := by
  obtain ⟨t,xs,rest,hc,hp,hs⟩:=maximal_trail G copies s hcopies
  have he := stopped_trail_closed G hb hc hp hs
  subst t
  exact ⟨xs,rest,hc,hp,hs⟩

theorem chain_sources_onClosed {s a b : V} {xs path copies : List E}
    (hclosed : G.Chain s s xs) (hpath : G.Chain a b path) (hmem : path⊆copies)
    (hstart : OnClosed G s xs a)
    (hused : ∀ e,e∈copies → OnClosed G s xs (G.source e) → e∈xs) :
    ∀ e,e∈path → OnClosed G s xs (G.source e) := by
  induction path generalizing a with
  | nil => simp
  | cons d ds ih =>
    have hs : OnClosed G s xs (G.source d) := by rw [hpath.2.1]; exact hstart
    have hd : d∈xs := hused d (hmem (by simp)) hs
    have hn := onClosed_target G hclosed hd
    have ht := ih hpath.2.2 (fun e he=>hmem (List.mem_cons_of_mem d he)) hn
    intro e he
    rcases List.mem_cons.mp he with heq|het
    · exact heq ▸ hs
    · exact ht e het

theorem remaining_touches {s : V} {w xs rest copies : List E}
    (hw : G.Chain s s w) (hxs : G.Chain s s xs) (hp : (xs++rest).Perm copies)
    (hsupport : ∀ e,e∈copies ↔ e∈w) (hr : rest≠[]) :
    ∃ v,OnClosed G s xs v ∧ ∃ e,e∈rest ∧ G.source e=v := by
  classical
  apply Classical.byContradiction
  intro hno
  have hnone (e : E) (he : e∈rest) : ¬OnClosed G s xs (G.source e) := by
    intro hv
    exact hno ⟨G.source e,hv,e,he,rfl⟩
  have hused (e : E) (he : e∈copies) (hv : OnClosed G s xs (G.source e)) : e∈xs := by
    have hm := hp.mem_iff.mpr he
    rcases List.mem_append.mp hm with hx|hr'
    · exact hx
    · exact False.elim (hnone e hr' hv)
  have hmem : w⊆copies := fun e he=>(hsupport e).mpr he
  have hseen := chain_sources_onClosed G hxs hw hmem (onClosed_start G hxs) hused
  cases rest with
  | nil => contradiction
  | cons e es =>
    have her : e∈e::es := by simp
    have hec : e∈copies := hp.mem_iff.mp (List.mem_append.mpr (Or.inr her))
    exact hnone e her (hseen e ((hsupport e).mp hec))

theorem reconstruct (copies w : List E) (s : V) (hw : G.Chain s s w)
    (hcopies : copies⊆G.edges) (hsupport : ∀ e,e∈copies ↔ e∈w)
    (hb : Balanced G copies) : ∃ xs,G.Chain s s xs ∧ xs.Perm copies := by
  classical
  let Good (n : Nat) := ∃ xs rest,xs.length=n ∧ G.Chain s s xs ∧ (xs++rest).Perm copies
  have hinit : ∃ n,n≤copies.length ∧ Good n :=
    ⟨0,Nat.zero_le _,[],copies,rfl,rfl,List.Perm.refl _⟩
  obtain ⟨n,hn,⟨xs,rest,hlen,hchain,hperm⟩,hmax⟩:=bounded_max_exists Good copies.length hinit
  have hrestnil : rest=[] := by
    apply Classical.byContradiction
    intro hrest
    obtain ⟨v,hv,e,he,hes⟩:=remaining_touches G hw hchain hperm hsupport hrest
    have hrestG : rest⊆G.edges := fun d hd=>
      hcopies (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hd)))
    have hrestB := remaining_balance G hchain hperm hb
    obtain ⟨cycle,remaining,hcycle,hcyclePerm,hstop⟩:=closed_subtour G rest v hrestG hrestB
    have hcyclene : cycle≠[] := by
      intro hz
      have hpr : remaining.Perm rest := by simpa only [hz,List.nil_append] using hcyclePerm
      exact hstop e (hpr.mem_iff.mpr he) hes
    have hcyclepos : 0<cycle.length := List.length_pos_iff.mpr hcyclene
    obtain ⟨a,b,hab,ha,hb'⟩:=hv
    have hnewchain : G.Chain s s ((a++cycle)++b) :=
      chain_append G (chain_append G ha hcycle) hb'
    have hswap : (((a++cycle)++b)++remaining).Perm ((a++b)++(cycle++remaining)) := by
      have hh : (cycle++b).Perm (b++cycle) := List.perm_append_comm
      simpa only [List.append_assoc] using (hh.append_left a).append_right remaining
    have hnewperm : (((a++cycle)++b)++remaining).Perm copies :=
      hswap.trans ((hcyclePerm.append_left (a++b)).trans (by simpa only [←hab] using hperm))
    have holdlen : a.length+b.length=n := by simpa only [hab,List.length_append] using hlen
    have hnewlen : ((a++cycle)++b).length=n+cycle.length := by
      simp only [List.length_append]
      omega
    have hbound : n+cycle.length≤copies.length := by
      have hh:=hnewperm.length_eq
      simp only [List.length_append,hnewlen] at hh
      omega
    have hh := hmax (n+cycle.length) hbound
      ⟨(a++cycle)++b,remaining,hnewlen,hnewchain,hnewperm⟩
    omega
  refine ⟨xs,hchain,?_⟩
  simpa only [hrestnil,List.append_nil] using hperm

end Euler

/-- Balanced edge multiplicities on the exact support of an actual
closed walk admit an actual Euler walk, retaining every edge copy. -/
theorem euler_reconstruction {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (s : V) (w copies : List E) (hw : G.Chain s s w)
    (hcopies : copies⊆G.edges) (hsupport : ∀ e,e∈copies ↔ e∈w)
    (hbalance : ∀ v,(copies.filter (fun e=>decide (G.source e=v))).length=
      (copies.filter (fun e=>decide (G.target e=v))).length) :
    ∃ out,G.Chain s s out ∧ out.Perm copies := by
  exact Euler.reconstruct G copies w s hw hcopies hsupport (Euler.balanced_of_filters G copies hbalance)

end PaperClosedWalkBound

#print axioms PaperClosedWalkBound.euler_reconstruction
