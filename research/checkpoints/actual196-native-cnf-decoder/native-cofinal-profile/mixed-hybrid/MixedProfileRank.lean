import SparseFiberRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}

/-- Separate the source memory from the target memory. A mixed edge need
    not identify any fixed refined target, but its OLD target is fixed. -/
def CofinalBetween (R : DFA K) (S : DFA N) (x : FinalCell K) (y : FinalCell N) : Prop :=
  ∀ B : Nat, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    S.run S.start v.pairs=y.1 ∧ v.center=slotCenter y.2.val

def CofinalPhysical (R : DFA K) (x : FinalCell K) : Prop :=
  ∀ B : Nat, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val

theorem next_link_exists {u v : Word} (h : Link u v) : ∃ z, Link v z := by
  obtain ⟨L,q,ha,_,rfl⟩ := h
  exact ⟨_,nextWidth q L,nextColumns q L,NormalizationBridge.admissible_next q L ha,rfl,rfl⟩

theorem cofinal_physical_endpoints (R : DFA K) (x y : FinalCell K) (h : CofinalLink R x y) :
    CofinalPhysical R x ∧ CofinalPhysical R y := by
  constructor
  · intro B
    obtain ⟨u,v,hl,hu,_,hin,hc,_,_⟩ := h B
    exact ⟨u,v,hl,hu,hin,hc⟩
  · intro B
    obtain ⟨u,v,hl,_,hv,_,_,hout,hc⟩ := h B
    obtain ⟨z,hz⟩ := next_link_exists hl
    exact ⟨v,z,hz,hv,hout,hc⟩

/-- No target product search is needed. Unbounded mixed links split among
    finitely many refined target states; at least one target survives
    arbitrarily large cutoffs, and projects to the specified old cell. -/
theorem cofinal_between_lift (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (x : FinalCell K) (b : FinalCell N)
    (h : CofinalBetween R S x b) : ∃ y, cellProject f y=b ∧ CofinalLink R x y := by
  let P (j : Fin K) (B : Nat) : Prop := ∃ u v : Word,
    Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    R.run R.start v.pairs=j ∧ v.center=slotCenter b.2.val ∧ f j=b.1
  have hm : ∀ j l m, l≤m → P j m → P j l := by
    intro j l m hle hp
    obtain ⟨u,v,hl,hu,hv,ha,hc,hj,hv',hb⟩ := hp
    exact ⟨u,v,hl,Nat.le_trans hle hu,Nat.le_trans hle hv,ha,hc,hj,hv',hb⟩
  have H : ∀ B, ∃ j∈List.finRange K, P j B := by
    intro B
    obtain ⟨u,v,hl,hu,hv,ha,hc,hb,hv'⟩ := h B
    refine ⟨R.run R.start v.pairs,List.mem_ofFn.mpr ⟨_,rfl⟩,u,v,hl,hu,hv,ha,hc,rfl,hv',?_⟩
    rw [hproj v.pairs,hb]
  obtain ⟨j,_,hj⟩ := finite_cofinal_fiber (List.finRange K) P hm H
  obtain ⟨_,_,_,_,_,_,_,_,_,hjb⟩ := hj 0
  refine ⟨(j,b.2),Prod.ext hjb rfl,?_⟩
  intro B
  obtain ⟨u,v,hl,hu,hv,ha,hc,hj,hv',_⟩ := hj B
  exact ⟨u,v,hl,hu,hv,ha,hc,hj,hv'⟩

/-- Universal coverage of PHYSICALLY COFINAL source fibers suffices to
    descend a group rank, even when their individual target refined states
    are unknown. Partial exceptions may instead be supplied by exact
    finite bad paths at the current source fiber (individual fallback). -/
theorem mixed_group_rank_bad (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (rank : FinalCell N → Nat) (bound : Nat)
    (hdeny : ∀ x, allowed S (cellProject f x)=false → allowed R x=false)
    (hcover : ∀ x, CofinalPhysical R x → rank (cellProject f x)<bound →
      allowed S (cellProject f x)=false ∨ CofinalBad R x ∨
      ∃ b, CofinalBetween R S x b ∧ rank b<rank (cellProject f x)) :
    ∀ x, CofinalPhysical R x → rank (cellProject f x)<bound → CofinalBad R x := by
  have H : ∀ n : Nat, ∀ x, rank (cellProject f x)=n → n<bound → CofinalPhysical R x → CofinalBad R x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hn hphys
      rcases hcover x hphys (by omega) with hd|hb|⟨b,he,hl⟩
      · exact CofinalBad.denied (hdeny x hd)
      · exact hb
      · obtain ⟨y,hy,hxy⟩ := cofinal_between_lift R S f hproj x b he
        have hp := (cofinal_physical_endpoints R x y hxy).2
        have hn' : rank (cellProject f y)<n := by rw [hy,←hx]; exact hl
        exact CofinalBad.prior hxy (ih _ hn' y rfl (by omega) hp)
  intro x hx hlt
  exact H _ x rfl hlt hx

#print axioms next_link_exists
#print axioms cofinal_physical_endpoints
#print axioms cofinal_between_lift
#print axioms mixed_group_rank_bad
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
