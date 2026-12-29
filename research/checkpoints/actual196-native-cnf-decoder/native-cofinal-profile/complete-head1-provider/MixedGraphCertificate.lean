import MixedProfileTrace
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA NativeVendor Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K L : Nat}

/-- A small exact positive certificate of selected mixed nodes. No
    unverified SCC/exhaustiveness assumption. Works equally for full
    source/target profile (R=S) and asymmetric source→coarse target. -/
structure MixedGraphCert (R : DFA K) (S : DFA N) (L : Nat) where
  pos : 0<L
  node : Fin L → MixedNode K N
  parent : Fin L → Fin L × Nat × Nat
  mark : Fin L → Bool
  pred : Fin L → Fin L × Nat × Nat
  origin : node ⟨0,pos⟩=mixedOrigin R S
  reach : ∀ i, i.val=0 ∨ ((parent i).1.val<i.val ∧ MixedArc R S (node (parent i).1) (node i) (parent i).2.1 (parent i).2.2)
  cofinal : ∀ i, mark i=true → mark (pred i).1=true ∧ MixedArc R S (node (pred i).1) (node i) (pred i).2.1 (pred i).2.2

theorem mixed_cert_reachable (R : DFA K) (S : DFA N) (C : MixedGraphCert R S L) (i : Fin L) :
    MixedReach R S (C.node i) := by
  have H : ∀ n : Nat, ∀ a : Fin L, a.val=n → MixedReach R S (C.node a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases C.reach a with hz|⟨hp,ha⟩
      · have hz' : a=⟨0,C.pos⟩ := Fin.ext hz
        rw [hz',C.origin]
        exact mixed_reach_start R S
      · exact mixed_reach_more R S (ih _ (by omega) _ rfl) ha
  exact H i.val i rfl

theorem mixed_cert_cofinal (R : DFA K) (S : DFA N) (C : MixedGraphCert R S L) (i : Fin L) (hi : C.mark i=true) :
    MixedCofinal R S (C.node i) := by
  let P : MixedNode K N → Prop := fun a => ∃ j, C.mark j=true ∧ C.node j=a
  apply mixed_cofinal_predecessors R S P
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    exact mixed_cert_reachable R S C j
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨hm,hp⟩ := C.cofinal j hj
    exact ⟨C.node (C.pred j).1,(C.pred j).2.1,(C.pred j).2.2,⟨(C.pred j).1,hm,rfl⟩,hp⟩
  · exact ⟨i,hi,rfl⟩

#print axioms mixed_cert_reachable
#print axioms mixed_cert_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
