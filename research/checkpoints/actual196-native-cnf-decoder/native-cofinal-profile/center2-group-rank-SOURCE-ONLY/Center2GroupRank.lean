import MixedOldReuse
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA NativeVendor Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}

/-- The final target group is coarse; a single full cofinal edge may be
    used to escape a hard refined source fiber first. Both witnesses are
    independently physical, arbitrarily long original Link instances.
    No concatenation of their particular input/output words is assumed. -/
def CofinalAtMostTwo (R : DFA K) (S : DFA N) (x : FinalCell K) (b : FinalCell N) : Prop :=
  CofinalBetween R S x b ∨ ∃ y, CofinalLink R x y ∧ CofinalBetween R S y b

theorem cofinal_two_hop_bad (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (x : FinalCell K) (b : FinalCell N)
    (he : CofinalAtMostTwo R S x b)
    (hbad : ∀ y, cellProject f y=b → CofinalPhysical R y → CofinalBad R y) : CofinalBad R x := by
  have direct : ∀ a, CofinalBetween R S a b → CofinalBad R a := by
    intro a ha
    obtain ⟨y,hy,hxy⟩ := cofinal_between_lift R S f hproj a b ha
    exact CofinalBad.prior hxy (hbad y hy (cofinal_physical_endpoints R a y hxy).2)
  rcases he with h|⟨y,hxy,h⟩
  · exact direct x h
  · exact CofinalBad.prior hxy (direct y h)

/-- Group ranks alone suffice when every cofinal source fiber has a
    one-hop mixed exit or a full-plus-mixed two-hop exit to a lower group.
    The intermediate full target need not belong to a lower-ranked group.
    This avoids a separate individual-rank table. -/
theorem mixed_two_hop_group_rank_bad (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (rank : FinalCell N → Nat) (bound : Nat)
    (hdeny : ∀ x, allowed S (cellProject f x)=false → allowed R x=false)
    (hcover : ∀ x, CofinalPhysical R x → rank (cellProject f x)<bound →
      allowed S (cellProject f x)=false ∨
      ∃ b, CofinalAtMostTwo R S x b ∧ rank b<rank (cellProject f x)) :
    ∀ x, CofinalPhysical R x → rank (cellProject f x)<bound → CofinalBad R x := by
  have H : ∀ n : Nat, ∀ x, rank (cellProject f x)=n → n<bound → CofinalPhysical R x → CofinalBad R x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hn hphys
      rcases hcover x hphys (by omega) with hd|⟨b,he,hl⟩
      · exact CofinalBad.denied (hdeny x hd)
      · apply cofinal_two_hop_bad R S f hproj x b he
        intro y hy hp
        have hlt : rank (cellProject f y)<n := by rw [hy,←hx]; exact hl
        exact ih _ hlt y rfl (by omega) hp
  intro x hp hlt
  exact H _ x rfl hlt hp

#print axioms cofinal_two_hop_bad
#print axioms mixed_two_hop_group_rank_bad
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
