import P196.NeutralNineCap.OneStockReserve

/-! The exact temporal obstruction once each two-clock block adds one
physical column but at least one cap coefficient. All growth bits below
are computed from the SAME prescribed caps. The pair-length premise
is explicit; no growing-image or seed196 entry is asserted here. -/
namespace NeutralNineCap.OneStockPairDeficit
open NeutralNineCap.OneStockReserve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem growth_over_pairs (g : Nat→Nat) (s : Nat)
    (hpair : ∀ n,g (s+2*n)+g (s+2*n+1)=1) :
    ∀ n,growthPrefix g (s+2*n)=growthPrefix g s+n := by
  intro n
  induction n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    have hindex : s+2*(n+1)=(s+2*n+1)+1 := by omega
    rw [hindex,growthPrefix,growthPrefix]
    have hp:=hpair n
    omega

private theorem cap_over_pairs (B : Nat→List Nat) (s : Nat)
    (hpair : ∀ n,(B (s+2*n)).length+1≤(B (s+2*(n+1))).length) :
    ∀ n,(B s).length+n≤(B (s+2*n)).length := by
  intro n
  induction n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    have hp:=hpair n
    omega

/-- One computed growth per pair and at least one new cap coefficient
per pair force unbounded twice-length-minus-growth deficit. This uses
an arbitrary start time, not only an initial phase-zero alignment. -/
theorem pair_growth_unbounded_deficit
    (B : Nat→List Nat) (c : Nat→Nat) (s : Nat)
    (hclock : ∀ n,
      capClock (c (s+2*n)) (B (s+2*n))+
        capClock (c (s+2*n+1)) (B (s+2*n+1))=1)
    (hcap : ∀ n,(B (s+2*n)).length+1≤(B (s+2*(n+1))).length) :
    ∀ K,∃ t,K+growthPrefix (fun i=>capClock (c i) (B i)) t<
      2*(B t).length := by
  intro K
  let g:=fun i=>capClock (c i) (B i)
  let n:=K+growthPrefix g s+1
  have hn : n=K+growthPrefix g s+1 := rfl
  have hg:=growth_over_pairs g s hclock n
  have hl:=cap_over_pairs B s hcap n
  refine ⟨s+2*n,?_⟩
  change K+growthPrefix g (s+2*n)<2*(B (s+2*n)).length
  rw [hg]
  omega

/-- Therefore no finite initial stock can protect two reset cells at
every time in such a cap orbit. The original orbit may leave this model
after stock exhaustion; no conclusion about its later clocks follows. -/
theorem pair_growth_no_finite_reserve
    (B : Nat→List Nat) (c : Nat→Nat) (s : Nat)
    (hclock : ∀ n,
      capClock (c (s+2*n)) (B (s+2*n))+
        capClock (c (s+2*n+1)) (B (s+2*n+1))=1)
    (hcap : ∀ n,(B (s+2*n)).length+1≤(B (s+2*(n+1))).length) :
    ¬∃ m0,∀ t,reserveDemand B (fun i=>capClock (c i) (B i)) t≤m0 := by
  intro h
  obtain ⟨K,hK⟩:=
    (finite_reserve_iff_bounded_deficit B (fun i=>capClock (c i) (B i))).mp h
  obtain ⟨t,ht⟩:=pair_growth_unbounded_deficit B c s hclock hcap K
  have hb:=hK t
  omega

#print axioms pair_growth_unbounded_deficit
#print axioms pair_growth_no_finite_reserve
end NeutralNineCap.OneStockPairDeficit
