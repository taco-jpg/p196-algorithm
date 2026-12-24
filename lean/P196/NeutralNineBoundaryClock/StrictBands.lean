import P196.NeutralNineBoundaryClock.State

/-! Two consecutive necessary boundary edges remove the extreme
8/10 defects. This is an actual-cap consequence through the already
checked cyclic trace; it does not assert that projected cycles are caps. -/
namespace NeutralNineBoundaryClock.StrictBands

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem of_edges (t : Nat) (s z u : BoundaryState) (he : t%2=0)
    (hs : GoodBoundary t s) (hu : GoodBoundary (t+2) u)
    (hE : BoundaryEdge t s z) (hO : BoundaryEdge (t+1) z u) :
    (s.carry=0 ∧ 4≤s.defect ∧ s.defect≤7) ∨
    (s.carry=1 ∧ 11≤s.defect ∧ s.defect≤14) := by
  have ho : ¬(t+1)%2=0 := by omega
  have he2 : (t+2)%2=0 := by omega
  rcases hs with ⟨hr,hx,hn,hc,hband⟩
  rcases hu with ⟨hur,hux,hun,huc,huband⟩
  simp only [he,if_pos rfl] at hband
  simp only [he2,if_pos rfl] at huband
  simp only [BoundaryEdge,he,if_pos rfl] at hE
  simp only [BoundaryEdge,if_neg ho] at hO
  rcases hband with ⟨h0,hlo,hhi⟩ | ⟨h1,hlo,hhi⟩
  · by_cases hb : s.defect≤7
    · exact Or.inl ⟨h0,hlo,hb⟩
    · have hx8 : s.defect=8 := by omega
      have hzc : z.carry=1 := by
        simpa only [h0,Nat.sub_zero] using hE.1
      have hzx : z.defect=18 := by
        simpa only [hx8,oppositeBand,if_pos (by decide : 8<9)] using hE.2.2
      rcases hO.2 with hGain | ⟨hNot,hRun,a,ha,hy⟩
      · omega
      · have hab := a.isLt
        rcases huband with hU0 | hU1 <;> omega
  · by_cases hb : 11≤s.defect
    · exact Or.inr ⟨h1,hb,hhi⟩
    · have hx10 : s.defect=10 := by omega
      have hzc : z.carry=0 := by
        simpa only [h1,Nat.sub_self] using hE.1
      have hzx : z.defect=0 := by
        simpa only [hx10,oppositeBand,if_neg (by decide : ¬10<9)] using hE.2.2
      rcases hO.2 with hGain | ⟨hNot,hRun,a,ha,hy⟩
      · omega
      · have hab := a.isLt
        rcases huband with hU0 | hU1 <;> omega

/-- Every actual even source in a returning LEFT20 cap satisfies these
strict bands, including the two-edge source226-to227-to0 transition. -/
theorem left20_strict_bands (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (he : t%2=0) :
    ∃ A x, x≠9 ∧ P t=A++[x]++List.replicate (tailNines (P t)) 9 ∧
      ((leftCarry (P t) t=0 ∧ 4≤x ∧ x≤7) ∨
       (leftCarry (P t) t=1 ∧ 11≤x ∧ x≤14)) := by
  obtain ⟨S,hS⟩ := left20_boundary_trace P hw hL hC
  have h1 : t+1<228 := by omega
  have hm1 : (t+1)%228=t+1 := Nat.mod_eq_of_lt h1
  let i : Fin 228 := ⟨t,ht⟩
  let j : Fin 228 := ⟨t+1,h1⟩
  let k : Fin 228 := ⟨(t+2)%228,Nat.mod_lt _ (by decide)⟩
  have hi := hS i
  have hj := hS j
  have hk := hS k
  have hE : BoundaryEdge t (S i) (S j) := by
    simpa only [i,j,hm1] using hi.2.2
  have hO : BoundaryEdge (t+1) (S j) (S k) := by
    simpa only [j,k,Nat.add_assoc] using hj.2.2
  have hpar : k.val%2=(t+2)%2 :=
    Nat.mod_mod_of_dvd (t+2) (by decide : 2∣228)
  have hgood : GoodBoundary (t+2) (S k) := by
    simpa only [GoodBoundary,hpar] using hk.1
  have hband := of_edges t (S i) (S j) (S k) he hi.1 hgood hE hO
  rcases hi.2.1 with ⟨hr,hc,A,hp⟩
  refine ⟨A,(S i).defect,hi.1.2.2.1,?_,?_⟩
  · simpa only [i,hr] using hp
  · simpa only [i,hc] using hband

#print axioms of_edges
#print axioms left20_strict_bands
end NeutralNineBoundaryClock.StrictBands
