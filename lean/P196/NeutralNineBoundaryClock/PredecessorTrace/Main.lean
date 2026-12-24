import P196.NeutralNineBoundaryClock.PredecessorTrace.Data

/-! Extend any existing actual refined boundary trace with one coherent
predecessor and its genuine prefix inlet at every independent phase.
The added equations constrain the SAME source coefficient and carry
on the even and nonabsorbing odd edges. This is a necessary projection,
not a converse from projected cycles to physical caps. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem actual_pinned (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) (s : BoundaryState) (p : PredecessorState)
    (h : RealizesPredecessor (P t) t s p) :
    PinnedPredecessor t s p := by
  unfold PinnedPredecessor
  cases hp : p.previous with
  | none => trivial
  | some w =>
      intro he hx
      obtain ⟨E,hE,hIn⟩ := realizes_pair (P t) t s p w h hp
      exact FourStepNeighbor.left20_four_edge_predecessor P hw hL hC
        t ht he E w s.defect s.run hE hx

/-- Original full acceptance supplies the retained-pair equations.
The target index is literally (t+1)%228. Only the exterior frame label
is reduced modulo76; source and target words are never identified at76. -/
theorem actual_predecessor_edge (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (hC : ∀ u, u<228 → u%2=1 →
      leftCarry (P ((u+1)%228)) ((u+1)%228)=leftCarry (P u) u)
    (t : Nat) (ht : t<228) (s z : BoundaryState)
    (p q : PredecessorState)
    (hs : RefinedGoodBoundary t s)
    (hRs : RealizesBoundary P t s)
    (hRz : RealizesBoundary P ((t+1)%228) z)
    (hBase : RefinedBoundaryEdge t s z)
    (hPs : RealizesPredecessor (P t) t s p)
    (hPz : RealizesPredecessor (P ((t+1)%228)) ((t+1)%228) z q) :
    PredecessorEdge t s z p q := by
  let j := (t+1)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hmod : j%76=(t+1)%76 :=
    Nat.mod_mod_of_dvd (t+1) (by decide : 76∣228)
  have hA : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P j++[9,9]) := hL t ht
  have hn : s.defect≠9 := hs.1.2.2.1
  have hsCarry : s.carry=leftCarry (P t) t := hRs.2.1
  have hzRun : z.run=tailNines (P j) := hRz.1
  unfold PredecessorEdge
  by_cases he : t%2=0
  · rw [if_pos he]
    cases hp : p.previous with
    | none => cases q.previous <;> trivial
    | some w =>
        cases hq : q.previous with
        | none => trivial
        | some v =>
            obtain ⟨E,hE,hIn⟩ := realizes_pair (P t) t s p w hPs hp
            obtain ⟨D,hD,hOut⟩ := realizes_pair (P j) j z q v hPz hq
            have hEdge := hBase.1
            simp only [BoundaryEdge,if_pos he] at hEdge
            have hD' : P j=D++[v,oppositeBand s.defect]++
                List.replicate z.run 9 := by
              simpa only [hEdge.2.2] using hD
            have hPair := NonabsorbingNeighbor.even_pair_formula
              (P t) (P j) E D w s.defect v s.run z.run t
              hE hD' hn he hEdge.2.1 hA
            simpa only [← hIn,← hsCarry] using hPair.2
  · rw [if_neg he]
    by_cases hRun : z.run=s.run+move t
    · rw [if_pos hRun]
      have ho : t%2=1 := by omega
      obtain ⟨A,hPA,hInput⟩ :=
        realizes_defect_prefix (P t) t s p hPs
      have hSame : leftCarry (P j) (t+1)=leftCarry (P t) t := by
        have hh := hC t ht ho
        change leftCarry (P j) j=leftCarry (P t) t at hh
        simpa only [leftCarry,hmod] using hh
      have hTrans := odd_defect_transition (P t) (P j) A s.defect s.run t
        (hw t ht) (hw j hj) hPA hn ho hA hSame
        (NonSaturation.no_nine_row P hw hL j hj)
      dsimp only at hTrans
      have hDefect :
          z.defect=(s.defect+intoDefect p)%10+
            (s.defect+(1-s.carry))%10 := by
        rcases hTrans with hGain | ⟨hNot,hR,hI,hQ,hNon,B,hPB⟩
        · omega
        · rcases hRz.2.2 with ⟨D,hPD⟩
          have hPB' : P j=B++
              [(s.defect+exitCarry A (tableFrame (t%76)).lowIn)%10+
                (s.defect+(1-leftCarry (P t) t))%10]++
              List.replicate z.run 9 := by
            simpa only [← hzRun] using hPB
          have hPre := (List.append_left_inj (List.replicate z.run 9)).mp
            (hPD.symm.trans hPB')
          have hLast : z.defect=
              (s.defect+exitCarry A (tableFrame (t%76)).lowIn)%10+
                (s.defect+(1-leftCarry (P t) t))%10 := by
            simpa using congrArg List.getLast? hPre
          simpa only [hInput,← hsCarry] using hLast
      refine ⟨hDefect,?_⟩
      cases hp : p.previous with
      | none => cases q.previous <;> trivial
      | some w =>
          cases hq : q.previous with
          | none => trivial
          | some v =>
              obtain ⟨E,hE,hIn⟩ := realizes_pair (P t) t s p w hPs hp
              obtain ⟨D,hD,hOut⟩ := realizes_pair (P j) j z q v hPz hq
              have hPair := FourStepNeighbor.odd_pair_formula
                (P t) (P j) E D w s.defect v z.defect s.run z.run t
                hE hD ho hRun hA
              dsimp only at hPair
              simpa only [← hIn,← hsCarry] using hPair.2
    · rw [if_neg hRun]
      trivial

/-- An extension of any already supplied actual refined trace.
Its BoundaryState function is unchanged, including the closing edge.
Every added inlet is tied to the same actual row prefix. -/
theorem extend_actual_trace (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (S : Fin 228 → BoundaryState)
    (hS : ∀ t : Fin 228,
      RefinedGoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) ∧
      RefinedBoundaryEdge t.val (S t)
        (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩)) :
    ∃ N : Fin 228 → PredecessorState, ∀ t : Fin 228,
      GoodPredecessor t.val (S t) (N t) ∧
      PinnedPredecessor t.val (S t) (N t) ∧
      RealizesPredecessor (P t.val) t.val (S t) (N t) ∧
      PredecessorEdge t.val (S t)
        (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) (N t)
        (N ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) := by
  classical
  have hex := fun t : Fin 228 =>
    predecessor_exists P t.val (S t) (hw t.val t.isLt)
      (hL t.val t.isLt).1 (hS t).2.1
  let N : Fin 228 → PredecessorState := fun t => Classical.choose (hex t)
  have hN : ∀ t : Fin 228,
      GoodPredecessor t.val (S t) (N t) ∧
      RealizesPredecessor (P t.val) t.val (S t) (N t) :=
    fun t => Classical.choose_spec (hex t)
  refine ⟨N,?_⟩
  intro t
  let j : Fin 228 := ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩
  refine ⟨(hN t).1,?_,(hN t).2,?_⟩
  · exact actual_pinned P hw hL hC t.val t.isLt (S t) (N t) (hN t).2
  · exact actual_predecessor_edge P hw hL hC t.val t.isLt (S t) (S j)
      (N t) (N j) (hS t).1 (hS t).2.1 (hS j).2.1 (hS t).2.2
      (hN t).2 (hN j).2

/-- Necessary predecessor-carry trace for the actual228 LEFT20 return.
The two finite state functions describe the same physical rows.
No projected-cycle converse or new positive-gain language is asserted. -/
theorem left20_predecessor_trace (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t) :
    ∃ S : Fin 228 → BoundaryState, ∃ N : Fin 228 → PredecessorState,
      ∀ t : Fin 228,
        RefinedGoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) ∧
        RefinedBoundaryEdge t.val (S t)
          (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) ∧
        GoodPredecessor t.val (S t) (N t) ∧
        PinnedPredecessor t.val (S t) (N t) ∧
        RealizesPredecessor (P t.val) t.val (S t) (N t) ∧
        PredecessorEdge t.val (S t)
          (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) (N t)
          (N ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) := by
  obtain ⟨S,hS⟩ := left20_refined_boundary_trace P hw hL hC
  obtain ⟨N,hN⟩ := extend_actual_trace P hw hL hC S hS
  exact ⟨S,N,fun t => ⟨(hS t).1,(hS t).2.1,(hS t).2.2,hN t⟩⟩

#print axioms actual_pinned
#print axioms actual_predecessor_edge
#print axioms extend_actual_trace
#print axioms left20_predecessor_trace
end NeutralNineBoundaryClock.PredecessorTrace
