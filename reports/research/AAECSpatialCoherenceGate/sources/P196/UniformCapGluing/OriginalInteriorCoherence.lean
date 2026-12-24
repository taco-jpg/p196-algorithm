import P196.UniformCapGluing.OriginalSpatialCoherence

/-! The checked two-edge interior rule on complete original First228 words.
The frozen-left interface is reused without a uniform bulk. -/
namespace N76OriginalInteriorCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapPrefixGraph
open N76RightInteriorCoherence N76OriginalSpatialCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- On any original high-stationary / low-moving pair, a doubled target
coefficient followed by zero restricts the earlier actual coefficient to
zero, nine or ten. All prefixes, suffixes and three phase rows stay actual. -/
theorem first228_interior_rule
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Fin 228) (hclock : InteriorClock t)
    (P S V T U Z : List Nat) (n a q b r : Nat)
    (hp : P.length=n+1) (hs : S.length=n+1) (hv : V.length=n)
    (hQ0 : Q t=P++a::q::T)
    (hQ1 : Q (nextPhase t)=S++b::r::U)
    (hQ2 : Q (nextPhase (nextPhase t))=V++(2*b)::0::Z) :
    a=0 ∨ a=9 ∨ a=10 := by
  let t1 := nextPhase t
  let t2 := nextPhase t1
  let f := tableFrame (t.val%76)
  let g := tableFrame (t1.val%76)
  have hf : Shape f := table_shape _ (Nat.mod_lt _ (by decide))
  have hg : Shape g := table_shape _ (Nat.mod_lt _ (by decide))
  have literal := (literal_first228_iff_original Q).mpr h
  have e0 : Accept f (Q t) (Q t1) := by
    simpa only [Nat.mod_eq_of_lt t.isLt] using literal t.val t.isLt
  have e1 : Accept g (Q t1) (Q t2) := by
    simpa only [Nat.mod_eq_of_lt t1.isLt] using literal t1.val t1.isLt
  let d0 := (hiPad f (Q t)).headD 0
  let d1 := (hiPad g (Q t1)).headD 0
  let v0 := f.targetLeft.headD 0
  let v1 := g.targetLeft.headD 0
  have first := actual_accept_frozen_left f (Q t) (Q t1) hf e0
  have second := actual_accept_frozen_left g (Q t1) (Q t2) hg e1
  change Accept (rightFrame f f.lowIn d0 v0) (Q t) (Q t1) at first
  change Accept (rightFrame g g.lowIn d1 v1) (Q t1) (Q t2) at second
  rw [hQ0,hQ1] at first
  rw [hQ1] at second
  change Six.high t=true ∧ Six.moving t=false ∧
    Six.high t1=false ∧ Six.moving t1=true at hclock
  rcases hclock with ⟨hH0,hM0,hH1,hM1⟩
  have gf := original_prefix_geometry t
  have gg := original_prefix_geometry t1
  have hfH : f.highLeft0.length=1 := by simpa [f,hH0] using gf.1
  have hfM : f.targetLeft.length=0 := by simpa [f,hM0] using gf.2
  have hgH : g.highLeft0.length=0 := by simpa [g,hH1] using gg.1
  have hgM : g.targetLeft.length=1 := by simpa [g,hM1] using gg.2
  have hC : n+1<(Q t2).length := by
    rw [hQ2]
    simp only [List.length_append,List.length_cons,hv]
    omega
  have hd : coeff (Q t2) n=2*b := by
    rw [hQ2,←hv]
    simp [coeff,List.drop_append]
  have hz : coeff (Q t2) (n+1)=0 := by
    rw [hQ2,←hv]
    simp [coeff,List.drop_append]
  exact physical_two_edge_interior_rule f g P S T U (Q t2) a q b r n
    f.lowIn d0 v0 g.lowIn d1 v1 hp hs hf.highIn hg.highIn hg.lowIn
    hfH hfM hgH hgM hC hd hz first second

#print axioms first228_interior_rule
end N76OriginalInteriorCoherence
