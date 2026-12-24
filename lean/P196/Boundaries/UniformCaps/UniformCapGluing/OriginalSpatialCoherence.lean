import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthApplication

/-! Transfer the checked spatial obstruction to complete original First228
words. Only the actually selected high-left pad is frozen; the source,
target, physical inlets, opposite border and suffix guard stay unchanged. -/
namespace N76OriginalSpatialCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapPrefixGraph
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem short_replicate_head (A : List Nat) (h : A.length≤1) :
    List.replicate A.length (A.headD 0)=A := by
  cases A with
  | nil => rfl
  | cons a A =>
    have hz : A.length=0 := by simp only [List.length_cons] at h; omega
    have he : A=[] := List.length_eq_zero_iff.mp hz
    subst A
    rfl

/-- A complete physical edge implies the synthetic interface with its
actual selected left pad. This is a one-way guard weakening on the SAME
words, without a bulk value or a cap decomposition. -/
theorem actual_accept_frozen_left (f : CapFrame) (W Z : List Nat)
    (hf : Shape f) (h : Accept f W Z) :
    Accept (rightFrame f f.lowIn ((hiPad f W).headD 0) (f.targetLeft.headD 0)) W Z := by
  have hsmall : (hiPad f W).length≤1 := by
    rw [selected_hi_length f W hf]
    have hs := hf.highSum
    omega
  have hpad : List.replicate f.highLeft0.length ((hiPad f W).headD 0)=hiPad f W := by
    rw [←selected_hi_length f W hf]
    exact short_replicate_head (hiPad f W) hsmall
  have ht : List.replicate f.targetLeft.length (f.targetLeft.headD 0)=f.targetLeft :=
    short_replicate_head f.targetLeft (by have hs := hf.targetSum; omega)
  have hw : frameWindow
      (rightFrame f f.lowIn ((hiPad f W).headD 0) (f.targetLeft.headD 0)) W=
      frameWindow f W := by
    simp only [frameWindow,rightFrame,ite_self]
    change window W f.lowIn f.highIn (loPad f W)
      (List.replicate f.highLeft0.length ((hiPad f W).headD 0)) (endPad f W)=
      window W f.lowIn f.highIn (loPad f W) (hiPad f W) (endPad f W)
    rw [hpad]
  refine ⟨h.1,?_,?_,?_⟩
  · simp only [rightFrame,ite_self]
  · change frameWindow
      (rightFrame f f.lowIn ((hiPad f W).headD 0) (f.targetLeft.headD 0)) W=
      List.replicate f.targetLeft.length (f.targetLeft.headD 0)++Z++f.targetRight
    rw [hw,ht]
    exact h.2.2.1
  · exact h.2.2.2

/-- The shared odd-doubling pattern is impossible in any original First228
word stream at any common spatial index. The four prefixes and tails may
vary independently. No uniform collar, cap return, or repeated lap is used. -/
theorem first228_spatial_odd_obstruction
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Fin 228) (hclock : SpatialClock t)
    (P0 P1 P2 P3 T0 T1 T2 T3 : List Nat)
    (n b0 b1 b2 x q0 q1 q2 q3 z3 : Nat)
    (hp0 : P0.length=n) (hp1 : P1.length=n)
    (hp2 : P2.length=n) (hp3 : P3.length=n)
    (hb0 : 10≤b0) (hb1 : 10≤b1) (hb2 : b2≤8)
    (hQ0 : Q t=P0++b0::9::9::q0::T0)
    (hQ1 : Q (nextPhase t)=P1++b1::9::9::q1::T1)
    (hQ2 : Q (nextPhase (nextPhase t))=P2++b2::x::9::q2::T2)
    (hQ3 : Q (nextPhase (nextPhase (nextPhase t)))=
      P3++(2*x+1)::z3::0::q3::T3) : False := by
  let t1 := nextPhase t
  let t2 := nextPhase t1
  let t3 := nextPhase t2
  let f0 := tableFrame (t.val%76)
  let f1 := tableFrame (t1.val%76)
  let f2 := tableFrame (t2.val%76)
  have hf0 : Shape f0 := table_shape _ (Nat.mod_lt _ (by decide))
  have hf1 : Shape f1 := table_shape _ (Nat.mod_lt _ (by decide))
  have hf2 : Shape f2 := table_shape _ (Nat.mod_lt _ (by decide))
  have literal := (literal_first228_iff_original Q).mpr h
  have e0 : Accept f0 (Q t) (Q t1) := by
    simpa only [Nat.mod_eq_of_lt t.isLt] using literal t.val t.isLt
  have e1 : Accept f1 (Q t1) (Q t2) := by
    simpa only [Nat.mod_eq_of_lt t1.isLt] using literal t1.val t1.isLt
  have e2 : Accept f2 (Q t2) (Q t3) := by
    simpa only [Nat.mod_eq_of_lt t2.isLt] using literal t2.val t2.isLt
  let d0 := (hiPad f0 (Q t)).headD 0
  let d1 := (hiPad f1 (Q t1)).headD 0
  let d2 := (hiPad f2 (Q t2)).headD 0
  let v0 := f0.targetLeft.headD 0
  let v1 := f1.targetLeft.headD 0
  let v2 := f2.targetLeft.headD 0
  have edge0 := actual_accept_frozen_left f0 (Q t) (Q t1) hf0 e0
  have edge1 := actual_accept_frozen_left f1 (Q t1) (Q t2) hf1 e1
  have edge2 := actual_accept_frozen_left f2 (Q t2) (Q t3) hf2 e2
  change Accept (rightFrame f0 f0.lowIn d0 v0) (Q t) (Q t1) at edge0
  change Accept (rightFrame f1 f1.lowIn d1 v1) (Q t1) (Q t2) at edge1
  change Accept (rightFrame f2 f2.lowIn d2 v2) (Q t2) (Q t3) at edge2
  rw [hQ0,hQ1] at edge0
  rw [hQ1,hQ2] at edge1
  rw [hQ2,hQ3] at edge2
  change Six.high t=false ∧ Six.moving t=false ∧
    Six.high t1=true ∧ Six.moving t1=false ∧
    Six.high t2=false ∧ Six.moving t2=true at hclock
  rcases hclock with ⟨hH0,hM0,hH1,hM1,hH2,hM2⟩
  have g0 := original_prefix_geometry t
  have g1 := original_prefix_geometry t1
  have g2 := original_prefix_geometry t2
  have gH0 : f0.highLeft0.length=0 := by simpa [f0,hH0] using g0.1
  have gM0 : f0.targetLeft.length=0 := by simpa [f0,hM0] using g0.2
  have gH1 : f1.highLeft0.length=1 := by simpa [f1,hH1] using g1.1
  have gM1 : f1.targetLeft.length=0 := by simpa [f1,hM1] using g1.2
  have gH2 : f2.highLeft0.length=0 := by simpa [f2,hH2] using g2.1
  have gM2 : f2.targetLeft.length=1 := by simpa [f2,hM2] using g2.2
  exact physical_spatial_odd_edge_obstruction f0 f1 f2
    P0 P1 P2 P3 T0 T1 T2 T3 n b0 b1 b2 x q0 q1 q2 q3 z3
    f0.lowIn f1.lowIn f2.lowIn d0 d1 d2 v0 v1 v2
    hp0 hp1 hp2 hp3 hf0.lowIn hf1.lowIn hf2.lowIn
    hf0.highIn hf1.highIn hf2.highIn gH0 gM0 gH1 gM1 gH2 gM2
    hb0 hb1 hb2 edge0 edge1 edge2

#print axioms actual_accept_frozen_left
#print axioms first228_spatial_odd_obstruction
end N76OriginalSpatialCoherence
