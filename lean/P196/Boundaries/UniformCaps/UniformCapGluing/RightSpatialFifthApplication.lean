import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherenceApplication

/-! The generalized spatial obstruction on actual original228 cap rows.
All rotations, arbitrary eligible spatial positions, and the closing edge
are retained. The clock conditions are explicit original physical flags. -/
namespace N76RightSpatialFifthCoherence
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SpatialClock (t : Fin 228) : Prop :=
  Six.high t=false ∧ Six.moving t=false ∧ InteriorClock (nextPhase t)

def SpatialOddTrace (R : Nat → List Nat) (t : Fin 228) (j : Nat) : Prop :=
  let t1 := nextPhase t
  let t2 := nextPhase t1
  let t3 := nextPhase t2
  10≤coeff (R t) j ∧ coeff (R t) (j+1)=9 ∧ coeff (R t) (j+2)=9 ∧
  10≤coeff (R t1) j ∧ coeff (R t1) (j+1)=9 ∧ coeff (R t1) (j+2)=9 ∧
  coeff (R t2) j≤8 ∧ coeff (R t2) (j+2)=9 ∧
  coeff (R t3) j=2*coeff (R t2) (j+1)+1 ∧ coeff (R t3) (j+2)=0

private theorem split_four (W : List Nat) (j : Nat) (hw : j+4≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::coeff W (j+2)::coeff W (j+3)::T ∧
      P.length=j := by
  have hl : 4≤(W.drop j).length := by simp only [List.length_drop]; omega
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop j).length)
  have hlA : 3≤A.length := by rw [ha,List.length_cons] at hl; omega
  obtain ⟨b,B,hb⟩ := List.exists_cons_of_length_pos (by omega : 0<A.length)
  have hlB : 2≤B.length := by rw [hb,List.length_cons] at hlA; omega
  obtain ⟨c,C,hc⟩ := List.exists_cons_of_length_pos (by omega : 0<B.length)
  have hlC : 1≤C.length := by rw [hc,List.length_cons] at hlB; omega
  obtain ⟨q,T,hq⟩ := List.exists_cons_of_length_pos (by omega : 0<C.length)
  have hd : W.drop j=a::b::c::q::T := by rw [ha,hb,hc,hq]
  have h0 : coeff W j=a := by simp only [coeff,hd,List.headD_cons]
  have h1 : coeff W (j+1)=b := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  have h2 : coeff W (j+2)=c := by
    change coeff W ((j+1)+1)=c
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  have h3 : coeff W (j+3)=q := by
    change coeff W (((j+1)+1)+1)=q
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W = W.take j++W.drop j := (List.take_append_drop j W).symm
    _ = W.take j++coeff W j::coeff W (j+1)::coeff W (j+2)::coeff W (j+3)::T := by
      rw [hd,h0,h1,h2,h3]

/-- Every actual original228 cap excludes the generalized three-edge
pattern at every eligible common spatial position and scalar rotation. -/
theorem right228_spatial_odd_exclusion (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (j : Nat)
    (hclock : SpatialClock t)
    (hw : ∀ p : Fin 228, j+4≤(R p).length) : ¬SpatialOddTrace R t j := by
  intro ht
  let t1 := nextPhase t
  let t2 := nextPhase t1
  let t3 := nextPhase t2
  let f0 := tableFrame (t.val%76)
  let f1 := tableFrame (t1.val%76)
  let f2 := tableFrame (t2.val%76)
  let u0 := sixValue rotation t.val
  let u1 := sixValue rotation t1.val
  let u2 := sixValue rotation t2.val
  let u3 := sixValue rotation t3.val
  obtain ⟨P0,T0,e0,p0⟩ := split_four (R t) j (hw t)
  obtain ⟨P1,T1,e1,p1⟩ := split_four (R t1) j (hw t1)
  obtain ⟨P2,T2,e2,p2⟩ := split_four (R t2) j (hw t2)
  obtain ⟨P3,T3,e3,p3⟩ := split_four (R t3) j (hw t3)
  change 10≤coeff (R t) j ∧ coeff (R t) (j+1)=9 ∧ coeff (R t) (j+2)=9 ∧
    10≤coeff (R t1) j ∧ coeff (R t1) (j+1)=9 ∧ coeff (R t1) (j+2)=9 ∧
    coeff (R t2) j≤8 ∧ coeff (R t2) (j+2)=9 ∧
    coeff (R t3) j=2*coeff (R t2) (j+1)+1 ∧ coeff (R t3) (j+2)=0 at ht
  rcases ht with ⟨hb0,hc0,hd0,hb1,hc1,hd1,hb2,hd2,hb3,hd3⟩
  change Six.high t=false ∧ Six.moving t=false ∧
    Six.high t1=true ∧ Six.moving t1=false ∧
    Six.high t2=false ∧ Six.moving t2=true at hclock
  rcases hclock with ⟨hH0,hM0,hH1,hM1,hH2,hM2⟩
  have hh0 : f0.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hh1 : f1.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hh2 : f2.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have low (s : Fin 228) : sixCarry rotation s.val≤1 := by
    have hs := six_bound rotation s.val
    unfold sixCarry
    omega
  have gH0 : f0.highLeft0.length=0 := by
    simpa [f0,hH0] using (original_prefix_geometry t).1
  have gM0 : f0.targetLeft.length=0 := by
    simpa [f0,hM0] using (original_prefix_geometry t).2
  have gH1 : f1.highLeft0.length=1 := by
    simpa [f1,hH1] using (original_prefix_geometry t1).1
  have gM1 : f1.targetLeft.length=0 := by
    simpa [f1,hM1] using (original_prefix_geometry t1).2
  have gH2 : f2.highLeft0.length=0 := by
    simpa [f2,hH2] using (original_prefix_geometry t2).1
  have gM2 : f2.targetLeft.length=1 := by
    simpa [f2,hM2] using (original_prefix_geometry t2).2
  have edge0 := h t.val t.isLt
  have edge1 := h t1.val t1.isLt
  have edge2 := h t2.val t2.isLt
  change Accept (rightFrame f0 (sixCarry rotation t.val) (sixDigit rotation t.val) u1)
    ([u0,u0]++R t) ([u1,u1]++R t1) at edge0
  change Accept (rightFrame f1 (sixCarry rotation t1.val) (sixDigit rotation t1.val) u2)
    ([u1,u1]++R t1) ([u2,u2]++R t2) at edge1
  change Accept (rightFrame f2 (sixCarry rotation t2.val) (sixDigit rotation t2.val) u3)
    ([u2,u2]++R t2) ([u3,u3]++R t3) at edge2
  rw [e0,e1,hc0,hd0,hc1,hd1] at edge0
  rw [e1,e2,hc1,hd1,hd2] at edge1
  rw [e2,e3,hd2,hb3,hd3] at edge2
  exact physical_spatial_odd_edge_obstruction f0 f1 f2
    ([u0,u0]++P0) ([u1,u1]++P1) ([u2,u2]++P2) ([u3,u3]++P3) T0 T1 T2 T3
    (2+j) (coeff (R t) j) (coeff (R t1) j) (coeff (R t2) j) (coeff (R t2) (j+1))
    (coeff (R t) (j+3)) (coeff (R t1) (j+3)) (coeff (R t2) (j+3))
    (coeff (R t3) (j+3)) (coeff (R t3) (j+1))
    (sixCarry rotation t.val) (sixCarry rotation t1.val) (sixCarry rotation t2.val)
    (sixDigit rotation t.val) (sixDigit rotation t1.val) (sixDigit rotation t2.val)
    u1 u2 u3
    (by simp [p0]; omega) (by simp [p1]; omega) (by simp [p2]; omega) (by simp [p3]; omega)
    (low t) (low t1) (low t2) hh0 hh1 hh2 gH0 gM0 gH1 gM1 gH2 gM2
    hb0 hb1 hb2
    (by simpa only [List.append_assoc] using edge0)
    (by simpa only [List.append_assoc] using edge1)
    (by simpa only [List.append_assoc] using edge2)

#print axioms right228_spatial_odd_exclusion
end N76RightSpatialFifthCoherence
