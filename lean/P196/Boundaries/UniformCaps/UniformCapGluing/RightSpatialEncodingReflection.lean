import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthApplication
import P196.Boundaries.UniformCaps.UniformCapGluing.InteriorEncodingReflection

/-! Exact Boolean clauses for the checked original228 spatial obstruction.
The coefficient index is the free-cap index used by SpatialOddTrace. -/
namespace N76RightSpatialEncoding
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76RightInteriorCoherence N76RightSpatialFifthCoherence
open P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def spatialStarts : List Nat :=
  [5,13,35,43,51,73,81,89,111,119,127,149,157,165,187,195,203,225]

instance (t : Fin 228) : Decidable (SpatialClock t) := by
  unfold SpatialClock
  infer_instance

theorem spatial_clock_exact : ∀ t : Fin 228,
    SpatialClock t ↔ t.val∈spatialStarts := by
  decide +kernel

def ge10Cube (b : Nat) (i : Fin 3) : Bool :=
  match i.val with
  | 0 => b.testBit 4
  | 1 => b.testBit 3 && b.testBit 2
  | _ => b.testBit 3 && b.testBit 1

def le8Cube (b : Nat) (i : Fin 2) : Bool :=
  match i.val with
  | 0 => !(b.testBit 4) && !(b.testBit 3)
  | _ => !(b.testBit 4) && b.testBit 3 && !(b.testBit 2) &&
      !(b.testBit 1) && !(b.testBit 0)

theorem ge10_cube_union_iff : ∀ b : Fin 32,
    (∃ i : Fin 3, ge10Cube b.val i=true) ↔ 10≤b.val := by
  have checked : ∀ b : Fin 32,
      (ge10Cube b.val 0=true ∨ ge10Cube b.val 1=true ∨
        ge10Cube b.val 2=true) ↔ 10≤b.val := by
    decide +kernel
  intro b
  rw [Fin.exists_fin_succ,Fin.exists_fin_two]
  exact checked b

theorem le8_cube_union_iff : ∀ b : Fin 32,
    (∃ i : Fin 2, le8Cube b.val i=true) ↔ b.val≤8 := by
  have checked : ∀ b : Fin 32,
      (le8Cube b.val 0=true ∨ le8Cube b.val 1=true) ↔ b.val≤8 := by
    decide +kernel
  intro b
  rw [Fin.exists_fin_two]
  exact checked b

/-- One conjunction forbidden by the actual spatial exclusion. Each
five-bit equality uses the already checked finite equality reflection. -/
def spatialForbiddenCube
    (b0 c0 d0 b1 c1 d1 b2 c2 d2 b3 d3 : Nat)
    (x : Fin 9) (i0 i1 : Fin 3) (i2 : Fin 2) : Bool :=
  ge10Cube b0 i0 && ge10Cube b1 i1 && le8Cube b2 i2 &&
  eqFiveBits c0 9 && eqFiveBits d0 9 &&
  eqFiveBits c1 9 && eqFiveBits d1 9 && eqFiveBits d2 9 &&
  eqFiveBits c2 x.val && eqFiveBits b3 (2*x.val+1) && eqFiveBits d3 0

def spatialClause
    (b0 c0 d0 b1 c1 d1 b2 c2 d2 b3 d3 : Nat)
    (x : Fin 9) (i0 i1 : Fin 3) (i2 : Fin 2) : Bool :=
  !(spatialForbiddenCube b0 c0 d0 b1 c1 d1 b2 c2 d2 b3 d3 x i0 i1 i2)

def capSpatialClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (x : Fin 9) (i0 i1 : Fin 3) (i2 : Fin 2) : Bool :=
  let t1 := nextPhase t
  let t2 := nextPhase t1
  let t3 := nextPhase t2
  spatialClause
    (coeff (R t) j) (coeff (R t) (j+1)) (coeff (R t) (j+2))
    (coeff (R t1) j) (coeff (R t1) (j+1)) (coeff (R t1) (j+2))
    (coeff (R t2) j) (coeff (R t2) (j+1)) (coeff (R t2) (j+2))
    (coeff (R t3) j) (coeff (R t3) (j+2)) x i0 i1 i2

private theorem actual_coefficient_le18 (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (k : Nat) : coeff (R t) k≤18 := by
  have hb : bounded (R t) := by
    intro a ha
    exact (h t.val t.isLt).1 a (List.mem_append_right _ ha)
  cases hd : (R t).drop k with
  | nil => simp only [coeff,hd,List.headD_nil]; omega
  | cons a T =>
    have ha : a∈(R t).drop k := by rw [hd]; simp
    have hh := hb a (List.mem_of_mem_drop ha)
    simpa only [coeff,hd,List.headD_cons] using hh

private theorem eqFiveBits_eq_of_bounds (a b : Nat) (ha : a≤18) (hb : b<32)
    (h : eqFiveBits a b=true) : a=b := by
  have he := eqFiveBits_exact (⟨a,by omega⟩ : Fin 32) (⟨b,hb⟩ : Fin 32)
  change eqFiveBits a b=decide (a=b) at he
  rw [he] at h
  exact of_decide_eq_true h

/-- All 9*3*3*2 Boolean clauses at each listed clock and each eligible
free-cap position follow from actual original228 acceptance. No additional
coefficient bound is a premise: every bound comes from the actual source
word. The four rows and the closing edge retain their original indices. -/
theorem right228_spatial_clause (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (j : Nat)
    (ht : t.val∈spatialStarts) (hw : ∀ p : Fin 228, j+4≤(R p).length)
    (x : Fin 9) (i0 i1 : Fin 3) (i2 : Fin 2) :
    capSpatialClause R t j x i0 i1 i2=true := by
  let t1 := nextPhase t
  let t2 := nextPhase t1
  let t3 := nextPhase t2
  have hb (s : Fin 228) (k : Nat) : coeff (R s) k≤18 :=
    actual_coefficient_le18 R rotation h s k
  have hx := x.isLt
  unfold capSpatialClause spatialClause
  dsimp only
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hbad
  simp only [spatialForbiddenCube,Bool.and_eq_true_iff,and_assoc] at hbad
  rcases hbad with ⟨hg0,hg1,hg2,hc0,hd0,hc1,hd1,hd2,hc2,hb3,hd3⟩
  have hg0' : 10≤coeff (R t) j :=
    (ge10_cube_union_iff ⟨coeff (R t) j,by have hh := hb t j; omega⟩).mp ⟨i0,hg0⟩
  have hg1' : 10≤coeff (R t1) j :=
    (ge10_cube_union_iff ⟨coeff (R t1) j,by have hh := hb t1 j; omega⟩).mp ⟨i1,hg1⟩
  have hg2' : coeff (R t2) j≤8 :=
    (le8_cube_union_iff ⟨coeff (R t2) j,by have hh := hb t2 j; omega⟩).mp ⟨i2,hg2⟩
  have hc0' := eqFiveBits_eq_of_bounds _ 9 (hb t (j+1)) (by decide) hc0
  have hd0' := eqFiveBits_eq_of_bounds _ 9 (hb t (j+2)) (by decide) hd0
  have hc1' := eqFiveBits_eq_of_bounds _ 9 (hb t1 (j+1)) (by decide) hc1
  have hd1' := eqFiveBits_eq_of_bounds _ 9 (hb t1 (j+2)) (by decide) hd1
  have hd2' := eqFiveBits_eq_of_bounds _ 9 (hb t2 (j+2)) (by decide) hd2
  have hc2' := eqFiveBits_eq_of_bounds _ x.val (hb t2 (j+1)) (by omega) hc2
  have hb3' := eqFiveBits_eq_of_bounds _ (2*x.val+1) (hb t3 j) (by omega) hb3
  have hd3' := eqFiveBits_eq_of_bounds _ 0 (hb t3 (j+2)) (by decide) hd3
  apply right228_spatial_odd_exclusion R rotation h t j
    ((spatial_clock_exact t).mpr ht) hw
  change 10≤coeff (R t) j ∧ coeff (R t) (j+1)=9 ∧ coeff (R t) (j+2)=9 ∧
    10≤coeff (R t1) j ∧ coeff (R t1) (j+1)=9 ∧ coeff (R t1) (j+2)=9 ∧
    coeff (R t2) j≤8 ∧ coeff (R t2) (j+2)=9 ∧
    coeff (R t3) j=2*coeff (R t2) (j+1)+1 ∧ coeff (R t3) (j+2)=0
  exact ⟨hg0',hc0',hd0',hg1',hc1',hd1',hg2',hd2',by rw [hc2']; exact hb3',hd3'⟩

#print axioms spatial_clock_exact
#print axioms ge10_cube_union_iff
#print axioms le8_cube_union_iff
#print axioms right228_spatial_clause
end N76RightSpatialEncoding
