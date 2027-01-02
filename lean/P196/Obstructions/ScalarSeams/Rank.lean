import P196.Dynamics.CommonFutures.AdjacentWidths.BlockAlias

/-! Exact scalar descending-seam complement map, its nine-clock
rank-gain cycle, and the minimal Δ ≤ 4 obstruction with true outer
carry/head transitions. The scalar map is conditional on the separate
whole-row mask adapter; it is not an existence proof. -/
namespace Fusion196.ScalarSeamRank
open DecimalDigits
open Fusion196.AdjacentBlockAlias
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def absDiff (a b : Nat) : Nat := (a-b)+(b-a)
def padRev (a d : Nat) : Nat := value (reflected (blk a) d) d
def phi (a d : Nat) : Nat := absDiff (a + padRev (a-1) d) (10^d)

/-- A literal padded digit witness for the scalar map. Unlike ordinary
reversal it includes the prescribed leading-zero padding. -/
def ScalarStep (w k w' : Nat) : Prop :=
  ∃ x : Nat → Nat, (∀ i, i<k → x i≤9) ∧
    value x k = w-1 ∧
    w' = absDiff (w+value (reflected x k) k) (10^k)

theorem scalarStep_unique {w k a b : Nat}
    (ha : ScalarStep w k a) (hb : ScalarStep w k b) : a=b := by
  obtain ⟨x,hx,hv,he⟩ := ha
  obtain ⟨y,hy,hw,hf⟩ := hb
  have hxy := value_injective x y k hx hy (hv.trans hw.symm)
  have hr : value (reflected x k) k = value (reflected y k) k := by
    apply value_congr
    intro i hi
    exact hxy _ (by omega)
  rw [he,hf,hr]

theorem absDiff_mul (m a b : Nat) :
    absDiff (m*a) (m*b)=m*absDiff a b := by
  simp [absDiff, Nat.mul_sub_left_distrib, Nat.mul_add]

/-- True padded reflection of the word 0^b | (A-1)_Δ | 9^b.
This exactly discharges the scalar rank algebra for every b, not a
finite test or unpadded reversal. -/
theorem scaled_step (a d b : Nat) (ha : 0<a)
    (hv : value (blk (a-1)) d=a-1) :
    ScalarStep (10^b*a) (b+(d+b)) (10^b*phi a d) := by
  let x := cat nineD b (cat (blk (a-1)) d zeroD)
  have hx : ∀ i, i<b+(d+b) → x i≤9 := by
    unfold x
    exact catBound (by simp [nineD]) (catBound (blkBound _ _) (by simp [zeroD]))
  have hV : value x (b+(d+b)) = value nineD b + 10^b*(a-1) := by
    simp [x,valCat,hv,zeroVal]
  have hn := nineVal b
  have hp : 0<10^b := Nat.pow_pos (by decide)
  have hm : 10^b*(a-1)+10^b=10^b*a := by
    calc
      _ = 10^b*((a-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤a)]
  have hV' : value x (b+(d+b))=10^b*a-1 := by
    omega
  have hR : value (reflected x (b+(d+b))) (b+(d+b)) =
      10^b*padRev (a-1) d + 10^(d+b)*value nineD b := by
    have h9 : value (reflected nineD b) b = value nineD b := by
      have h := nineRev b
      omega
    simp [x,revValCat,zeroRev,padRev,h9]
  -- nineD is pointwise constant, so its reflection has the same value.
  have hN : 10^(d+b)*value nineD b+10^(d+b)=10^(b+(d+b)) := by
    calc
      _ = 10^(d+b)*(value nineD b+1) := by simp [Nat.mul_add]
      _ = _ := by rw [hn,←Nat.pow_add]; congr 1 <;> omega
  have hP : 10^(d+b)=10^b*10^d := by
    rw [Nat.pow_add,Nat.mul_comm]
  have hS : 10^b*(a+padRev (a-1) d) =
      10^b*a+10^b*padRev (a-1) d := by simp [Nat.mul_add]
  refine ⟨x,hx,hV',?_⟩
  rw [phi,← absDiff_mul,hR]
  unfold absDiff
  omega

/-- One exact scalar cycle, including the rank gain. The full
physical-head grammar below excludes this calendar. -/
theorem nine_coefficients :
    phi 5885 4=770 ∧ phi 77 3=253 ∧ phi 253 3=495 ∧
    phi 495 3=11 ∧ phi 11 3=979 ∧ phi 979 4=231 ∧
    phi 231 4=9449 ∧ phi 9449 4=7898 ∧ phi 7898 4=5885 := by decide

theorem cycle_scalars (b : Nat) :
    ScalarStep (10^b*5885) (2*b+4) (10^(b+1)*77) ∧
    ScalarStep (10^(b+1)*77) (2*b+5) (10^(b+1)*253) ∧
    ScalarStep (10^(b+1)*253) (2*b+5) (10^(b+1)*495) ∧
    ScalarStep (10^(b+1)*495) (2*b+5) (10^(b+1)*11) ∧
    ScalarStep (10^(b+1)*11) (2*b+5) (10^(b+1)*979) ∧
    ScalarStep (10^(b+1)*979) (2*b+6) (10^(b+1)*231) ∧
    ScalarStep (10^(b+1)*231) (2*b+6) (10^(b+1)*9449) ∧
    ScalarStep (10^(b+1)*9449) (2*b+6) (10^(b+1)*7898) ∧
    ScalarStep (10^(b+1)*7898) (2*b+6) (10^(b+1)*5885) := by
  have e0 : b+(4+b)=2*b+4 := by omega
  have e1 : (b+1)+(3+(b+1))=2*b+5 := by omega
  have e2 : (b+1)+(4+(b+1))=2*b+6 := by omega
  have h0 := scaled_step 5885 4 b (by decide) (by decide)
  rw [e0, nine_coefficients.1] at h0
  have h0' : 10^b*770=10^(b+1)*77 := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [h0'] at h0
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := scaled_step 77 3 (b+1) (by decide) (by decide)
    rw [e1,nine_coefficients.2.1] at h
    exact h
  · have h := scaled_step 253 3 (b+1) (by decide) (by decide)
    rw [e1,nine_coefficients.2.2.1] at h
    exact h
  · have h := scaled_step 495 3 (b+1) (by decide) (by decide)
    rw [e1,nine_coefficients.2.2.2.1] at h
    exact h
  · have h := scaled_step 11 3 (b+1) (by decide) (by decide)
    rw [e1,nine_coefficients.2.2.2.2.1] at h
    exact h
  · have h := scaled_step 979 4 (b+1) (by decide) (by decide)
    rw [e2,nine_coefficients.2.2.2.2.2.1] at h
    exact h
  · have h := scaled_step 231 4 (b+1) (by decide) (by decide)
    rw [e2,nine_coefficients.2.2.2.2.2.2.1] at h
    exact h
  · have h := scaled_step 9449 4 (b+1) (by decide) (by decide)
    rw [e2,nine_coefficients.2.2.2.2.2.2.2.1] at h
    exact h
  · have h := scaled_step 7898 4 (b+1) (by decide) (by decide)
    rw [e2,nine_coefficients.2.2.2.2.2.2.2.2] at h
    exact h

/-- Necessary original first-column transitions: F with h≤9,
G with h≥9. The incoming mirror carry at F is 0 or 1. -/
def heads (h g : Nat) : List Nat :=
  if g=0 then
    if h<9 then [2*h,2*h+1]
    else if h=9 then [18] else []
  else if h<9 then [] else if h=9 then [10] else [h-9]

abbrev Key := Nat × Nat × Nat

def decGain (w : Nat) : Nat :=
  if w%1000=0 then 3 else if w%100=0 then 2 else if w%10=0 then 1 else 0

/-- Finite exact normalized scalar recurrence on Δ=2,3,4.
The separate physical adapters imply this necessary graph; this graph
does not assert their converse or classify other scalar architectures. -/
def next (s : Key) : List Key :=
  let (a,d,h) := s
  let w := phi a d
  let e := decGain w
  let aa := w/10^e
  if w=0 then [] else
    [0,1].flatMap fun g =>
      let dd := d+g-2*e
      if 2≤dd ∧ dd≤4 ∧ aa≤10^dd then
        (heads h g).map fun hh => (aa,dd,hh)
      else []

def roots : List Key :=
  [11,33,55,77,99].flatMap fun a =>
    [2,3].flatMap fun d => (List.range 18).map fun h => (a,d,h+1)

def frontier : Nat → List Key
  | 0 => roots
  | k+1 => (frontier k).flatMap next

theorem frontier_counts :
    (List.range 14).map (fun i => (frontier i).length) =
      [180,243,386,533,684,821,881,811,665,423,224,82,21,0] := by decide

theorem frontier13_empty : frontier 13=[] := by decide

theorem no13 (s : Nat → Key) (hr : s 0 ∈ roots)
    (hs : ∀ i, i<13 → s (i+1) ∈ next (s i)) : False := by
  have hm : ∀ j, j≤13 → s j ∈ frontier j := by
    intro j
    induction j with
    | zero => intro _; exact hr
    | succ j ih =>
      intro hj
      rw [frontier]
      exact List.mem_flatMap.mpr ⟨s j,ih (by omega),hs j (by omega)⟩
  have h := hm 13 (by decide)
  rw [frontier13_empty] at h
  exact List.not_mem_nil h

#print axioms scalarStep_unique
#print axioms scaled_step
#print axioms nine_coefficients
#print axioms cycle_scalars
#print axioms frontier13_empty
#print axioms no13
end Fusion196.ScalarSeamRank
