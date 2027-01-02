
import P196.OriginalMotifScalarBoundaryLift
import P196.OriginalMotifWidthBudget

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary fixed-width legal scalar cap
return, without a motif certificate or an actual196 entry. Lift a
length-three middle, compare the SAME canonical packed digit witnesses
at the returned caps, then reuse qualified three-column saturation and
tight-width budget. No new carry graph or finite enumeration. -/
namespace P196.OriginalMotifScalarBoundaryReturnBudget
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifWidthBudget P196.Agent4.WholeWord
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem middle_ge (g : Nat → Nat) (L t : Nat) :
    L ≤ grownMiddle g L t := by
  induction t with
  | zero => exact Nat.le_refl L
  | succ t ih =>
    simp only [grownMiddle]
    omega

/-- The period of a supplied full legal cap return satisfies the exact
original width bounds. Saturation requires divisibility by eight.
There is no safety, primitive-motif, or actual196 hypothesis. -/
theorem scalar_legal_return_width_budget (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0) :
    let G := grownMiddle g 3 p-3
    2*G≤p ∧ p≤4*G ∧ (p=2*G → p%8=0) := by
  let M := grownMiddle g 3 p
  let L := S+3+S
  let W := S+M+S
  let n := scalarPacked S 3 (x 0) (y 0) (d 0)
  let a := scalarPackedDigits S 3 (x 0) (y 0) (d 0)
  let b := scalarPackedDigits S M (x 0) (y 0) (d 0)
  let q := columnSum a L
  have hm : 3≤M := middle_ge g 3 p
  have hL : 3≤L := by dsimp [L]; omega
  have h0 := h 0
  dsimp only [LegalScalarBoundary] at h0
  obtain ⟨hx0,hylo,hyhi,_,_,_,hd0,_,_,_,_,_⟩ := h0
  have hd9 : d 0≤9 := by omega
  have hc : Canonical n a L :=
    scalar_packed_canonical S 3 _ _ _ hS hx0 hylo hyhi hd9
  have hret : Lychrel196.orbit n p=scalarPacked S M (x 0) (y 0) (d 0) := by
    change Lychrel196.orbit (scalarPacked S 3 (x 0) (y 0) (d 0)) p=_
    rw [scalar_legal_path_orbit S 3 x y d g hS h p,hx,hy,hd]
  have hb : Canonical (Lychrel196.orbit n p) b W := by
    rw [hret]
    exact scalar_packed_canonical S M _ _ _ hS hx0 hylo hyhi hd9
  have ha : Admissible L q := NormalizationBridge.canonical_admissible n a L hc
  obtain ⟨e,he,hr⟩ := iterPairs_representation n a q L p hc (fun _ _ => rfl)
  have hW : (iterPairs q L p).1=W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hb)
  have hev : value e W=Lychrel196.orbit n p := by
    simpa only [hW] using he.2.2.2
  have heb : ∀ i, i<W → e i≤9 := by
    simpa only [hW] using he.2.1
  have heq := value_injective e b W heb hb.2.1 (hev.trans hb.2.2.2.symm)
  have hpoint : ∀ i, i<3 → (iterPairs q L p).2 i=q i := by
    intro i hi
    have hiW : i<W := by dsimp [W]; omega
    have hh := hr i (by omega)
    rw [hW] at hh
    rw [←hh]
    have hcol : columnSum e W i=columnSum b W i := by
      unfold columnSum reflected
      rw [heq i hiW,heq (W-1-i) (by omega)]
    rw [hcol]
    exact scalar_packed_outer_column S M 3 _ _ _ i hm (by decide) hi
  have hpre : prefix3 (iterPairs q L p).2=prefix3 q := by
    unfold prefix3
    rw [hpoint 0 (by decide),hpoint 1 (by decide),hpoint 2 (by decide)]
  have hbnd := actual_closed_prefix_width_tight_bounds q L p ha hL hpre
  rw [hW] at hbnd
  change 2*(M-3)≤p ∧ p≤4*(M-3) ∧ (p=2*(M-3) → p%8=0)
  have hdiff : W=L+(M-3) := by dsimp [W,L]; omega
  refine ⟨by omega,by omega,?_⟩
  intro hs
  apply actual_saturated_prefix_return q L p ha hL hpre
  rw [hW]
  omega

/-- In particular two-clock legal cap returns cannot exist, and a
six-clock return has exactly two growth clocks. -/
theorem scalar_legal_short_return_budget (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0) :
    p≠2 ∧ (p=4 → grownMiddle g 3 p=4) ∧
      (p=6 → grownMiddle g 3 p=5) := by
  have hb := scalar_legal_return_width_budget S p x y d g hS h hx hy hd
  dsimp only at hb
  obtain ⟨hlo,hhi,hsat⟩ := hb
  have hm := middle_ge g 3 p
  refine ⟨?_,?_,?_⟩
  · intro hp
    have hs : p=2*(grownMiddle g 3 p-3) := by omega
    have h8 := hsat hs
    omega
  · intro hp
    by_cases hs : p=2*(grownMiddle g 3 p-3)
    · have h8 := hsat hs
      omega
    · omega
  · intro hp
    by_cases hs : p=2*(grownMiddle g 3 p-3)
    · have h8 := hsat hs
      omega
    · omega

#print axioms scalar_legal_return_width_budget
#print axioms scalar_legal_short_return_budget
end P196.OriginalMotifScalarBoundaryReturnBudget
