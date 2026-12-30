import P196.Boundaries.V3Junctions.RefillSources.FixedBarrier

/-! A local source-compatibility check for moving the neutral/cap boundary.
The forbidden factor is proved from actual two-sided normalization. No
output-language census, closed seam, or global variable-trim exclusion is
asserted. The existing exact refill predecessor is imported unchanged. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def shifted (R : List Nat) (e c z : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 R e).1
    (z :: (norm 10 R.reverse c).1.reverse)

private theorem shifted_cons (x : Nat) (R : List Nat) (e c z : Nat) :
    shifted (x::R) e c z = ((x+e)%10+z) ::
      shifted R ((x+e)/10) c ((x+(norm 10 R.reverse c).2)%10) := by
  simp [shifted,norm_cons,norm_append]

private theorem three_columns (x y e d p l : Nat)
    (hx : x≤18) (hy : y≤18) (he : e≤1) (hd : d≤1)
    (h0 : (x+e)%10+p=0)
    (h1 : (y+(x+e)/10)%10+(x+(y+d)/10)%10=14)
    (h2 : l+(y+d)%10=1) : False := by
  have hx0 : (x+e)%10=0 := by omega
  have hcase : (x=0 ∧ e=0) ∨ (x=9 ∧ e=1) ∨ (x=10 ∧ e=0) := by omega
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · omega
  · have hq : (y+d)/10≤1 := by omega
    have hq0 : (y+d)/10=0 := by omega
    have hy4 : y=4 := by omega
    subst y
    omega
  · omega

private theorem shifted_no_head (R T : List Nat) (e c z : Nat)
    (hR : ∀ v ∈ R, v≤18) (he : e≤1) (hc : c≤1) :
    shifted R e c z ≠ 0::14::1::T := by
  intro h
  rcases R with _ | ⟨x,R⟩
  · simp [shifted] at h
  rcases R with _ | ⟨y,R⟩
  · simp [shifted,norm_cons] at h
  rcases R with _ | ⟨w,R⟩
  · simp [shifted,norm_cons] at h
  have hx := hR x (by simp)
  have hy := hR y (by simp)
  have htail : ∀ v ∈ w::R, v≤18 := by
    intro v hv
    exact hR v (by simp [hv])
  let d := (norm 10 (w::R).reverse c).2
  have hd : d≤1 := norm_carry_le_one 10 (by decide) (w::R).reverse c
    (by intro v hv; exact htail v (List.mem_reverse.mp hv)) hc
  have h0 : (x+e)%10+z=0 := by
    simpa [shifted,norm_cons] using congrArg (fun L : List Nat => L.getD 0 0) h
  have h1 : (y+(x+e)/10)%10+(x+(y+d)/10)%10=14 := by
    simpa [shifted,norm_cons,norm_append,d] using
      congrArg (fun L : List Nat => L.getD 1 0) h
  have h2 : (w+(y+(x+e)/10)/10)%10+(y+d)%10=1 := by
    simpa [shifted,norm_cons,norm_append,d] using
      congrArg (fun L : List Nat => L.getD 2 0) h
  exact three_columns x y e d z _ hx hy he hd h0 h1 h2

private theorem shifted_no_factor (P R T : List Nat) (e c z : Nat)
    (hR : ∀ v ∈ R, v≤18) (he : e≤1) (hc : c≤1) :
    shifted R e c z ≠ P ++ (0::14::1::T) := by
  induction P generalizing R e z with
  | nil => exact shifted_no_head R T e c z hR he hc
  | cons p P ih =>
    intro h
    cases R with
    | nil => simp [shifted] at h
    | cons x R =>
      have hx := hR x (by simp)
      have hRt : ∀ v ∈ R, v≤18 := by
        intro v hv
        exact hR v (by simp [hv])
      rw [shifted_cons] at h
      have htail := (List.cons.inj h).2
      exact ih R ((x+e)/10) ((x+(norm 10 R.reverse c).2)%10)
        hRt (by omega) htail

private theorem even_cap_shifted (t : Nat) (R : List Nat) (ht : t%2=0) :
    capNext t R=shifted R (capIn t R) (rightCarry t) (9*(1-highCarry t R)) := by
  simpa only [shifted] using even_cap_whole t R ht

/-- The interior three-column factor cannot occur anywhere in an even
opposed-cap image. In particular, moving its boundary across leading nines
does not remove this local source obstruction. -/
theorem even_cap_no_zero_fourteen_one (t : Nat) (R P T : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18) :
    capNext t R ≠ P ++ (0::14::1::T) := by
  rw [even_cap_shifted t R ht]
  exact shifted_no_factor P R T _ _ _ hR
    (actual_opposed_inlet t R hR).2.1 (rightCarry_le t)

/-- The already classified odd-phase refill producer cannot be obtained by
merely stripping any leading neutral run from an even cap image. No width
or small-head hypothesis on the source is used. -/
theorem even_cap_no_neutral_refill_predecessor (t q r : Nat) (R : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18) :
    capNext t R ≠ List.replicate q 9 ++ refillPredecessor r := by
  have h := even_cap_no_zero_fourteen_one t R (List.replicate q 9 ++ [r])
    [0,12,4,15,6] ht hR
  rw [List.append_assoc] at h
  exact h

#print axioms even_cap_no_zero_fourteen_one
#print axioms even_cap_no_neutral_refill_predecessor
end V3RefillSources
