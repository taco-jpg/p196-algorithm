import P196.OriginalMotifScalarFourPhysical
import P196.OriginalMotifScalarBoundaryReturnBudget

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary-width legal four-clock cap
returns are impossible. First arrange the sole growth as the final
clock; then lift seven middle digits and use the actual six-column
carry obstruction. No fixed-S search or safety premise. -/
namespace P196.OriginalMotifScalarFourClock
open DecimalDigits
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryReturnBudget
open P196.OriginalMotifScalarFourPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- If the four-clock return has its unique growth last, the original
packed representation supplies a forbidden six-column trace. -/
theorem scalar_four_growth_last_impossible
    (S : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0)
    (hg0 : g 0=0) (hg1 : g 1=0) (hg2 : g 2=0) (hg3 : g 3=1) :
    False := by
  let M : Nat → Nat := fun t => if t=4 then 8 else 7
  let n : Nat → Nat := fun t => scalarPacked S (M t) (x t) (y t) (d t)
  let e : Nat → Nat → Nat :=
    fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let W := S+7+S
  have hcan : ∀ t, Canonical (n t) (e t) (S+M t+S) := by
    intro t
    have ht := h t
    dsimp only [LegalScalarBoundary] at ht
    obtain ⟨ha,hylo,hyhi,_,_,_,hd0,_,_,_,_,_⟩ := ht
    exact scalar_packed_canonical S (M t) _ _ _ hS ha hylo hyhi (by omega)
  have hM : ∀ t, t<4 → M t+g t=M (t+1) := by
    intro t ht
    have hc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hc with h0|h1|h2|h3
    · simp [M,h0,hg0]
    · simp [M,h1,hg1]
    · simp [M,h2,hg2]
    · simp [M,h3,hg3]
  have hstep : ∀ t, t<4 → n (t+1)=Lychrel196.step (n t) := by
    intro t ht
    change scalarPacked S (M (t+1)) (x (t+1)) (y (t+1)) (d (t+1))=
      Lychrel196.step (scalarPacked S (M t) (x t) (y t) (d t))
    rw [scalar_packed_step S (M t) _ _ _ _ _ _ _ hS (h t),hM t ht]
  have hflat : ∀ t, t<4 → Canonical (n t) (e t) W := by
    intro t ht
    simpa only [W,M,if_neg (show t≠4 by omega)] using hcan t
  have hlast : Canonical (n 4) (e 4) (W+1) := by
    have heq : S+M 4+S=W+1 := by
      simp only [M,if_true,W]
      omega
    rw [←heq]
    exact hcan 4
  apply original_four_growth_last_no_outer_return n e W (by dsimp [W]; omega)
    hflat hlast hstep
  intro i hi
  have hret := packed_outer_digits_return S 7 8 (x 0) (y 0) (d 0) i
    (by decide) (by decide) hi
  have hW : W-i=S+8+S-1-i := by dsimp [W]; omega
  change scalarPackedDigits S (M 4) (x 4) (y 4) (d 4) i =
      scalarPackedDigits S (M 0) (x 0) (y 0) (d 0) i ∧
    scalarPackedDigits S (M 4) (x 4) (y 4) (d 4) (W-i) =
      scalarPackedDigits S (M 0) (x 0) (y 0) (d 0) (W-1-i)
  have hM4 : M 4=8 := rfl
  have hM0 : M 0=7 := rfl
  rw [hM4,hM0,hx,hy,hd,hW]
  exact hret

/-- Repeat the four supplied cap edges, then rotate them without
changing any exact cap equality or discarded high digit. -/
private theorem shift_legal
    (S j : Nat) (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0) :
    ∀ t, LegalScalarBoundary S (x ((t+j)%4)) (y ((t+j)%4))
      (d ((t+j)%4)) (x (((t+1)+j)%4)) (y (((t+1)+j)%4))
      (d (((t+1)+j)%4)) (g ((t+j)%4)) := by
  intro t
  have ha := h ((t+j)%4)
  by_cases ht : (t+j)%4=3
  · have hb : ((t+1)+j)%4=0 := by omega
    rw [ht,hb]
    rw [ht] at ha
    simpa only [show (3:Nat)+1=4 by decide,hx,hy,hd] using ha
  · have hb : ((t+1)+j)%4=(t+j)%4+1 := by omega
    rw [hb]
    exact ha

private theorem shifted_impossible
    (S j : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0)
    (h0 : g ((0+j)%4)=0) (h1 : g ((1+j)%4)=0)
    (h2 : g ((2+j)%4)=0) (h3 : g ((3+j)%4)=1) :
    False := by
  have hj : (4+j)%4=(0+j)%4 := by omega
  exact scalar_four_growth_last_impossible S
    (fun t => x ((t+j)%4)) (fun t => y ((t+j)%4))
    (fun t => d ((t+j)%4)) (fun t => g ((t+j)%4))
    hS (shift_legal S j x y d g h hx hy hd)
    (congrArg x hj) (congrArg y hj) (congrArg d hj)
    h0 h1 h2 h3

/-- No exact legal scalar cap return of four clocks exists at any
positive cap width. The original width budget gives one growth,
and the new physical obstruction handles all four rotations. -/
theorem scalar_legal_four_return_impossible
    (S : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0) :
    False := by
  have hb := (scalar_legal_short_return_budget S 4 x y d g
    hS h hx hy hd).2.1 rfl
  have hsum : g 0+g 1+g 2+g 3=1 := by
    simp only [grownMiddle] at hb
    omega
  have hc :
      (g 0=1 ∧ g 1=0 ∧ g 2=0 ∧ g 3=0) ∨
      (g 0=0 ∧ g 1=1 ∧ g 2=0 ∧ g 3=0) ∨
      (g 0=0 ∧ g 1=0 ∧ g 2=1 ∧ g 3=0) ∨
      (g 0=0 ∧ g 1=0 ∧ g 2=0 ∧ g 3=1) := by omega
  rcases hc with h0|h1|h2|h3
  · exact shifted_impossible S 1 x y d g hS h hx hy hd
      h0.2.1 h0.2.2.1 h0.2.2.2 h0.1
  · exact shifted_impossible S 2 x y d g hS h hx hy hd
      h1.2.2.1 h1.2.2.2 h1.1 h1.2.1
  · exact shifted_impossible S 3 x y d g hS h hx hy hd
      h2.2.2.2 h2.1 h2.2.1 h2.2.2.1
  · exact scalar_four_growth_last_impossible S x y d g hS h hx hy hd
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2

#print axioms scalar_four_growth_last_impossible
#print axioms scalar_legal_four_return_impossible
end P196.OriginalMotifScalarFourClock
