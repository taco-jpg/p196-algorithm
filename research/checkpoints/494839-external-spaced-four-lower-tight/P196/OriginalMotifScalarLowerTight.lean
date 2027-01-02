import P196.OriginalMotifLowerTightCalendar
import P196.OriginalMotifSaturatedAlternation
import P196.OriginalMotifScalarSpacedFourReturn

/-! SOURCE_ONLY_UNCOMPILED. The opposite width-budget endpoint
p=4G is forced into the already-developed arbitrary-period FFFG
physical obstruction. This composes the lower-potential tight
calendar with the existing finite-return periodic extension; no
new spatial graph is computed. Both pending source suppliers must
be qualified before this consumer. -/
namespace P196.OriginalMotifScalarLowerTight
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.Saturation P196.Agent4.WholeWord
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarFiniteReturn
open P196.OriginalMotifSaturatedAlternation
open P196.OriginalMotifLowerTightCalendar
open P196.OriginalMotifScalarSpacedFourReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem middleGe (g : Nat → Nat) (L t : Nat) :
    L≤grownMiddle g L t := by
  induction t with
  | zero => exact Nat.le_refl L
  | succ t ih => simp only [grownMiddle]; omega

/-- A lower-saturated finite legal cap return has a four-phase
calendar. The growth clock uses the same packed original word;
the original cap endpoint seam, not equality of carry streams at
different widths, supplies the closed prefix. -/
theorem scalar_legal_lower_tight_calendar
    (S p : Nat) (x y d g : Nat → Nat) (hS : 0<S) (hp : 0<p)
    (h : ∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x (i+1)) (y (i+1)) (d (i+1)) (g i))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0)
    (ht : p=4*(grownMiddle g 3 p-3)) :
    ∃ o, o<4 ∧ p%4=0 ∧ ∀ i, i<p →
      g i=(if (o+i)%4=3 then 1 else 0) := by
  let X := fun t => x (t%p)
  let Y := fun t => y (t%p)
  let D := fun t => d (t%p)
  let G := fun t => g (t%p)
  have he : ∀ t, LegalScalarBoundary S (X t) (Y t) (D t)
      (X (t+1)) (Y (t+1)) (D (t+1)) (G t) :=
    scalar_legal_finite_return_periodic S p x y d g hp h hx hy hd
  let W := S+3+S
  let q := columnSum (scalarPackedDigits S 3 (X 0) (Y 0) (D 0)) W
  obtain ⟨ha,hw,hg,hret⟩ := scalar_legal_prefix_overflow
    S 3 X Y D G hS (Nat.le_refl 3) he
  have hx' : X p=X 0 := by simp [X]
  have hy' : Y p=Y 0 := by simp [Y]
  have hd' : D p=D 0 := by simp [D]
  have hc := hret p hx' hy' hd'
  have hm := grownMiddle_periodic_prefix g 3 p p (Nat.le_refl p)
  have hW : 4*(iterPairs q W p).1=4*W+p := by
    change 4*(iterPairs q W p).1=4*W+p
    rw [hw p]
    change 4*(S+grownMiddle G 3 p+S)=4*W+p
    rw [show grownMiddle G 3 p=grownMiddle g 3 p from hm]
    have hge := middleGe g 3 p
    dsimp only [W]
    omega
  obtain ⟨o,ho,hp4,hcal⟩ := lower_tight_actual_calendar
    q W p hp ha (by dsimp [W]; omega) hc hW
  refine ⟨o,ho,hp4,?_⟩
  intro i hi
  have hgi := (hcal i hi).2
  rw [hg i] at hgi
  simpa only [G,Nat.mod_eq_of_lt hi] using hgi

/-- No positive finite legal cap return can attain the opposite
width-budget endpoint p=4G. Rotate the exact finite return rather
than replacing it by a shorter cycle. The spatial theorem retains
arbitrary S and an arbitrary positive number of FFFG blocks. -/
theorem scalar_legal_lower_tight_return_impossible
    (S p : Nat) (x y d g : Nat → Nat) (hS : 0<S) (hp : 0<p)
    (h : ∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x (i+1)) (y (i+1)) (d (i+1)) (g i))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0)
    (ht : p=4*(grownMiddle g 3 p-3)) : False := by
  obtain ⟨o,ho,hp4,hcal⟩ := scalar_legal_lower_tight_calendar
    S p x y d g hS hp h hx hy hd ht
  let n := p/4
  have hn : 0<n := by dsimp [n]; omega
  have hpEq : p=4*n := by dsimp [n]; omega
  let shift := (4-o)%4
  have hsmod : (o+shift)%4=0 := by dsimp [shift]; omega
  let X := fun t => x ((shift+t)%p)
  let Y := fun t => y ((shift+t)%p)
  let D := fun t => d ((shift+t)%p)
  let G := fun t => g ((shift+t)%p)
  have he : ∀ t, LegalScalarBoundary S (X t) (Y t) (D t)
      (X (t+1)) (Y (t+1)) (D (t+1)) (G t) := by
    intro t
    have hh := scalar_legal_finite_return_periodic S p x y d g hp h hx hy hd
      (shift+t)
    simpa only [X,Y,D,G,Nat.add_assoc] using hh
  have hperiod : (shift+4*n)%p=(shift+0)%p := by
    rw [←hpEq,Nat.add_zero,Nat.add_mod]
    simp
  have hx' : X (4*n)=X 0 := by dsimp only [X]; rw [hperiod]
  have hy' : Y (4*n)=Y 0 := by dsimp only [Y]; rw [hperiod]
  have hd' : D (4*n)=D 0 := by dsimp only [D]; rw [hperiod]
  have hcal' : ∀ t, G t=(if t%4=3 then 1 else 0) := by
    intro t
    have hi := Nat.mod_lt (shift+t) hp
    have hgt := hcal ((shift+t)%p) hi
    have hm : (shift+t)%p%4=(shift+t)%4 :=
      Nat.mod_mod_of_dvd _ (show 4∣p from ⟨n,hpEq⟩)
    have hphase : (o+(shift+t)%p)%4=t%4 := by omega
    change g ((shift+t)%p)=(if t%4=3 then 1 else 0)
    rw [hgt,hphase]
  exact spaced_four_legal_return_impossible S n hS hn X Y D G he hcal' hx' hy' hd'

#print axioms scalar_legal_lower_tight_calendar
#print axioms scalar_legal_lower_tight_return_impossible
end P196.OriginalMotifScalarLowerTight
