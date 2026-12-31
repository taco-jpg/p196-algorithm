import CompactTwelveSixPredecessor
import CompactRootCapFramework
import CompactCapRotation

/-! Finite original paths out of the 12/6 stock.
The supplied path is shortened without changing any profile or column.
This does not add a constructor to the separate six-Core framework. -/
namespace Rec0Rotation.CompactTwelveSixCapObstruction
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactTwelveSixPredecessor
open Rec0Rotation.CompactCapRotation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem initial_delay_ne_donor (p : Time80 → Port)
    (hp : (p 0).delay≤3) :
    liftEighty p≠zeroDonorProfile := by
  intro he
  have h0 := congrArg Port.delay (congrFun he (0 : Time))
  change (p (0 : Time80)).delay=(donorPort 0 0).delay at h0
  rw [rootBridgeBoundaryPortZero] at h0
  change (p (0 : Time80)).delay=8 at h0
  omega

private theorem stock_ne_donor :
    liftEighty stockProfile≠zeroDonorProfile := by
  apply initial_delay_ne_donor
  exact Nat.le_refl 3

private theorem incoming_ne_donor (e v : Block → Bit) :
    liftEighty (incomingProfile e v)≠zeroDonorProfile := by
  apply initial_delay_ne_donor
  change 2+(e (0 : Block)).val≤3
  have hb := (e (0 : Block)).isLt
  omega

/-- Every finite SAME outward path from the 12/6 stock misses the original
zero-cut donor. Lengths zero and one retain their separate boundary cases. -/
theorem no_finite_twelve_six_to_donor_path (n : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hstart : P 0=stockProfile) (hpath : Path n P X) :
    liftEighty (P n)≠zeroDonorProfile := by
  induction n generalizing P X with
  | zero =>
    simpa only [hstart] using stock_ne_donor
  | succ n ih =>
    have hin :
        Link (liftEighty (P 1)) (liftEighty (X 0)) (liftEighty stockProfile) := by
      simpa only [hstart] using hpath 0 (by omega)
    by_cases hn : n=0
    · subst n
      obtain ⟨_,e,v,hp⟩ :=
        (twelve_six_predecessor_eighty_iff (P 1) (X 0)).mp hin
      simpa only [hp] using incoming_ne_donor e v
    · have hnext :
          Link (liftEighty (P 2)) (liftEighty (X 1)) (liftEighty (P 1)) :=
        hpath 1 (by omega)
      have hfirst := (twelve_six_two_column_return
        (P 1) (P 2) (X 0) (X 1) hin hnext).1
      have hshift : Path n (fun i => P (1+i)) (fun i => X (1+i)) := by
        intro i hi
        simpa only [Nat.add_assoc] using hpath (1+i) (by omega)
      have hout := ih (fun i => P (1+i)) (fun i => X (1+i))
        (by simpa only [Nat.add_zero] using hfirst) hshift
      simpa only [Nat.add_comm 1 n] using hout

private theorem rotate80_stock (r : Nat) (hr : r%4=0) :
    rotate80 r stockProfile=stockProfile := by
  funext i
  have hp : ((i.val+r)%80)%4=i.val%4 := by omega
  simp only [rotate80,stockProfile,hp]

/-- Complementary original cut rotation preserves the 12/6 stock.
The same supplied path therefore misses every original cut donor. -/
theorem no_finite_twelve_six_to_cut_donor_path (u : Fin 20) (n : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hstart : P 0=stockProfile) (hpath : Path n P X) :
    liftEighty (P n)≠liftEighty (fun t : Time80 => donorPort u.val t.val) := by
  let r := (80-CompactCutRotation.cutShift u)%80
  let Q := fun i => rotate80 r (P i)
  let Y := fun i => rotate80 r (X i)
  have hr : r%4=0 := inverse_cut_phase u
  have hstart' : Q 0=stockProfile := by
    dsimp only [Q]
    rw [hstart]
    exact rotate80_stock r hr
  have hpath' : Path n Q Y := by
    intro i hi
    exact rotate80_link r hr (P (i+1)) (P i) (X i) (hpath i hi)
  have hne := no_finite_twelve_six_to_donor_path n Q Y hstart' hpath'
  intro he
  have hend : P n=(fun t : Time80 => donorPort u.val t.val) := by
    funext t
    have ht : t.val<240 := by have := t.isLt; omega
    have hm := Nat.mod_eq_of_lt t.isLt
    have he' := congrFun he (⟨t.val,ht⟩ : Time)
    simpa only [liftEighty,hm] using he'
  apply hne
  dsimp only [Q]
  rw [hend]
  exact rotate80_donor_inverse u

#print axioms no_finite_twelve_six_to_donor_path
#print axioms no_finite_twelve_six_to_cut_donor_path
end Rec0Rotation.CompactTwelveSixCapObstruction
