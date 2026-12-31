import CompactRootZeroFifthLayer
import CompactRootZeroBranchIncoming
import CompactRootZeroOneObstruction

/-! Finite same-path outcomes for the A branch.
All incoming Links are hypotheses on the same supplied profiles/columns.
The h=1 exit is the existing B interface; the h=0 exit is an actual R_f. -/
namespace Rec0Rotation.CompactRootZeroFiniteOutcome
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootThirdLayer
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootZeroSecondLayer
open Rec0Rotation.CompactRootZeroThirdLayer
open Rec0Rotation.CompactRootZeroFourthLayer
open Rec0Rotation.CompactRootZeroFifthLayer
open Rec0Rotation.CompactRootZeroBranchIncoming
open Rec0Rotation.CompactRootZeroOneObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem continuable_zero_second (b : Block → Bit)
    (p q : Time80 → Port) (x y : Time80 → Nat)
    (hin : Link (liftEighty p) (liftEighty x)
      (liftEighty (secondProfile (fun _ => 0) b)))
    (hout : Link (liftEighty q) (liftEighty y) (liftEighty p)) :
    ∃ f : Block → Bit, b=(fun _ => 0) ∧
      p=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
      x=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn := by
  obtain ⟨c,hc,hd⟩ :=
    third_link_forces_branch_constancy (fun _ => 0) b p x hin
  have hc0 : c=0 := (hc 0).symm
  obtain ⟨d,hb⟩ := hd hc0
  have hd01 : d.val=0 ∨ d.val=1 := by have := d.isLt; omega
  rcases hd01 with hd0|hd1
  · have hd : d=0 := Fin.ext hd0
    have hb0 : b=(fun _ => 0) := by
      funext j
      exact (hb j).trans hd
    have h00 : Link (liftEighty p) (liftEighty x)
        (liftEighty (secondProfile (fun _ => 0) (fun _ => 0))) := by
      simpa only [hb0] using hin
    obtain ⟨f,hp,hx⟩ := (zero_branch_incoming_iff p x).mp h00
    exact ⟨f,hb0,hp,hx⟩
  · have hd : d=1 := Fin.ext hd1
    have hb1 : b=(fun _ => 1) := by
      funext j
      exact (hb j).trans hd
    have h01 : Link (liftEighty p) (liftEighty x)
        (liftEighty (secondProfile (fun _ => 0) (fun _ => 1))) := by
      simpa only [hb1] using hin
    exact False.elim ((zero_one_no_two_incoming_links q p y x h01) hout)

/-- Four actual further Links from the h=0 interface reach an actual
generalized-root profile. The fourth Link excludes the dead d=1 exit. -/
theorem zero_h0_four_link_return (v : Block → Bit)
    (p1 p2 p3 p4 : Time80 → Port)
    (x1 x2 x3 x4 : Time80 → Nat)
    (h1 : Link (liftEighty p1) (liftEighty x1)
      (liftEighty (zeroThirdProfile (fun _ => 0) v)))
    (h2 : Link (liftEighty p2) (liftEighty x2) (liftEighty p1))
    (h3 : Link (liftEighty p3) (liftEighty x3) (liftEighty p2))
    (h4 : Link (liftEighty p4) (liftEighty x4) (liftEighty p3)) :
    v=(fun _ => 1) ∧
    p1=zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1) ∧
    x1=zeroFourthColumn (fun _ => 1) ∧
    p2=secondProfile (fun _ => 0) (fun _ => 0) ∧
    x2=zeroMergeColumn ∧
    ∃ f : Block → Bit, p3=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
      x3=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn := by
  obtain ⟨l,a,hp1,hx1⟩ := (zero_fourth_zero_incoming_iff v p1 x1).mp h1
  have h2' : Link (liftEighty p2) (liftEighty x2)
      (liftEighty (zeroFourthProfile v l a)) := by
    simpa only [hp1] using h2
  obtain ⟨hw,b,hp2,hx2⟩ := (zero_fifth_incoming_iff v l a p2 x2).mp h2'
  have hv : v=(fun _ => 1) := funext (fun j => (hw j).1)
  have hl : l=(fun _ => 0) := funext (fun j => (hw j).2.1)
  have ha : a=(fun _ => 1) := funext (fun j => (hw j).2.2)
  have h3' : Link (liftEighty p3) (liftEighty x3)
      (liftEighty (secondProfile (fun _ => 0) b)) := by
    simpa only [hp2] using h3
  obtain ⟨f,hb,hp3,hx3⟩ := continuable_zero_second b p3 p4 x3 x4 h3' h4
  refine ⟨hv,?_,?_,?_,hx2,f,hp3,hx3⟩
  · simpa only [hv,hl,ha] using hp1
  · simpa only [hv] using hx1
  · simpa only [hb] using hp2

/-- Seven supplied original outward Links from branchZeroInner have
either the existing h=1 B interface at P3 or an actual R_f at P6.
Every displayed profile and column belongs to that same supplied path. -/
theorem zero_branch_seven_link_outcome
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hbase : P 0=branchZeroInner)
    (hpath : ∀ i, i<7 →
      Link (liftEighty (P (i+1))) (liftEighty (X i)) (liftEighty (P i))) :
    P 1=zeroOuterProfile (fun _ => 0) ∧ X 0=zeroOuterColumn ∧
    P 2=zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0) ∧
    X 1=zeroSecondColumn (fun _ => 0) (fun _ => 0) ∧
    ((∃ v : Block → Bit,
        P 3=Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v ∧
        X 2=zeroThirdColumn (fun _ => 1)) ∨
     (∃ f : Block → Bit,
        P 3=zeroThirdProfile (fun _ => 0) (fun _ => 1) ∧
        X 2=zeroThirdColumn (fun _ => 0) ∧
        P 4=zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1) ∧
        X 3=zeroFourthColumn (fun _ => 1) ∧
        P 5=secondProfile (fun _ => 0) (fun _ => 0) ∧
        X 4=zeroMergeColumn ∧
        P 6=Rec0Rotation.CompactVariableRoot.rootFamily f ∧
        X 5=Rec0Rotation.CompactRootZeroBranchReturn.returnColumn)) := by
  have g0 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty branchZeroInner) := by
    simpa only [hbase] using hpath 0 (by decide)
  obtain ⟨e,hp1,hx0⟩ := (branch_zero_incoming_iff (P 1) (X 0)).mp g0
  have g1 : Link (liftEighty (P 2)) (liftEighty (X 1))
      (liftEighty (zeroOuterProfile e)) := by
    simpa only [hp1] using hpath 1 (by decide)
  obtain ⟨a,b,hcomp,hp2,hx1⟩ := (zero_second_incoming_iff e (P 2) (X 1)).mp g1
  have g2 : Link (liftEighty (P 3)) (liftEighty (X 2))
      (liftEighty (zeroSecondProfile e a b)) := by
    simpa only [hp2] using hpath 2 (by decide)
  obtain ⟨hw,h,v,hp3,hx2⟩ :=
    (zero_third_incoming_iff e a b hcomp (P 3) (X 2)).mp g2
  have he : e=(fun _ => 0) := funext (fun j => (hw j).1)
  have ha : a=(fun _ => 1) := funext (fun j => (hw j).2.1)
  have hb : b=(fun _ => 0) := funext (fun j => (hw j).2.2)
  refine ⟨?_,hx0,?_,?_,?_⟩
  · simpa only [he] using hp1
  · simpa only [he,ha,hb] using hp2
  · simpa only [he,hb] using hx1
  · have g3 : Link (liftEighty (P 4)) (liftEighty (X 3))
        (liftEighty (zeroThirdProfile h v)) := by
      simpa only [hp3] using hpath 3 (by decide)
    have hc := zero_fourth_forces_constant_h h v (P 4) (X 3) g3
    have h01 : (h 0).val=0 ∨ (h 0).val=1 := by have := (h 0).isLt; omega
    rcases h01 with hh0|hh1
    · have h0 : h 0=0 := Fin.ext hh0
      have hh : h=(fun _ => 0) := funext (fun j => (hc j).trans h0)
      have g30 : Link (liftEighty (P 4)) (liftEighty (X 3))
          (liftEighty (zeroThirdProfile (fun _ => 0) v)) := by
        simpa only [hh] using g3
      obtain ⟨hv,hp4,hx3,hp5,hx4,f,hp6,hx5⟩ :=
        zero_h0_four_link_return v (P 4) (P 5) (P 6) (P 7)
          (X 3) (X 4) (X 5) (X 6) g30
          (hpath 4 (by decide)) (hpath 5 (by decide)) (hpath 6 (by decide))
      refine Or.inr ⟨f,?_,?_,hp4,hx3,hp5,hx4,hp6,hx5⟩
      · simpa only [hh,hv] using hp3
      · simpa only [hh] using hx2
    · have h0 : h 0=1 := Fin.ext hh1
      have hh : h=(fun _ => 1) := funext (fun j => (hc j).trans h0)
      refine Or.inl ⟨v,?_,?_⟩
      · calc
          P 3=zeroThirdProfile (fun _ => 1) v := by
            simpa only [hh] using hp3
          _=Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v :=
            zero_third_common_profile v
      · simpa only [hh] using hx2

#print axioms zero_h0_four_link_return
#print axioms zero_branch_seven_link_outcome
end Rec0Rotation.CompactRootZeroFiniteOutcome
