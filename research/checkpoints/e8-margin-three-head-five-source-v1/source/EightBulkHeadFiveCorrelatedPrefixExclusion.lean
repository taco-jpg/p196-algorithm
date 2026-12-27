import P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
import P196.NeutralNineCap.EightBulkLateFirstCycleProfile

/-!
SOURCE ONLY, UNCOMPILED.
A finite certificate follows four actual cap cells through clocks8..15.
The only boundary alternatives are the two values of the SAME reverse
scan at complete index12. Existing Crop and late-cycle profiles filter
each actual row. The last permitted prefix is [7,12,9]; the exact
crop15 and even16 equations contradict the late phase17 reverse port.

The tables certify necessary actual-prefix equations. They assert no
return, interval occurrence, independently chosen suffix, or realization.
-/
namespace NeutralNineCap.EightBulkHeadFiveCorrelatedPrefixExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkLateFirstCycleProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingHeadFivePrefixTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace))
macro "existingHeadFiveActualPrefixTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.actual_prefix_trace))

private abbrev Prefix := Nat × Nat × Nat × Nat

private def actualPrefix (A : Nat → Nat → Nat) (u : Nat) : Prefix :=
  (A u 8,A u 9,A u 10,A u 11)

private def lowPrefix (u : Nat) (p : Prefix) : Prefix :=
  let l0 := u%2
  let l1 := (p.1+l0)/10
  let l2 := (p.2.1+l1)/10
  let l3 := (p.2.2.1+l2)/10
  (l0,l1,l2,l3)

private def highPrefix (p : Prefix) (t : Nat) : Prefix :=
  let h3 := (p.2.2.2+t)/10
  let h2 := (p.2.2.1+h3)/10
  let h1 := (p.2.1+h2)/10
  let h0 := (p.1+h1)/10
  (h0,h1,h2,h3)

private def advance (u : Nat) (p : Prefix) (t : Nat) : Prefix :=
  let l := lowPrefix u p
  let q := highPrefix p t
  if u%2=0 then
    ((p.1+l.1)%10+(0+q.1)%10,
     (p.2.1+l.2.1)%10+(p.1+q.2.1)%10,
     (p.2.2.1+l.2.2.1)%10+(p.2.1+q.2.2.1)%10,
     (p.2.2.2+l.2.2.2)%10+(p.2.2.1+q.2.2.2)%10)
  else
    ((p.1+l.1)%10+(p.1+q.2.1)%10,
     (p.2.1+l.2.1)%10+(p.2.1+q.2.2.1)%10,
     (p.2.2.1+l.2.2.1)%10+(p.2.2.1+q.2.2.2)%10,
     (p.2.2.2+l.2.2.2)%10+(p.2.2.2+t)%10)

private def permitted (u : Nat) (p : Prefix) (t : Nat) : Prop :=
  let q := highPrefix p t
  if u=9 then
    (p.1≤3 ∧ q.2.1=0) ∨ (4≤p.1 ∧ p.1≤7 ∧ q.2.1=1)
  else if u=11 then
    (p.1=1 ∧ q.2.1=0) ∨ (p.1=3 ∧ q.2.1=0) ∨
    (p.1=5 ∧ q.2.1=1) ∨ (p.1=7 ∧ q.2.1=1)
  else if u=13 then
    (p.1=3 ∧ q.2.1=0) ∨ (p.1=7 ∧ q.2.1=1)
  else if u=15 then
    p.1=7 ∧ q.2.1=1 ∧
    ((p.2.1=12 ∧ q.2.2.1=1) ∨ (p.2.1=17 ∧ q.2.2.1=0))
  else True

private instance permittedDecidable (u : Nat) (p : Prefix) (t : Nat) :
    Decidable (permitted u p t) := by
  unfold permitted
  infer_instance

private theorem actual_low_scans
    (A L H : Nat → Nat → Nat) (tr : existingHeadFivePrefixTrace A L H)
    (u : Nat) (hu0 : 8≤u) (hu1 : u≤14) :
    (L u 8,L u 9,L u 10,L u 11)=lowPrefix u (actualPrefix A u) := by
  have l8 := tr.left_low u hu0 hu1
  have l9 := tr.low u 8 (by decide) (by decide)
  have l10 := tr.low u 9 (by decide) (by decide)
  have l11 := tr.low u 10 (by decide) (by decide)
  change L u 9=(A u 8+L u 8)/10 at l9
  change L u 10=(A u 9+L u 9)/10 at l10
  change L u 11=(A u 10+L u 10)/10 at l11
  rw [l11,l10,l9,l8]
  rfl

private theorem actual_high_scans
    (A L H : Nat → Nat → Nat) (tr : existingHeadFivePrefixTrace A L H)
    (u : Nat) :
    (H u 8,H u 9,H u 10,H u 11)=highPrefix (actualPrefix A u) (H u 12) := by
  have h8 := tr.high u 8 (by decide) (by decide)
  have h9 := tr.high u 9 (by decide) (by decide)
  have h10 := tr.high u 10 (by decide) (by decide)
  have h11 := tr.high u 11 (by decide) (by decide)
  change H u 8=(A u 8+H u 9)/10 at h8
  change H u 9=(A u 9+H u 10)/10 at h9
  change H u 10=(A u 10+H u 11)/10 at h10
  change H u 11=(A u 11+H u 12)/10 at h11
  rw [h8,h9,h10,h11]
  rfl

private theorem actual_advance
    (A L H : Nat → Nat → Nat) (tr : existingHeadFivePrefixTrace A L H)
    (u : Nat) (hu0 : 8≤u) (hu1 : u≤14) :
    actualPrefix A (u+1)=advance u (actualPrefix A u) (H u 12) := by
  have ls := actual_low_scans A L H tr u hu0 hu1
  have hs := actual_high_scans A L H tr u
  have l0 := congrArg (fun p : Prefix => p.1) ls
  have l1 := congrArg (fun p : Prefix => p.2.1) ls
  have l2 := congrArg (fun p : Prefix => p.2.2.1) ls
  have l3 := congrArg (fun p : Prefix => p.2.2.2) ls
  have h0 := congrArg (fun p : Prefix => p.1) hs
  have h1 := congrArg (fun p : Prefix => p.2.1) hs
  have h2 := congrArg (fun p : Prefix => p.2.2.1) hs
  have h3 := congrArg (fun p : Prefix => p.2.2.2) hs
  change L u 8=(lowPrefix u (actualPrefix A u)).1 at l0
  change L u 9=(lowPrefix u (actualPrefix A u)).2.1 at l1
  change L u 10=(lowPrefix u (actualPrefix A u)).2.2.1 at l2
  change L u 11=(lowPrefix u (actualPrefix A u)).2.2.2 at l3
  change H u 8=(highPrefix (actualPrefix A u) (H u 12)).1 at h0
  change H u 9=(highPrefix (actualPrefix A u) (H u 12)).2.1 at h1
  change H u 10=(highPrefix (actualPrefix A u) (H u 12)).2.2.1 at h2
  change H u 11=(highPrefix (actualPrefix A u) (H u 12)).2.2.2 at h3
  have e0 := tr.step u hu0 hu1 8 (by decide) (by decide)
  have e1 := tr.step u hu0 hu1 9 (by decide) (by decide)
  have e2 := tr.step u hu0 hu1 10 (by decide) (by decide)
  have e3 := tr.step u hu0 hu1 11 (by decide) (by decide)
  by_cases even : u%2=0
  · have clocks : u=8 ∨ u=10 ∨ u=12 ∨ u=14 := by omega
    have bulk := tr.even_bulk u clocks
    simp only [even,ite_true] at e0 e1 e2 e3
    change A (u+1) 8=(A u 8+L u 8)%10+(A u 7+H u 8)%10 at e0
    change A (u+1) 9=(A u 9+L u 9)%10+(A u 8+H u 9)%10 at e1
    change A (u+1) 10=(A u 10+L u 10)%10+(A u 9+H u 10)%10 at e2
    change A (u+1) 11=(A u 11+L u 11)%10+(A u 10+H u 11)%10 at e3
    rw [bulk,l0,h0] at e0
    rw [l1,h1] at e1
    rw [l2,h2] at e2
    rw [l3,h3] at e3
    simpa only [actualPrefix,advance,even,ite_true] using
      (Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3)))
  · simp only [even,ite_false] at e0 e1 e2 e3
    change A (u+1) 8=(A u 8+L u 8)%10+(A u 8+H u 9)%10 at e0
    change A (u+1) 9=(A u 9+L u 9)%10+(A u 9+H u 10)%10 at e1
    change A (u+1) 10=(A u 10+L u 10)%10+(A u 10+H u 11)%10 at e2
    change A (u+1) 11=(A u 11+L u 11)%10+(A u 11+H u 12)%10 at e3
    rw [l0,h1] at e0
    rw [l1,h2] at e1
    rw [l2,h3] at e2
    rw [l3] at e3
    simpa only [actualPrefix,advance,even,ite_false] using
      (Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3)))

private theorem actual_permitted
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (u : Nat) (hu0 : 8≤u) (hu1 : u≤15) :
    permitted u
      (actualPrefix (fun v j => cell (fullRow k R v) j) u)
      (highAt (fullRow k R u) (rightFrameAt u).highIn 12) := by
  let A := fun v j => cell (fullRow k R v) j
  let L := fun v j => lowAt (fullRow k R v) (rightFrameAt v).lowIn j
  let H := fun v j => highAt (fullRow k R v) (rightFrameAt v).highIn j
  have tr : existingHeadFivePrefixTrace A L H :=
    existingHeadFiveActualPrefixTrace k R hk h hw
  have hs := actual_high_scans A L H tr u
  have h1 := congrArg (fun p : Prefix => p.2.1) hs
  have h2 := congrArg (fun p : Prefix => p.2.2.1) hs
  change H u 9=(highPrefix (actualPrefix A u) (H u 12)).2.1 at h1
  change H u 10=(highPrefix (actualPrefix A u) (H u 12)).2.2.1 at h2
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have range := returning_phase_eight_first_cap_range k R hk h (by omega)
  have late := returning_phase_fifteen_second_cap_correlated_profile k R hk h (by omega)
  have clocks : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 := by omega
  rcases clocks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change True
    trivial
  · change (A 9 8≤3 ∧ (highPrefix (actualPrefix A 9) (H 9 12)).2.1=0) ∨
      (4≤A 9 8 ∧ A 9 8≤7 ∧ (highPrefix (actualPrefix A 9) (H 9 12)).2.1=1)
    rw [← h1]
    exact range.2
  · change True
    trivial
  · change (A 11 8=1 ∧ (highPrefix (actualPrefix A 11) (H 11 12)).2.1=0) ∨
      (A 11 8=3 ∧ (highPrefix (actualPrefix A 11) (H 11 12)).2.1=0) ∨
      (A 11 8=5 ∧ (highPrefix (actualPrefix A 11) (H 11 12)).2.1=1) ∨
      (A 11 8=7 ∧ (highPrefix (actualPrefix A 11) (H 11 12)).2.1=1)
    rw [← h1]
    exact crop.2.2.2.2.2
  · change True
    trivial
  · change (A 13 8=3 ∧ (highPrefix (actualPrefix A 13) (H 13 12)).2.1=0) ∨
      (A 13 8=7 ∧ (highPrefix (actualPrefix A 13) (H 13 12)).2.1=1)
    rw [← h1]
    exact crop.2.2.2.1
  · change True
    trivial
  · change A 15 8=7 ∧ (highPrefix (actualPrefix A 15) (H 15 12)).2.1=1 ∧
      ((A 15 9=12 ∧ (highPrefix (actualPrefix A 15) (H 15 12)).2.2.1=1) ∨
       (A 15 9=17 ∧ (highPrefix (actualPrefix A 15) (H 15 12)).2.2.1=0))
    rw [← h1,← h2]
    exact ⟨crop.1,crop.2.1,late⟩

private def layer : Nat → List Prefix
  | 0 =>
    [(5,4,2,18),(5,4,8,18),(5,4,10,18),(5,4,16,18),(5,6,4,18),
     (5,6,10,18),(5,6,12,18),(5,8,6,18),(5,8,12,18),(5,8,14,18),
     (5,10,8,18),(5,10,14,18),(5,10,16,18),(5,12,10,18),(5,12,16,18),
     (5,14,12,18),(5,16,14,18),(5,18,16,18)]
  | 1 =>
    [(5,6,6,14),(5,6,8,16),(5,6,9,17),(5,8,4,10),(5,8,10,16),
     (5,9,5,10),(5,9,6,11),(5,9,11,16),(5,9,12,17),(5,10,8,12),
     (5,11,7,10),(5,11,9,12),(5,11,10,13),(5,12,12,14),(5,13,11,12),
     (5,13,13,14),(5,13,14,15),(5,14,16,16)]
  | 2 =>
    [(12,0,18,4),(12,0,18,5),(12,2,16,0),(12,2,16,1),(12,3,0,5),
     (12,3,0,6),(12,3,2,7),(12,3,2,8),(12,5,6,9),(12,5,6,10),
     (12,7,4,5),(12,7,4,6),(12,7,8,9),(12,7,8,10),(12,7,10,11),
     (12,7,10,12),(12,9,3,13),(12,9,3,14),(12,9,5,15),(12,9,5,16),
     (12,9,14,13),(12,9,14,14)]
  | 3 =>
    [(3,2,13,7),(3,2,13,8),(3,2,15,11),(3,2,15,12),(3,3,5,9),
     (3,3,5,10),(3,3,9,13),(3,3,9,14),(3,5,9,7),(3,5,9,8),
     (3,6,3,5),(3,6,3,6),(3,6,5,9),(3,6,5,10),(3,8,11,7),
     (3,8,11,15),(3,8,11,16),(3,10,8,3),(3,10,8,4),(3,10,11,9),
     (3,10,11,10),(3,10,15,9),(3,10,15,17),(3,10,15,18)]
  | 4 =>
    [(7,5,6,15),(7,5,6,16),(7,5,6,17),(7,5,6,18),(7,5,11,3),
     (7,5,11,4),(7,5,11,5),(7,5,11,6),(7,6,10,18),(7,6,11,0),
     (7,6,11,1),(7,6,11,9),(7,7,9,6),(7,7,9,7),(7,7,9,8),
     (7,7,9,9),(7,10,18,14),(7,10,18,15),(7,10,18,16),(7,10,18,17),
     (7,12,6,10),(7,12,6,11),(7,12,6,12),(7,12,6,13),(7,12,10,18),
     (7,12,11,0),(7,12,11,1),(7,12,11,9),(7,17,2,15),(7,17,2,16),
     (7,17,3,11),(7,17,3,12),(7,17,3,13),(7,17,3,14)]
  | 5 =>
    [(7,8,10,14),(7,8,10,15),(7,8,10,16),(7,8,10,17),(7,10,4,10),
     (7,10,5,1),(7,10,5,2),(7,10,5,3),(7,10,9,7),(7,10,9,8),
     (7,10,9,9),(7,10,9,10),(7,12,7,5),(7,12,7,6),(7,12,7,7),
     (7,12,7,8),(7,12,11,12),(7,12,11,13),(7,12,11,14),(7,12,11,15),
     (7,13,7,10),(7,13,8,1),(7,13,8,2),(7,13,8,3),(7,14,16,15),
     (7,14,16,16),(7,14,16,17),(7,14,16,18),(7,14,17,9),(7,15,10,8),
     (7,15,10,9),(7,15,11,5),(7,15,11,6),(7,15,11,7),(7,15,11,8)]
  | 6 =>
    [(16,0,9,9),(16,0,9,15),(16,0,9,16),(16,0,9,17),(16,0,9,18),
     (16,0,10,0),(16,0,10,1),(16,0,11,2),(16,0,11,3),(16,0,11,4),
     (16,0,11,5),(16,0,11,6),(16,0,11,7),(16,1,0,0),(16,1,0,1),
     (16,1,0,2),(16,4,15,10),(16,4,15,11),(16,4,15,12),(16,4,15,13),
     (16,4,15,14),(16,4,15,15),(16,4,15,16),(16,4,15,17),(16,5,4,5),
     (16,5,4,6),(16,5,4,7),(16,5,4,8),(16,5,4,9),(16,5,4,10),
     (16,5,4,11),(16,5,4,12),(16,6,16,0),(16,6,16,1),(16,6,17,2),
     (16,6,17,3),(16,6,17,4),(16,6,17,5),(16,6,17,6),(16,6,17,7),
     (16,9,14,11),(16,9,14,12),(16,9,14,13),(16,9,14,14),(16,9,14,15),
     (16,9,14,16),(16,9,14,17),(16,9,14,18),(16,9,15,9),(16,9,16,0),
     (16,11,1,9),(16,11,1,17),(16,11,1,18),(16,11,2,0),(16,11,3,11),
     (16,11,3,12),(16,11,3,13),(16,11,3,14),(16,11,3,15),(16,11,3,16),
     (16,11,3,17),(16,11,3,18)]
  | 7 =>
    [(7,7,1,1),(7,7,1,2),(7,7,2,4),(7,7,2,5),(7,7,2,6),
     (7,7,2,7),(7,7,2,8),(7,7,2,9),(7,7,5,7),(7,7,5,8),
     (7,7,5,9),(7,7,5,10),(7,7,5,11),(7,7,5,12),(7,7,5,13),
     (7,7,5,14),(7,7,6,5),(7,7,6,6),(7,7,7,7),(7,7,9,18),
     (7,7,10,5),(7,7,10,6),(7,7,10,7),(7,7,10,8),(7,7,10,9),
     (7,8,1,0),(7,8,1,1),(7,8,1,2),(7,9,3,9),(7,9,3,10),
     (7,9,3,11),(7,9,4,2),(7,9,5,5),(7,9,5,6),(7,9,5,7),
     (7,9,5,8),(7,9,5,9),(7,9,5,10),(7,9,5,11),(7,9,5,12),
     (7,11,10,7),(7,11,10,8),(7,11,10,9),(7,11,10,10),(7,11,10,11),
     (7,11,10,12),(7,11,10,13),(7,11,10,14),(7,12,9,5),(7,12,9,6),
     (7,12,9,7),(7,12,9,9),(7,12,9,10),(7,12,9,11),(7,12,9,12),
     (7,12,9,13),(7,12,9,14),(7,13,13,7),(7,13,13,8),(7,13,14,10),
     (7,13,14,11),(7,13,14,12),(7,13,14,13),(7,13,14,14),(7,13,14,15)]
  | _ => []

private def stepCovered (u : Nat) (xs ys : List Prefix) : Bool :=
  xs.all (fun p => ([0,1] : List Nat).all (fun t =>
    decide (permitted u p t → advance u p t∈ys)))

private theorem layer_step_0 :
    stepCovered 8 (layer 0) (layer 1)=true := by
  decide

private theorem layer_step_1 :
    stepCovered 9 (layer 1) (layer 2)=true := by
  decide

private theorem layer_step_2 :
    stepCovered 10 (layer 2) (layer 3)=true := by
  decide

private theorem layer_step_3 :
    stepCovered 11 (layer 3) (layer 4)=true := by
  decide

private theorem layer_step_4 :
    stepCovered 12 (layer 4) (layer 5)=true := by
  decide

private theorem layer_step_5 :
    stepCovered 13 (layer 5) (layer 6)=true := by
  decide

private theorem layer_step_6 :
    stepCovered 14 (layer 6) (layer 7)=true := by
  decide

private theorem layer_step (i : Nat) (hi : i<7) :
    stepCovered (8+i) (layer i) (layer (i+1))=true := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact layer_step_0
  · exact layer_step_1
  · exact layer_step_2
  · exact layer_step_3
  · exact layer_step_4
  · exact layer_step_5
  · exact layer_step_6

private theorem covered_step
    (u : Nat) (xs ys : List Prefix) (p : Prefix) (t : Nat)
    (hc : stepCovered u xs ys=true) (hp : p∈xs)
    (ht : t≤1) (hg : permitted u p t) : advance u p t∈ys := by
  unfold stepCovered at hc
  have row := List.all_eq_true.mp hc p hp
  have bits : t=0 ∨ t=1 := by omega
  have mem : t∈([0,1] : List Nat) := by rcases bits with rfl | rfl <;> simp
  have implication : permitted u p t → advance u p t∈ys :=
    of_decide_eq_true (List.all_eq_true.mp row t mem)
  exact implication hg

private def terminalChecked (xs : List Prefix) : Bool :=
  xs.all (fun p => ([0,1] : List Nat).all (fun t =>
    decide (permitted 15 p t → p.1=7 ∧ p.2.1=12 ∧ p.2.2.1=9)))

private theorem terminal_checked : terminalChecked (layer 7)=true := by
  decide

private theorem checked_terminal (p : Prefix) (t : Nat)
    (hp : p∈layer 7) (ht : t≤1) (hg : permitted 15 p t) :
    p.1=7 ∧ p.2.1=12 ∧ p.2.2.1=9 := by
  have hc := terminal_checked
  unfold terminalChecked at hc
  have row := List.all_eq_true.mp hc p hp
  have bits : t=0 ∨ t=1 := by omega
  have mem : t∈([0,1] : List Nat) := by rcases bits with rfl | rfl <;> simp
  have implication : permitted 15 p t → p.1=7 ∧ p.2.1=12 ∧ p.2.2.1=9 :=
    of_decide_eq_true (List.all_eq_true.mp row t mem)
  exact implication hg

private theorem seed_mem (d x : Nat)
    (hd : d=1 ∨ d=4 ∨ d=5 ∨ d=8)
    (hx : 2≤x) (hbound : d+x≤10) :
    (5,2*x,2*(d+x-2),18)∈layer 0 := by
  have cases : (d=1 ∧ x=2) ∨
      (d=1 ∧ x=3) ∨
      (d=1 ∧ x=4) ∨
      (d=1 ∧ x=5) ∨
      (d=1 ∧ x=6) ∨
      (d=1 ∧ x=7) ∨
      (d=1 ∧ x=8) ∨
      (d=1 ∧ x=9) ∨
      (d=4 ∧ x=2) ∨
      (d=4 ∧ x=3) ∨
      (d=4 ∧ x=4) ∨
      (d=4 ∧ x=5) ∨
      (d=4 ∧ x=6) ∨
      (d=5 ∧ x=2) ∨
      (d=5 ∧ x=3) ∨
      (d=5 ∧ x=4) ∨
      (d=5 ∧ x=5) ∨
      (d=8 ∧ x=2) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals decide

private theorem phase_fifteen_twelve_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length)
    (hb : cell (fullRow k R 15) 9=12)
    (hc : cell (fullRow k R 15) 10=9) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingLateCycleTrace A L H :=
    existingLateCycleActualTrace k R hk h hw
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have first15 : A 15 8=7 := crop.1
  change A 15 9=12 at hb
  change A 15 10=9 at hc
  have pair := returning_phase_fifteen_second_cap_correlated_profile k R hk h hw
  change (A 15 9=12 ∧ H 15 10=1) ∨ (A 15 9=17 ∧ H 15 10=0) at pair
  have high10 : H 15 10=1 := by
    rcases pair with twelve | seventeen
    · exact twelve.2
    · omega
  have low8 : L 15 8=1 := tr.low_pre.2.2
  have low9 : L 15 9=0 := by
    have eqn := tr.low 15 8 (by decide) (by decide)
    change L 15 9=(A 15 8+L 15 8)/10 at eqn
    rw [first15,low8] at eqn
    exact eqn
  have low10 : L 15 10=1 := by
    have eqn := tr.low 15 9 (by decide) (by decide)
    change L 15 10=(A 15 9+L 15 9)/10 at eqn
    rw [hb,low9] at eqn
    exact eqn
  have high11 : H 15 11=1 := by
    have bit := tr.high_bits 15 11
    have eqn := tr.high 15 10 (by decide) (by decide)
    change H 15 10=(A 15 10+H 15 11)/10 at eqn
    rw [high10,hc] at eqn
    omega
  have first16 : A 16 8=5 := by
    have edge := tr.cropped15 9 (by decide) (by decide)
    change A 16 8=(A 15 9+L 15 9)%10+(A 15 9+H 15 10)%10 at edge
    rw [hb,low9,high10] at edge
    exact edge
  have second16 : A 16 9=0 := by
    have edge := tr.cropped15 10 (by decide) (by decide)
    change A 16 9=(A 15 10+L 15 10)%10+(A 15 10+H 15 11)%10 at edge
    rw [hc,low10,high11] at edge
    exact edge
  have low16 : L 16 8=1 := tr.low_late 16 (by decide) (by decide)
  have low169 : L 16 9=0 := by
    have eqn := tr.low 16 8 (by decide) (by decide)
    change L 16 9=(A 16 8+L 16 8)/10 at eqn
    rw [first16,low16] at eqn
    exact eqn
  have high169 : H 16 9=0 := by
    have bit := tr.high_bits 16 10
    have eqn := tr.high 16 9 (by decide) (by decide)
    change H 16 9=(A 16 9+H 16 10)/10 at eqn
    rw [second16] at eqn
    omega
  have second17 : A 17 9=5 := by
    have edge := tr.zero_step 16 (by omega) 9 (by decide) (by decide)
    change A 17 9=(A 16 9+L 16 9)%10+(A 16 8+H 16 9)%10 at edge
    rw [second16,low169,first16,high169] at edge
    exact edge
  have late := returning_phase_sixteen_through_twenty_two_first_profile k R hk h hw
  have high179 : H 17 9=1 := late.2.2.1
  have bit := tr.high_bits 17 10
  have eqn := tr.high 17 9 (by decide) (by decide)
  change H 17 9=(A 17 9+H 17 10)/10 at eqn
  rw [high179,second17] at eqn
  omega

/-- The entire correlated four-cell family is excluded on the SAME return.
No interval premise is required by this clock obstruction. -/
theorem returning_head_five_correlated_four_cell_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (d x : Nat)
    (hd : d=1 ∨ d=4 ∨ d=5 ∨ d=8)
    (hx : 2≤x) (hbound : d+x≤10)
    (ha : cell (fullRow k R 8) 8=5)
    (hb : cell (fullRow k R 8) 9=2*x)
    (hc : cell (fullRow k R 8) 10=2*(d+x-2))
    (he : cell (fullRow k R 8) 11=18) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingHeadFivePrefixTrace A L H :=
    existingHeadFiveActualPrefixTrace k R hk h hw
  have initial : actualPrefix A 8=(5,2*x,2*(d+x-2),18) := by
    change (A 8 8,A 8 9,A 8 10,A 8 11)=(5,2*x,2*(d+x-2),18)
    exact Prod.ext ha (Prod.ext hb (Prod.ext hc he))
  have path : ∀ i, i≤7 → actualPrefix A (8+i)∈layer i := by
    intro i
    induction i with
    | zero =>
      intro _hi
      rw [Nat.add_zero,initial]
      exact seed_mem d x hd hx hbound
    | succ i ih =>
      intro hi
      have small : i<7 := by omega
      have next := covered_step (8+i) (layer i) (layer (i+1))
        (actualPrefix A (8+i)) (H (8+i) 12) (layer_step i small)
        (ih (by omega)) (tr.high_bits (8+i) 12)
        (actual_permitted k R hk h hw (8+i) (by omega) (by omega))
      have edge := actual_advance A L H tr (8+i) (by omega) (by omega)
      rw [← edge] at next
      simpa only [Nat.add_assoc] using next
  have terminal := checked_terminal (actualPrefix A 15) (H 15 12)
    (path 7 (by decide)) (tr.high_bits 15 12)
    (actual_permitted k R hk h hw 15 (by decide) (by decide))
  exact phase_fifteen_twelve_nine_impossible k R hk h (by omega)
    terminal.2.1 terminal.2.2

#print axioms returning_head_five_correlated_four_cell_prefix_impossible
end NeutralNineCap.EightBulkHeadFiveCorrelatedPrefixExclusion
