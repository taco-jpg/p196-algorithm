import CompactDonorSecondBranchPatch
import Lean.PrivateName

/-! A local obstruction to continuing the selected donor B recipe.
Only its actual source ports38..41 are used. The next two columns and all
their other ports remain arbitrary. Any time48 retarget is allowed.
This is not an exclusion of all donor profiles or a new solver filter. -/
namespace Rec0Rotation.CompactDonorBranchTwoLinkObstruction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorBranchPatch (at80)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "branchStopPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "branchStopColumnAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.column_at))
macro "branchStopProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.profile_at))
macro "branchStopOneWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.one_column_window))
macro "branchStopHeads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "branchStopPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))

private theorem link_at (p q : Profile) (x : Column) (h : Link p x q)
    (j : Fin 3) (r : Nat) (hr : r<79) :
    Step (r%4) (p (at80 j ⟨r,by omega⟩))
      (x (at80 j ⟨r,by omega⟩)) (x (at80 j ⟨r+1,by omega⟩))
      (q (at80 j ⟨r,by omega⟩)) := by
  let t : Time := at80 j ⟨r,by omega⟩
  have ht : tick t=at80 j ⟨r+1,by omega⟩ := by
    apply Fin.ext
    change (80*j.val+r+1)%240=80*j.val+(r+1)
    omega
  have hp : t.val%4=r%4 := by
    change (80*j.val+r)%4=r%4
    omega
  have hs := (branchStopPhase t.val _ _ _ _).mp (h t)
  simpa only [ht,hp] using hs

private theorem small_column_lattice (u : Nat) (hu : u≤2) (i : Time) :
    donorColumn u i=
      digitAt (rp (tile (phaseIter 0 (i.val%8))) 4)
        (place (i.val/8+1) (i.val%8)+u) := by
  have hl : (rp (tile (phaseIter 0 (i.val%8))) 4).length=80 := by
    simp only [length_rp,(phase_bounds (phaseIter 0 (i.val%8))).2.1]
  have hp : place (i.val/8+1) (i.val%8)+u<
      (rp (tile (phaseIter 0 (i.val%8))) 4).length := by
    rw [hl]
    unfold place offset
    omega
  unfold donorColumn
  rw [CompactDonorGeometry.periodicDonor_phase_factorization (i.val%8) (by omega)]
  simpa only [List.append_assoc] using
    (digitAt_append hp (run [] (i.val%8) ++
      rp (tile (phaseIter 0 (i.val%8))).reverse 4))

private theorem tile_values :
    digitAt (rp (tile (phaseIter 0 (38%8))) 4)
        (place (38/8+1) (38%8)+1)=3 ∧
    digitAt (rp (tile (phaseIter 0 (39%8))) 4)
        (place (39/8+1) (39%8)+1)=9 ∧
    digitAt (rp (tile (phaseIter 0 (38%8))) 4)
        (place (38/8+1) (38%8)+2)=9 ∧
    digitAt (rp (tile (phaseIter 0 (39%8))) 4)
        (place (39/8+1) (39%8)+2)=13 := by
  decide +kernel

private theorem column_literal (u : Nat) (hu : u≤2) (j : Fin 3)
    (r : Fin 80) (v : Nat)
    (hv : digitAt (rp (tile (phaseIter 0 (r.val%8))) 4)
      (place (r.val/8+1) (r.val%8)+u)=v) :
    donorColumn u (at80 j r)=v := by
  rw [branchStopColumnAt u j r,small_column_lattice u hu]
  simpa only [CompactDonorBranchPatch.at80,
    show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add] using hv

private theorem port38_forced (p q r : Port) (y : Nat)
    (ha : Step 2 p 3 y q) (hb : Step 2 q 9 13 r) :
    q=(⟨0,1,4⟩ : Port) := by
  rcases q with ⟨lo,hi,d⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at ha hb
  have hl : lo=0 := by omega
  have hd : d=4 := by omega
  have hh : hi=1 := by omega
  simp only [hl,hd,hh]

private theorem port39_forced (p q : Port) (y : Nat)
    (ha : Step 3 ⟨1,1,0⟩ 10 y p) (hb : Step 3 p 9 0 q)
    (hq : q.hi≤1) :
    q=(⟨1,1,0⟩ : Port) := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hq
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at ha hb
  have hl : lo=1 := by omega
  have hh : hi=1 := by omega
  have hd : d=0 := by omega
  simp only [hl,hh,hd]

private theorem donor2_ports (j : Fin 3) :
    donorProfile 2 (at80 j ⟨38,by omega⟩)=(⟨0,1,4⟩ : Port) ∧
    donorProfile 2 (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) := by
  have hx13 := column_literal 1 (by omega) j ⟨38,by omega⟩ 3 tile_values.1
  have hx19 := column_literal 1 (by omega) j ⟨39,by omega⟩ 9 tile_values.2.1
  have hx29 := column_literal 2 (by omega) j ⟨38,by omega⟩ 9 tile_values.2.2.1
  have hx213 := column_literal 2 (by omega) j ⟨39,by omega⟩ 13 tile_values.2.2.2
  have h138 := link_at (donorProfile 1) (donorProfile 2) (donorColumn 1)
    (donor_column_link 1 (by omega)) j 38 (by omega)
  have h238 := link_at (donorProfile 2) (donorProfile 3) (donorColumn 2)
    (donor_column_link 2 (by omega)) j 38 (by omega)
  have hp38 := port38_forced
    (donorProfile 1 (at80 j ⟨38,by omega⟩))
    (donorProfile 2 (at80 j ⟨38,by omega⟩))
    (donorProfile 3 (at80 j ⟨38,by omega⟩))
    (donorColumn 1 (at80 j ⟨39,by omega⟩))
    (by simpa only [hx13] using h138)
    (by simpa only [hx29,hx213] using h238)
  have hp0 : donorProfile 0 (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) := by
    rw [branchStopProfileAt 0 j ⟨39,by omega⟩]
    exact (branchStopPorts ⟨9,by omega⟩).2.2
  have hx0 : donorColumn 0 (at80 j ⟨39,by omega⟩)=10 := by
    rw [branchStopColumnAt 0 j ⟨39,by omega⟩]
    have hh := (branchStopHeads ⟨9,by omega⟩).2.2.1
    change digitAt (run periodicDonor (39%8)) (place (39/8+1) (39%8))=10 at hh
    simpa only [donorColumn,CompactDonorBranchPatch.at80,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using hh
  have hy1 : donorColumn 1 (at80 j ⟨40,by omega⟩)=0 := by
    have hh := branchStopOneWindow (at80 j ⟨40,by omega⟩) (⟨0,by omega⟩ : Fin 11)
      (by change (80*j.val+40)%80=40+0; omega)
    change donorColumn 1 (at80 j ⟨40,by omega⟩)=0 at hh
    exact hh
  have h039 := link_at (donorProfile 0) (donorProfile 1) (donorColumn 0)
    (donor_column_link 0 (by omega)) j 39 (by omega)
  have h139 := link_at (donorProfile 1) (donorProfile 2) (donorColumn 1)
    (donor_column_link 1 (by omega)) j 39 (by omega)
  have hp39 := port39_forced
    (donorProfile 1 (at80 j ⟨39,by omega⟩))
    (donorProfile 2 (at80 j ⟨39,by omega⟩))
    (donorColumn 0 (at80 j ⟨40,by omega⟩))
    (by simpa only [hp0,hx0] using h039)
    (by simpa only [hx19,hy1] using h139)
    (donor_profile_valid 2 (at80 j ⟨39,by omega⟩)).2.1
  exact ⟨hp38,hp39⟩

private theorem four_port_block
    (x38 x39 x40 x41 x42 y38 y39 y40 y41 : Nat)
    (q38 q39 q40 q41 r38 r39 r40 : Port)
    (h38 : Step 2 ⟨0,1,4⟩ x38 x39 q38)
    (h39 : Step 3 ⟨1,1,0⟩ x39 x40 q39)
    (h40 : Step 0 ⟨0,0,8⟩ x40 x41 q40)
    (h41 : Step 1 ⟨0,1,0⟩ x41 x42 q41)
    (g38 : Step 2 q38 y38 y39 r38)
    (g39 : Step 3 q39 y39 y40 r39)
    (g40 : Step 0 q40 y40 y41 r40)
    (hq41 : q41.hi≤1) (hr39 : r39.hi≤1) (hr40 : r40.hi≤1) : False := by
  have hq38 := g38.1.2.1
  have hq39 := g39.1.2.1
  have hq40 := g40.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at h38 h39 h40 h41
  have hx40 : x40=8 := by omega
  have hx39 : x39=13 := by omega
  have hh39 : q39.hi=1 := by omega
  have hl39 : q39.lo=1 := by omega
  have hd39 : q39.delay=0 := by omega
  have hx38 : x38=9 := by omega
  have hl38 : q38.lo=0 := by omega
  have hh38 : q38.hi=1 := by omega
  have hd38 : q38.delay=0 := by omega
  have hl40 : q40.lo=0 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance,
    hl38,hh38,hd38] at g38
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance,
    hl39,hh39,hd39] at g39
  have hy39 : y39=9 := by omega
  have hhR39 : r39.hi=1 := by omega
  have hy40 : y40=0 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance,hl40,hy40] at g40
  have hh40 : q40.hi=0 := by omega
  have hd40 : q40.delay=0 := by omega
  omega

/-- Four exact local ports already prevent two further SAME Links into a
valid target. No temporal periodicity or other field of p, q, r is assumed. -/
theorem four_port_two_link_obstruction (j : Fin 3)
    (p q r : Profile) (x y : Column)
    (hp38 : p (at80 j ⟨38,by omega⟩)=(⟨0,1,4⟩ : Port))
    (hp39 : p (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port))
    (hp40 : p (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port))
    (hp41 : p (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port))
    (hx : Link p x q) (hy : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) : False := by
  have h38 := link_at p q x hx j 38 (by omega)
  have h39 := link_at p q x hx j 39 (by omega)
  have h40 := link_at p q x hx j 40 (by omega)
  have h41 := link_at p q x hx j 41 (by omega)
  have g38 := link_at q r y hy j 38 (by omega)
  have g39 := link_at q r y hy j 39 (by omega)
  have g40 := link_at q r y hy j 40 (by omega)
  exact four_port_block
    (x (at80 j ⟨38,by omega⟩)) (x (at80 j ⟨39,by omega⟩))
    (x (at80 j ⟨40,by omega⟩)) (x (at80 j ⟨41,by omega⟩))
    (x (at80 j ⟨42,by omega⟩))
    (y (at80 j ⟨38,by omega⟩)) (y (at80 j ⟨39,by omega⟩))
    (y (at80 j ⟨40,by omega⟩)) (y (at80 j ⟨41,by omega⟩))
    (q (at80 j ⟨38,by omega⟩)) (q (at80 j ⟨39,by omega⟩))
    (q (at80 j ⟨40,by omega⟩)) (q (at80 j ⟨41,by omega⟩))
    (r (at80 j ⟨38,by omega⟩)) (r (at80 j ⟨39,by omega⟩))
    (r (at80 j ⟨40,by omega⟩))
    (by simpa only [hp38] using h38) (by simpa only [hp39] using h39)
    (by simpa only [hp40] using h40) (by simpa only [hp41] using h41)
    g38 g39 g40
    (hy (at80 j ⟨41,by omega⟩)).1.2.1
    (hr (at80 j ⟨39,by omega⟩)).2.1
    (hr (at80 j ⟨40,by omega⟩)).2.1

private theorem recipe_ports (B : Branches) (j : Fin 3)
    (hB : B j=(1 : Fin 2)) :
    innerProfile B (at80 j ⟨38,by omega⟩)=(⟨0,1,4⟩ : Port) ∧
    innerProfile B (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    innerProfile B (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    innerProfile B (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
  rcases donor2_ports j with ⟨hd38,hd39⟩
  have h38 : phase80 (at80 j ⟨38,by omega⟩)=38 := by
    change (80*j.val+38)%80=38
    omega
  have h39 : phase80 (at80 j ⟨39,by omega⟩)=39 := by
    change (80*j.val+39)%80=39
    omega
  have h40 : phase80 (at80 j ⟨40,by omega⟩)=40 := by
    change (80*j.val+40)%80=40
    omega
  have h41 : phase80 (at80 j ⟨41,by omega⟩)=41 := by
    change (80*j.val+41)%80=41
    omega
  have he : epoch80 (at80 j ⟨40,by omega⟩)=j := by
    apply Fin.ext
    change (80*j.val+40)/80=j.val
    omega
  refine ⟨?_,?_,?_,?_⟩
  · simp only [innerProfile,h38]
    simpa using hd38
  · simp only [innerProfile,h39]
    simpa using hd39
  · simp only [innerProfile,h40,he,hB] <;> rfl
  · simp only [innerProfile,h41] <;> rfl

/-- Any retarget at the three time48 ports leaves the four blocking ports
unchanged. The conclusion concerns this selected B recipe, with arbitrary
actual next columns and a valid final target; it is not a donor-wide filter. -/
theorem selected_branch_no_two_more_links
    (B : Branches) (j : Fin 3) (hB : B j=(1 : Fin 2))
    (p q r : Profile) (x y : Column)
    (hp : ∀ i : Time, phase80 i≠48 → p i=innerProfile B i)
    (hx : Link p x q) (hy : Link q y r)
    (hr : ∀ i : Time, Valid i.val (r i)) : False := by
  rcases recipe_ports B j hB with ⟨h38,h39,h40,h41⟩
  exact four_port_two_link_obstruction j p q r x y
    ((hp (at80 j ⟨38,by omega⟩)
      (by change (80*j.val+38)%80≠48; omega)).trans h38)
    ((hp (at80 j ⟨39,by omega⟩)
      (by change (80*j.val+39)%80≠48; omega)).trans h39)
    ((hp (at80 j ⟨40,by omega⟩)
      (by change (80*j.val+40)%80≠48; omega)).trans h40)
    ((hp (at80 j ⟨41,by omega⟩)
      (by change (80*j.val+41)%80≠48; omega)).trans h41)
    hx hy hr

#print axioms four_port_two_link_obstruction
#print axioms selected_branch_no_two_more_links
end Rec0Rotation.CompactDonorBranchTwoLinkObstruction
