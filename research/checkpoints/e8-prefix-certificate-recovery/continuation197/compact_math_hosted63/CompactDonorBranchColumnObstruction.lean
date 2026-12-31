import CompactDonorBranchTwoLinkObstruction
import Lean.PrivateName

/-! A continuation, not the two coefficient columns alone, forces the
previous four-port obstruction. Both actual intermediate profiles stay
arbitrary. No canonical carry choice or all-donor exclusion is used. -/
namespace Rec0Rotation.CompactDonorBranchColumnObstruction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorBranchPatch (at80)
open Rec0Rotation.CompactDonorBranchTwoLinkObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "columnStopLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchTwoLinkObstruction
    `Rec0Rotation.CompactDonorBranchTwoLinkObstruction.link_at))
macro "columnStopTileValues" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchTwoLinkObstruction
    `Rec0Rotation.CompactDonorBranchTwoLinkObstruction.tile_values))
macro "columnStopColumnLiteral" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchTwoLinkObstruction
    `Rec0Rotation.CompactDonorBranchTwoLinkObstruction.column_literal))
macro "columnStopZeroPort" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_port_window))
macro "columnStopZeroColumn" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondBranchPatch
    `Rec0Rotation.CompactDonorSecondBranchPatch.zero_column_window))

private theorem phase_at (j : Fin 3) (r : Fin 80) :
    phase80 (at80 j r)=r.val := by
  change (80*j.val+r.val)%80=r.val
  omega

private theorem epoch_at (j : Fin 3) (r : Fin 80) :
    epoch80 (at80 j r)=j := by
  apply Fin.ext
  change (80*j.val+r.val)/80=j.val
  omega

private theorem port_eq (p : Port) (l h d : Nat)
    (hl : p.lo=l) (hh : p.hi=h) (hd : p.delay=d) :
    p=(⟨l,h,d⟩ : Port) := by
  cases p
  simpa only [Port.mk.injEq] using And.intro hl (And.intro hh hd)

private theorem two_columns_fields
    (p38 p39 p40 p41 q38 q39 q40 q41 : Port)
    (a38 : Step 2 ⟨0,0,4⟩ 6 10 p38)
    (a39 : Step 3 ⟨1,1,0⟩ 10 2 p39)
    (a40 : Step 0 ⟨0,0,2⟩ 2 2 p40)
    (a41 : Step 1 ⟨0,0,0⟩ 2 4 p41)
    (b38 : Step 2 p38 3 9 q38)
    (b39 : Step 3 p39 9 0 q39)
    (b40 : Step 0 p40 0 8 q40)
    (b41 : Step 1 p41 8 17 q41)
    (hq38 : q38.hi≤1) (hq39 : q39.hi≤1)
    (hq40 : q40.hi≤1) (hq41 : q41.hi≤1) :
    q38=(⟨0,q38.hi,3+q38.hi⟩ : Port) ∧
    q39=(⟨1,1,0⟩ : Port) ∧
    q40=(⟨0,q40.hi,8-q40.hi⟩ : Port) ∧
    q41=(⟨0,1,0⟩ : Port) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at a38 a39 a40 a41 b38 b39 b40 b41
  have hp38lo : p38.lo=0 := by omega
  have hq38lo : q38.lo=0 := by omega
  have hq38d : q38.delay=3+q38.hi := by omega
  have hp39lo : p39.lo=1 := by omega
  have hp39hi : p39.hi=1 := by omega
  have hq39lo : q39.lo=1 := by omega
  have hq39hi : q39.hi=1 := by omega
  have hq39d : q39.delay=0 := by omega
  have hp40lo : p40.lo=0 := by omega
  have hq40lo : q40.lo=0 := by omega
  have hq40d : q40.delay=8-q40.hi := by omega
  have hp41lo : p41.lo=0 := by omega
  have hq41lo : q41.lo=0 := by omega
  have hq41hi : q41.hi=1 := by omega
  have hq41d : q41.delay=0 := by omega
  exact ⟨port_eq q38 0 q38.hi (3+q38.hi) hq38lo rfl hq38d,
    port_eq q39 1 1 0 hq39lo hq39hi hq39d,
    port_eq q40 0 q40.hi (8-q40.hi) hq40lo rfl hq40d,
    port_eq q41 0 1 0 hq41lo hq41hi hq41d⟩

private theorem continuation_forces_bits
    (H K x38 x39 x40 x41 : Nat) (r38 r39 r40 : Port)
    (hH : H≤1) (hK : K≤1)
    (h38 : Step 2 ⟨0,H,3+H⟩ x38 x39 r38)
    (h39 : Step 3 ⟨1,1,0⟩ x39 x40 r39)
    (h40 : Step 0 ⟨0,K,8-K⟩ x40 x41 r40)
    (hr39 : r39.hi≤1) (hr40 : r40.hi≤1) :
    H=1 ∧ K=0 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance] at h38 h39 h40
  have hx39 : x39≤13 := by omega
  have hx40 : x40≤8 := by omega
  have hk : K=0 := by omega
  have hx40eq : x40=8 := by omega
  have hx39eq : x39=13 := by omega
  have hh : H=1 := by omega
  exact ⟨hh,hk⟩

private theorem zero_ports (j : Fin 3) :
    donorProfile 0 (at80 j ⟨38,by omega⟩)=(⟨0,0,4⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨40,by omega⟩)=(⟨0,0,2⟩ : Port) ∧
    donorProfile 0 (at80 j ⟨41,by omega⟩)=(⟨0,0,0⟩ : Port) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [branchStopProfileAt 0 j ⟨38,by omega⟩]
    exact (branchStopPorts ⟨9,by omega⟩).2.1
  · rw [branchStopProfileAt 0 j ⟨39,by omega⟩]
    exact (branchStopPorts ⟨9,by omega⟩).2.2
  · have h := columnStopZeroPort (at80 j ⟨40,by omega⟩) (⟨0,by omega⟩ : Fin 10)
      (by change (80*j.val+40)%80=40+0; omega)
    change donorProfile 0 (at80 j ⟨40,by omega⟩)=(⟨0,0,2⟩ : Port) at h
    exact h
  · have h := columnStopZeroPort (at80 j ⟨41,by omega⟩) (⟨1,by omega⟩ : Fin 10)
      (by change (80*j.val+41)%80=40+1; omega)
    change donorProfile 0 (at80 j ⟨41,by omega⟩)=(⟨0,0,0⟩ : Port) at h
    exact h

private theorem zero_coefficients (j : Fin 3) :
    donorColumn 0 (at80 j ⟨38,by omega⟩)=6 ∧
    donorColumn 0 (at80 j ⟨39,by omega⟩)=10 ∧
    donorColumn 0 (at80 j ⟨40,by omega⟩)=2 ∧
    donorColumn 0 (at80 j ⟨41,by omega⟩)=2 ∧
    donorColumn 0 (at80 j ⟨42,by omega⟩)=4 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [branchStopColumnAt 0 j ⟨38,by omega⟩]
    have h := (branchStopHeads ⟨9,by omega⟩).2.1
    change digitAt (run periodicDonor (38%8)) (place (38/8+1) (38%8))=6 at h
    simpa only [donorColumn,CompactDonorBranchPatch.at80,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using h
  · rw [branchStopColumnAt 0 j ⟨39,by omega⟩]
    have h := (branchStopHeads ⟨9,by omega⟩).2.2.1
    change digitAt (run periodicDonor (39%8)) (place (39/8+1) (39%8))=10 at h
    simpa only [donorColumn,CompactDonorBranchPatch.at80,
      show (0 : Fin 3).val=0 from rfl,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using h
  · have h := columnStopZeroColumn (at80 j ⟨40,by omega⟩) (⟨0,by omega⟩ : Fin 11)
      (by change (80*j.val+40)%80=40+0; omega)
    change donorColumn 0 (at80 j ⟨40,by omega⟩)=2 at h
    exact h
  · have h := columnStopZeroColumn (at80 j ⟨41,by omega⟩) (⟨1,by omega⟩ : Fin 11)
      (by change (80*j.val+41)%80=40+1; omega)
    change donorColumn 0 (at80 j ⟨41,by omega⟩)=2 at h
    exact h
  · have h := columnStopZeroColumn (at80 j ⟨42,by omega⟩) (⟨2,by omega⟩ : Fin 11)
      (by change (80*j.val+42)%80=40+2; omega)
    change donorColumn 0 (at80 j ⟨42,by omega⟩)=4 at h
    exact h

private theorem one_coefficients (j : Fin 3) :
    donorColumn 1 (at80 j ⟨38,by omega⟩)=3 ∧
    donorColumn 1 (at80 j ⟨39,by omega⟩)=9 ∧
    donorColumn 1 (at80 j ⟨40,by omega⟩)=0 := by
  refine ⟨?_,?_,?_⟩
  · exact columnStopColumnLiteral 1 (by omega) j ⟨38,by omega⟩ 3 (columnStopTileValues).1
  · exact columnStopColumnLiteral 1 (by omega) j ⟨39,by omega⟩ 9 (columnStopTileValues).2.1
  · have h := branchStopOneWindow (at80 j ⟨40,by omega⟩) (⟨0,by omega⟩ : Fin 11)
      (by change (80*j.val+40)%80=40+0; omega)
    change donorColumn 1 (at80 j ⟨40,by omega⟩)=0 at h
    exact h

private theorem selected_coefficients (B : Branches) (j : Fin 3)
    (hB : B j=(1 : Fin 2)) :
    firstColumn B (at80 j ⟨38,by omega⟩)=6 ∧
    firstColumn B (at80 j ⟨39,by omega⟩)=10 ∧
    firstColumn B (at80 j ⟨40,by omega⟩)=2 ∧
    firstColumn B (at80 j ⟨41,by omega⟩)=2 ∧
    firstColumn B (at80 j ⟨42,by omega⟩)=4 ∧
    secondColumn B (at80 j ⟨38,by omega⟩)=3 ∧
    secondColumn B (at80 j ⟨39,by omega⟩)=9 ∧
    secondColumn B (at80 j ⟨40,by omega⟩)=0 ∧
    secondColumn B (at80 j ⟨41,by omega⟩)=8 ∧
    secondColumn B (at80 j ⟨42,by omega⟩)=17 := by
  rcases zero_coefficients j with ⟨h38,h39,h40,h41,h42⟩
  rcases one_coefficients j with ⟨g38,g39,g40⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [firstColumn,phase_at] using h38
  · simpa [firstColumn,phase_at] using h39
  · simpa [firstColumn,phase_at] using h40
  · simpa [firstColumn,phase_at] using h41
  · simpa [firstColumn,phase_at] using h42
  · simpa [secondColumn,phase_at] using g38
  · simpa [secondColumn,phase_at] using g39
  · simpa [secondColumn,phase_at] using g40
  · simp [secondColumn,phase_at,epoch_at,hB,
      show (1 : Fin 2).val=1 from rfl,
      show (41 : Fin 80).val=41 from rfl]
  · simp [secondColumn,phase_at,epoch_at,hB,
      show (1 : Fin 2).val=1 from rfl,
      show (42 : Fin 80).val=42 from rfl]

/-- The fixed first two coefficient columns do not themselves select the
free target high bits. A SAME third Link into a valid target forces the
four blocking ports. Every actual intermediate profile stays quantified. -/
theorem selected_columns_force_blocking_ports
    (B : Branches) (j : Fin 3) (hB : B j=(1 : Fin 2))
    (p q r : Profile) (x : Column)
    (hfirst : Link (donorProfile 0) (firstColumn B) p)
    (hsecond : Link p (secondColumn B) q)
    (hthird : Link q x r)
    (hr : ∀ i : Time, Valid i.val (r i)) :
    q (at80 j ⟨38,by omega⟩)=(⟨0,1,4⟩ : Port) ∧
    q (at80 j ⟨39,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
    q (at80 j ⟨40,by omega⟩)=(⟨0,0,8⟩ : Port) ∧
    q (at80 j ⟨41,by omega⟩)=(⟨0,1,0⟩ : Port) := by
  rcases zero_ports j with ⟨hp38,hp39,hp40,hp41⟩
  rcases selected_coefficients B j hB with
    ⟨ha38,ha39,ha40,ha41,ha42,hb38,hb39,hb40,hb41,hb42⟩
  have a38 := columnStopLinkAt (donorProfile 0) p (firstColumn B) hfirst j 38 (by omega)
  have a39 := columnStopLinkAt (donorProfile 0) p (firstColumn B) hfirst j 39 (by omega)
  have a40 := columnStopLinkAt (donorProfile 0) p (firstColumn B) hfirst j 40 (by omega)
  have a41 := columnStopLinkAt (donorProfile 0) p (firstColumn B) hfirst j 41 (by omega)
  have b38 := columnStopLinkAt p q (secondColumn B) hsecond j 38 (by omega)
  have b39 := columnStopLinkAt p q (secondColumn B) hsecond j 39 (by omega)
  have b40 := columnStopLinkAt p q (secondColumn B) hsecond j 40 (by omega)
  have b41 := columnStopLinkAt p q (secondColumn B) hsecond j 41 (by omega)
  have hf := two_columns_fields
    (p (at80 j ⟨38,by omega⟩)) (p (at80 j ⟨39,by omega⟩))
    (p (at80 j ⟨40,by omega⟩)) (p (at80 j ⟨41,by omega⟩))
    (q (at80 j ⟨38,by omega⟩)) (q (at80 j ⟨39,by omega⟩))
    (q (at80 j ⟨40,by omega⟩)) (q (at80 j ⟨41,by omega⟩))
    (by simpa only [hp38,ha38,ha39] using a38)
    (by simpa only [hp39,ha39,ha40] using a39)
    (by simpa only [hp40,ha40,ha41] using a40)
    (by simpa only [hp41,ha41,ha42] using a41)
    (by simpa only [hb38,hb39] using b38)
    (by simpa only [hb39,hb40] using b39)
    (by simpa only [hb40,hb41] using b40)
    (by simpa only [hb41,hb42] using b41)
    (hthird (at80 j ⟨38,by omega⟩)).1.2.1
    (hthird (at80 j ⟨39,by omega⟩)).1.2.1
    (hthird (at80 j ⟨40,by omega⟩)).1.2.1
    (hthird (at80 j ⟨41,by omega⟩)).1.2.1
  have c38 := columnStopLinkAt q r x hthird j 38 (by omega)
  have c39 := columnStopLinkAt q r x hthird j 39 (by omega)
  have c40 := columnStopLinkAt q r x hthird j 40 (by omega)
  rw [hf.1] at c38
  rw [hf.2.1] at c39
  rw [hf.2.2.1] at c40
  have hb := continuation_forces_bits
    (q (at80 j ⟨38,by omega⟩)).hi (q (at80 j ⟨40,by omega⟩)).hi
    (x (at80 j ⟨38,by omega⟩)) (x (at80 j ⟨39,by omega⟩))
    (x (at80 j ⟨40,by omega⟩)) (x (at80 j ⟨41,by omega⟩))
    (r (at80 j ⟨38,by omega⟩)) (r (at80 j ⟨39,by omega⟩))
    (r (at80 j ⟨40,by omega⟩))
    (hthird (at80 j ⟨38,by omega⟩)).1.2.1
    (hthird (at80 j ⟨40,by omega⟩)).1.2.1
    c38 c39 c40
    (hr (at80 j ⟨39,by omega⟩)).2.1
    (hr (at80 j ⟨40,by omega⟩)).2.1
  refine ⟨?_,hf.2.1,?_,hf.2.2.2⟩
  · simpa only [hb.1] using hf.1
  · simpa only [hb.2,Nat.sub_zero] using hf.2.2.1

/-- The selected first and second coefficient recipes cannot have two
more original Links into a valid target when an epoch selects B=1.
Unlike the recipe specialization, neither intermediate profile is fixed. -/
theorem selected_columns_no_four_link_continuation
    (B : Branches) (j : Fin 3) (hB : B j=(1 : Fin 2))
    (p q r s : Profile) (x y : Column)
    (hfirst : Link (donorProfile 0) (firstColumn B) p)
    (hsecond : Link p (secondColumn B) q)
    (hthird : Link q x r)
    (hfourth : Link r y s)
    (hs : ∀ i : Time, Valid i.val (s i)) : False := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  rcases selected_columns_force_blocking_ports B j hB p q r x
      hfirst hsecond hthird hr with ⟨h38,h39,h40,h41⟩
  exact four_port_two_link_obstruction j q r s x y
    h38 h39 h40 h41 hthird hfourth hs

#check @selected_columns_force_blocking_ports
#print axioms selected_columns_force_blocking_ports
#check @selected_columns_no_four_link_continuation
#print axioms selected_columns_no_four_link_continuation
end Rec0Rotation.CompactDonorBranchColumnObstruction
