import CompactDonorSecondWindow32
import CompactDonorFirstCarryRestrictions
import Lean.PrivateName

/-! Actual-donor entry to the second-column window32..40.
The three source bits are the supplied first profile's actual high fields.
Both Links, every profile, and every coefficient function remain the supplied
ones. Accepted donor head/port facts are reused without a new donor table. -/
namespace Rec0Rotation.CompactDonorSecondWindow32Actual
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstColumnThreeLinks
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorSecondWindow32
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "actual32PortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.port_eq))
macro "actual32Coefficients" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorFirstCarryRestrictions
    `Rec0Rotation.CompactDonorFirstCarryRestrictions.first_coefficients))
macro "actual32LinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondWindow32
    `Rec0Rotation.CompactDonorSecondWindow32.link_at))
macro "actual32ColumnAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondWindow32
    `Rec0Rotation.CompactDonorSecondWindow32.readColumn_at))
macro "actual32ProfileAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorSecondWindow32
    `Rec0Rotation.CompactDonorSecondWindow32.readProfile_at))
macro "actual32DonorAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.donor_at))
macro "actual32Head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.donorHead))
macro "actual32Heads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "actual32Ports" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))

private theorem local_first_ports (p : Nat → Port) (s36 s40 : Port)
    (f33 : Step 1 ⟨1,1,0⟩ 10 1 (p 33))
    (f34 : Step 2 ⟨0,0,5⟩ 1 6 (p 34))
    (f35 : Step 3 ⟨1,0,0⟩ 6 13 (p 35))
    (f36 : Step 0 s36 13 12 (p 36))
    (f37 : Step 1 ⟨1,1,0⟩ 12 6 (p 37))
    (f38 : Step 2 ⟨0,0,4⟩ 6 10 (p 38))
    (f39 : Step 3 ⟨1,1,0⟩ 10 2 (p 39))
    (f40 : Step 0 s40 2 2 (p 40))
    (hhi : ∀ n, 33≤n → n≤40 → (p n).hi≤1) :
    p 33=⟨1,0,0⟩ ∧
    p 34=⟨0,(p 34).hi,1+(p 34).hi⟩ ∧
    p 35=⟨0,0,0⟩ ∧
    p 36=⟨1,(p 36).hi,9-(p 36).hi⟩ ∧
    p 37=⟨1,1,0⟩ ∧
    p 38=⟨0,(p 38).hi,6+(p 38).hi⟩ ∧
    p 39=⟨1,1,0⟩ ∧
    p 40=⟨0,0,0⟩ := by
  have p33 : p 33=⟨1,0,0⟩ := by
    have hh:=hhi 33 (by omega) (by omega)
    have h:=f33
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 33) 1 0 0 (by omega) (by omega) (by omega)
  have p34 : p 34=⟨0,(p 34).hi,1+(p 34).hi⟩ := by
    have hh:=hhi 34 (by omega) (by omega)
    have h:=f34
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 34) 0 (p 34).hi (1+(p 34).hi)
      (by omega) rfl (by omega)
  have p35 : p 35=⟨0,0,0⟩ := by
    have hh:=hhi 35 (by omega) (by omega)
    have h:=f35
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 35) 0 0 0 (by omega) (by omega) (by omega)
  have p36 : p 36=⟨1,(p 36).hi,9-(p 36).hi⟩ := by
    have hh:=hhi 36 (by omega) (by omega)
    have h:=f36
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 36) 1 (p 36).hi (9-(p 36).hi)
      (by omega) rfl (by omega)
  have p37 : p 37=⟨1,1,0⟩ := by
    have hh:=hhi 37 (by omega) (by omega)
    have h:=f37
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 37) 1 1 0 (by omega) (by omega) (by omega)
  have p38 : p 38=⟨0,(p 38).hi,6+(p 38).hi⟩ := by
    have hh:=hhi 38 (by omega) (by omega)
    have h:=f38
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 38) 0 (p 38).hi (6+(p 38).hi)
      (by omega) rfl (by omega)
  have p39 : p 39=⟨1,1,0⟩ := by
    have hh:=hhi 39 (by omega) (by omega)
    have h:=f39
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 39) 1 1 0 (by omega) (by omega) (by omega)
  have p40 : p 40=⟨0,0,0⟩ := by
    have hh:=hhi 40 (by omega) (by omega)
    have h:=f40
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
    exact actual32PortEq (p 40) 0 0 0 (by omega) (by omega) (by omega)
  exact ⟨p33,p34,p35,p36,p37,p38,p39,p40⟩

private theorem stock_column (B : Branches) (j : Epoch) (r : Fin 80)
    (h32 : 32≤r.val) (h41 : r.val≤41) :
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) r.val =
      actual32Head r.val := by
  have h25 : r.val≠25 := by omega
  have h26 : r.val≠26 := by omega
  have h27 : r.val≠27 := by omega
  have h45 : r.val≠45 := by omega
  have hc:=actual32Coefficients B j r
  exact (actual32ColumnAt j
    (patchedColumn (fun _ => 1) B (donorColumn 0)) r).trans
      (by simpa only [if_neg h25,if_neg h26,if_neg h27,if_neg h45] using hc)

private theorem first_values (B : Branches) (j : Epoch) :
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 33=10 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 34=1 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 35=6 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 36=13 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 37=12 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 38=6 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 39=10 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 40=2 ∧
    readColumn j (patchedColumn (fun _ => 1) B (donorColumn 0)) 41=2 := by
  have h33:=(actual32Heads (⟨8,by omega⟩ : Fin 20)).1
  change actual32Head 33=10 at h33
  have h34:=(actual32Heads (⟨8,by omega⟩ : Fin 20)).2.1
  change actual32Head 34=1 at h34
  have h35:=(actual32Heads (⟨8,by omega⟩ : Fin 20)).2.2.1
  change actual32Head 35=6 at h35
  have h36:=(actual32Heads (⟨8,by omega⟩ : Fin 20)).2.2.2
  change actual32Head 36=13 at h36
  have h37:=(actual32Heads (⟨9,by omega⟩ : Fin 20)).1
  change actual32Head 37=12 at h37
  have h38:=(actual32Heads (⟨9,by omega⟩ : Fin 20)).2.1
  change actual32Head 38=6 at h38
  have h39:=(actual32Heads (⟨9,by omega⟩ : Fin 20)).2.2.1
  change actual32Head 39=10 at h39
  have h40:=(actual32Heads (⟨9,by omega⟩ : Fin 20)).2.2.2
  change actual32Head 40=2 at h40
  have h41:=(actual32Heads (⟨10,by omega⟩ : Fin 20)).1
  change actual32Head 41=2 at h41
  exact ⟨
    (stock_column B j ⟨33,by omega⟩
      (by
        change (32 : Nat) ≤ 33
        decide +kernel)
      (by
        change (33 : Nat) ≤ 41
        decide +kernel)).trans h33,
    (stock_column B j ⟨34,by omega⟩
      (by
        change (32 : Nat) ≤ 34
        decide +kernel)
      (by
        change (34 : Nat) ≤ 41
        decide +kernel)).trans h34,
    (stock_column B j ⟨35,by omega⟩
      (by
        change (32 : Nat) ≤ 35
        decide +kernel)
      (by
        change (35 : Nat) ≤ 41
        decide +kernel)).trans h35,
    (stock_column B j ⟨36,by omega⟩
      (by
        change (32 : Nat) ≤ 36
        decide +kernel)
      (by
        change (36 : Nat) ≤ 41
        decide +kernel)).trans h36,
    (stock_column B j ⟨37,by omega⟩
      (by
        change (32 : Nat) ≤ 37
        decide +kernel)
      (by
        change (37 : Nat) ≤ 41
        decide +kernel)).trans h37,
    (stock_column B j ⟨38,by omega⟩
      (by
        change (32 : Nat) ≤ 38
        decide +kernel)
      (by
        change (38 : Nat) ≤ 41
        decide +kernel)).trans h38,
    (stock_column B j ⟨39,by omega⟩
      (by
        change (32 : Nat) ≤ 39
        decide +kernel)
      (by
        change (39 : Nat) ≤ 41
        decide +kernel)).trans h39,
    (stock_column B j ⟨40,by omega⟩
      (by
        change (32 : Nat) ≤ 40
        decide +kernel)
      (by
        change (40 : Nat) ≤ 41
        decide +kernel)).trans h40,
    (stock_column B j ⟨41,by omega⟩
      (by
        change (32 : Nat) ≤ 41
        decide +kernel)
      (by
        change (41 : Nat) ≤ 41
        decide +kernel)).trans h41⟩

private theorem donor_at (j : Epoch) (r : Fin 80) :
    readProfile j (donorProfile 0) r.val=donorPort 0 r.val :=
  (actual32ProfileAt j (donorProfile 0) r).trans (actual32DonorAt j r)

private theorem first_port_values (j : Epoch) :
    readProfile j (donorProfile 0) 33=⟨1,1,0⟩ ∧
    readProfile j (donorProfile 0) 34=⟨0,0,5⟩ ∧
    readProfile j (donorProfile 0) 35=⟨1,0,0⟩ ∧
    readProfile j (donorProfile 0) 37=⟨1,1,0⟩ ∧
    readProfile j (donorProfile 0) 38=⟨0,0,4⟩ ∧
    readProfile j (donorProfile 0) 39=⟨1,1,0⟩ := by
  have h33:=(actual32Ports (⟨8,by omega⟩ : Fin 20)).1
  change donorPort 0 33=(⟨1,1,0⟩ : Port) at h33
  have h34:=(actual32Ports (⟨8,by omega⟩ : Fin 20)).2.1
  change donorPort 0 34=(⟨0,0,5⟩ : Port) at h34
  have h35:=(actual32Ports (⟨8,by omega⟩ : Fin 20)).2.2
  change donorPort 0 35=(⟨1,0,0⟩ : Port) at h35
  have h37:=(actual32Ports (⟨9,by omega⟩ : Fin 20)).1
  change donorPort 0 37=(⟨1,1,0⟩ : Port) at h37
  have h38:=(actual32Ports (⟨9,by omega⟩ : Fin 20)).2.1
  change donorPort 0 38=(⟨0,0,4⟩ : Port) at h38
  have h39:=(actual32Ports (⟨9,by omega⟩ : Fin 20)).2.2
  change donorPort 0 39=(⟨1,1,0⟩ : Port) at h39
  exact ⟨(donor_at j ⟨33,by omega⟩).trans h33,
    (donor_at j ⟨34,by omega⟩).trans h34,
    (donor_at j ⟨35,by omega⟩).trans h35,
    (donor_at j ⟨37,by omega⟩).trans h37,
    (donor_at j ⟨38,by omega⟩).trans h38,
    (donor_at j ⟨39,by omega⟩).trans h39⟩

/-- The full SourceWindow premise is forced by the actual donor Link.
The three bits name actual first-target high fields; no target is replaced. -/
theorem donor_source_window (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    ∃ a b c : Fin 2,
      a.val=(p (at80 j ⟨34,by omega⟩)).hi ∧
      b.val=(p (at80 j ⟨36,by omega⟩)).hi ∧
      c.val=(p (at80 j ⟨38,by omega⟩)).hi ∧
      SourceWindow a.val b.val c.val (readProfile j p) := by
  rcases first_values B j with ⟨c33,c34,c35,c36,c37,c38,c39,c40,c41⟩
  rcases first_port_values j with ⟨d33,d34,d35,d37,d38,d39⟩
  have hphase33 : ((⟨33,by omega⟩ : Fin 80).val%4)=1 := by
    change (33 : Nat) % 4 = 1
    decide +kernel
  have hphase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat) % 4 = 2
    decide +kernel
  have hphase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat) % 4 = 3
    decide +kernel
  have hphase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat) % 4 = 0
    decide +kernel
  have hphase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat) % 4 = 1
    decide +kernel
  have hphase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat) % 4 = 2
    decide +kernel
  have hphase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat) % 4 = 3
    decide +kernel
  have hphase40 : ((⟨40,by omega⟩ : Fin 80).val%4)=0 := by
    change (40 : Nat) % 4 = 0
    decide +kernel
  have f33 : Step 1 ⟨1,1,0⟩ 10 1 (readProfile j p 33) := by
    simpa only [hphase33,c33,c34,d33] using
      (actual32LinkAt _ _ _ hfirst j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl))
  have f34 : Step 2 ⟨0,0,5⟩ 1 6 (readProfile j p 34) := by
    simpa only [hphase34,c34,c35,d34] using
      (actual32LinkAt _ _ _ hfirst j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl))
  have f35 : Step 3 ⟨1,0,0⟩ 6 13 (readProfile j p 35) := by
    simpa only [hphase35,c35,c36,d35] using
      (actual32LinkAt _ _ _ hfirst j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl))
  have f36 : Step 0 (readProfile j (donorProfile 0) 36) 13 12
      (readProfile j p 36) := by
    simpa only [hphase36,c36,c37] using
      (actual32LinkAt _ _ _ hfirst j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl))
  have f37 : Step 1 ⟨1,1,0⟩ 12 6 (readProfile j p 37) := by
    simpa only [hphase37,c37,c38,d37] using
      (actual32LinkAt _ _ _ hfirst j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl))
  have f38 : Step 2 ⟨0,0,4⟩ 6 10 (readProfile j p 38) := by
    simpa only [hphase38,c38,c39,d38] using
      (actual32LinkAt _ _ _ hfirst j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl))
  have f39 : Step 3 ⟨1,1,0⟩ 10 2 (readProfile j p 39) := by
    simpa only [hphase39,c39,c40,d39] using
      (actual32LinkAt _ _ _ hfirst j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl))
  have f40 : Step 0 (readProfile j (donorProfile 0) 40) 2 2
      (readProfile j p 40) := by
    simpa only [hphase40,c40,c41] using
      (actual32LinkAt _ _ _ hfirst j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  have hp_hi : ∀ n, (readProfile j p n).hi≤1 := by
    intro n
    exact (hsecond (at80 j ⟨n%80,by omega⟩)).1.2.1
  obtain ⟨p33,p34,p35,p36,p37,p38,p39,p40⟩ :=
    local_first_ports (readProfile j p)
      (readProfile j (donorProfile 0) 36) (readProfile j (donorProfile 0) 40)
      f33 f34 f35 f36 f37 f38 f39 f40 (fun n _ _ => hp_hi n)
  have p32 : readProfile j p 32=⟨1,0,2⟩ :=
    (actual32ProfileAt j p ⟨32,by omega⟩).trans
      ((patched_second_first_carries B p q y hfirst hsecond hq j).2.1)
  let a : Fin 2 := ⟨(readProfile j p 34).hi,by have := hp_hi 34; omega⟩
  let b : Fin 2 := ⟨(readProfile j p 36).hi,by have := hp_hi 36; omega⟩
  let c : Fin 2 := ⟨(readProfile j p 38).hi,by have := hp_hi 38; omega⟩
  have ha : a.val=(p (at80 j ⟨34,by omega⟩)).hi :=
    congrArg Port.hi (actual32ProfileAt j p ⟨34,by omega⟩)
  have hb : b.val=(p (at80 j ⟨36,by omega⟩)).hi :=
    congrArg Port.hi (actual32ProfileAt j p ⟨36,by omega⟩)
  have hc : c.val=(p (at80 j ⟨38,by omega⟩)).hi :=
    congrArg Port.hi (actual32ProfileAt j p ⟨38,by omega⟩)
  exact ⟨a,b,c,ha,hb,hc,⟨p32,p33,p34,p35,p36,p37,p38,p39,p40⟩⟩

/-- The actual donor adapter feeds the existing complete window result.
Every field in WindowData belongs to the supplied second column and target. -/
theorem donor_second_window (B : Branches) (p q : Profile) (y : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hq : ∀ i : Time, Valid i.val (q i))
    (j : Epoch) :
    ∃ a b c : Fin 2,
      a.val=(p (at80 j ⟨34,by omega⟩)).hi ∧
      b.val=(p (at80 j ⟨36,by omega⟩)).hi ∧
      c.val=(p (at80 j ⟨38,by omega⟩)).hi ∧
      SourceWindow a.val b.val c.val (readProfile j p) ∧
      WindowData a.val b.val c.val (readColumn j y) (readProfile j q) := by
  obtain ⟨a,b,c,ha,hb,hc,hp⟩ :=
    donor_source_window B p q y hfirst hsecond hq j
  exact ⟨a,b,c,ha,hb,hc,hp,link_window p q y hsecond hq j a b c hp⟩

/-- One word B works for all three epochs of the supplied three-Link chain.
The last target r has no validity hypothesis. -/
theorem donor_three_links_window (x y z : Column) (p q r : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, ∃ a b c : Fin 2,
        a.val=(p (at80 j ⟨34,by omega⟩)).hi ∧
        b.val=(p (at80 j ⟨36,by omega⟩)).hi ∧
        c.val=(p (at80 j ⟨38,by omega⟩)).hi ∧
        SourceWindow a.val b.val c.val (readProfile j p) ∧
        WindowData a.val b.val c.val (readColumn j y) (readProfile j q) := by
  obtain ⟨B,hx,hp⟩:=donor_three_links_first_column x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  refine ⟨B,hx,hp,?_⟩
  intro j
  exact donor_second_window B p q y hf h1 (fun i => (h2 i).1) j

#print axioms donor_source_window
#print axioms donor_second_window
#print axioms donor_three_links_window
end Rec0Rotation.CompactDonorSecondWindow32Actual
