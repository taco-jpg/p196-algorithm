import CompactPeriodicHeadFootprint
import CompactExceptionalFlagWindows
import CompactRootPredecessor
import Lean.PrivateName

/-! Exact source-facing branch changes at the original zero-cut donor.
Each of the three eighty-step epochs has two independent branch parameters.
The operation preserves the same full Time240 source and every untouched
coefficient/port, including the time239-to0 edge. It changes both inward
carry fields where the original equations require that change. -/
namespace Rec0Rotation.CompactDonorBranchPatch
open W20Spatial W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Epoch := Fin 3
abbrev Bit := Fin 2
abbrev Branches := Epoch → Bit

def phase (i : Time) : Nat := i.val%80
def epoch (i : Time) : Epoch := ⟨i.val/80,by omega⟩
def at80 (j : Epoch) (r : Fin 80) : Time := ⟨80*j.val+r.val,by omega⟩
def donor : Profile := fun i => donorPort 0 i.val

def Anchors (x : Column) : Prop :=
  ∀ j : Epoch, x (at80 j 24)=14 ∧ x (at80 j 28)=9 ∧
    x (at80 j 44)=3 ∧ x (at80 j 46)=9

def patchedColumn (A B : Branches) (x : Column) : Column := fun i =>
  if phase i=25 then 6+2*(A (epoch i)).val
  else if phase i=26 then 12+5*(A (epoch i)).val
  else if phase i=27 then 9+5*(A (epoch i)).val
  else if phase i=45 then 4+5*(B (epoch i)).val
  else x i

def patchedProfile (A B : Branches) (q : Profile) : Profile := fun i =>
  if phase i=24 then ⟨1,(q i).hi,2+2*(A (epoch i)).val-(q i).hi⟩
  else if phase i=25 then ⟨0,(A (epoch i)).val,0⟩
  else if phase i=26 then ⟨1,(q i).hi,2+5*(A (epoch i)).val+(q i).hi⟩
  else if phase i=27 then ⟨(A (epoch i)).val,1,0⟩
  else if phase i=44 then ⟨0,(q i).hi,1+5*(B (epoch i)).val-(q i).hi⟩
  else if phase i=45 then ⟨(B (epoch i)).val,0,0⟩
  else q i

macro "branchOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "branchDonorPeriodic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.donor_port_periodic))
macro "branchPort24" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_24))
macro "branchPort25" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_25))
macro "branchPort26" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_26))
macro "branchPort27" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_27))
macro "branchPort44" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_44))
macro "branchPort45" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.port_45))

private theorem bit_cases (b : Bit) : b.val=0 ∨ b.val=1 := by omega

private theorem phase_at (j : Epoch) (r : Fin 80) :
    phase (at80 j r)=r.val := by
  dsimp only [phase,at80]
  omega

private theorem epoch_at (j : Epoch) (r : Fin 80) :
    epoch (at80 j r)=j := by
  apply Fin.ext
  dsimp only [epoch,at80]
  omega

private theorem at_phase (i : Time) (r : Fin 80) (h : phase i=r.val) :
    i=at80 (epoch i) r := by
  apply Fin.ext
  dsimp only [phase,epoch,at80] at *
  omega

private theorem phase_tick (i : Time) :
    phase (tick i)=(phase i+1)%80 := by
  dsimp only [phase,tick]
  omega

private theorem epoch_tick (i : Time) (h : phase i<79) :
    epoch (tick i)=epoch i := by
  apply Fin.ext
  dsimp only [phase,epoch,tick] at *
  omega

private theorem tick_at_phase (i : Time) (r : Fin 80)
    (h : phase i+1=r.val) :
    tick i=at80 (epoch i) r := by
  apply Fin.ext
  dsimp only [phase,epoch,at80,tick] at *
  omega

private theorem donor_phase (i : Time) :
    donor i=donorPort 0 (phase i) := by
  have h := branchDonorPeriodic 0 (i.val/80) (phase i)
  have he : 80*(i.val/80)+phase i=i.val := by
    dsimp only [phase]
    omega
  rw [he] at h
  exact h

private theorem donor_at (j : Epoch) (r : Fin 80) :
    donor (at80 j r)=donorPort 0 r.val := by
  rw [donor_phase,phase_at]

private theorem phase_four (i : Time) : i.val%4=(phase i)%4 := by
  dsimp only [phase]
  omega

private theorem twenty_four_steps (a b c : Bit) :
    Step 0 ⟨1,1,5⟩ 14 (6+2*a.val) ⟨1,b.val,2+2*a.val-b.val⟩ ∧
    Step 1 ⟨0,0,0⟩ (6+2*a.val) (12+5*a.val) ⟨0,a.val,0⟩ ∧
    Step 2 ⟨1,1,6⟩ (12+5*a.val) (9+5*a.val) ⟨1,c.val,2+5*a.val+c.val⟩ ∧
    Step 3 ⟨0,1,0⟩ (9+5*a.val) 9 ⟨a.val,1,0⟩ := by
  rcases bit_cases a with ha|ha <;>
    rcases bit_cases b with hb|hb <;>
    rcases bit_cases c with hc|hc <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ha,hb,hc]

private theorem forty_four_steps (a b : Bit) :
    Step 0 ⟨1,0,4⟩ 3 (4+5*a.val) ⟨0,b.val,1+5*a.val-b.val⟩ ∧
    Step 1 ⟨1,0,0⟩ (4+5*a.val) 9 ⟨a.val,0,0⟩ := by
  rcases bit_cases a with ha|ha <;>
    rcases bit_cases b with hb|hb <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ha,hb]

private theorem patched_valid (A B : Branches) (q : Profile)
    (hq : ∀ i : Time, Valid i.val (q i)) :
    ∀ i : Time, Valid i.val (patchedProfile A B q i) := by
  intro i
  have ha : (A (epoch i)).val≤1 := by omega
  have hb : (B (epoch i)).val≤1 := by omega
  have hc := (hq i).2.1
  by_cases h24 : phase i=24
  · have h2 : i.val%2=0 := by dsimp only [phase] at h24; omega
    simp [patchedProfile,h24,Valid,Legal,clock,h2] <;> omega
  by_cases h25 : phase i=25
  · simp [patchedProfile,h25,Valid,Legal,clock] <;> omega
  by_cases h26 : phase i=26
  · have h2 : i.val%2=0 := by dsimp only [phase] at h26; omega
    simp [patchedProfile,h26,Valid,Legal,clock,h2] <;> omega
  by_cases h27 : phase i=27
  · simp [patchedProfile,h27,Valid,Legal,clock] <;> omega
  by_cases h44 : phase i=44
  · have h2 : i.val%2=0 := by dsimp only [phase] at h44; omega
    simp [patchedProfile,h44,Valid,Legal,clock,h2] <;> omega
  by_cases h45 : phase i=45
  · simp [patchedProfile,h45,Valid,Legal,clock] <;> omega
  simpa [patchedProfile,h24,h25,h26,h27,h44,h45] using hq i

private theorem patched_link (A B : Branches) (x : Column) (q : Profile)
    (h : Link donor x q) (hq : ∀ i : Time, Valid i.val (q i))
    (hx : Anchors x) :
    Link donor (patchedColumn A B x) (patchedProfile A B q) := by
  intro i
  have ht := phase_tick i
  have hp : phase i<80 := by dsimp only [phase]; omega
  have hfour := phase_four i
  have hd := donor_phase i
  by_cases h24 : phase i=24
  · have hn : phase (tick i)=25 := by omega
    have he := epoch_tick i (by omega)
    have ha : x i=14 := by
      rw [at_phase i 24 h24]
      exact (hx (epoch i)).1
    have hs := (twenty_four_steps (A (epoch i))
      ⟨(q i).hi,by have hh := (hq i).2.1; omega⟩ 0).1
    apply (branchOriginalPhase i.val _ _ _ _).mpr
    simpa [patchedColumn,patchedProfile,h24,hn,he,ha,hd,hfour,
      branchPort24] using hs
  by_cases h25 : phase i=25
  · have hn : phase (tick i)=26 := by omega
    have he := epoch_tick i (by omega)
    have hs := (twenty_four_steps (A (epoch i)) 0 0).2.1
    apply (branchOriginalPhase i.val _ _ _ _).mpr
    simpa [patchedColumn,patchedProfile,h25,hn,he,hd,hfour,
      branchPort25] using hs
  by_cases h26 : phase i=26
  · have hn : phase (tick i)=27 := by omega
    have he := epoch_tick i (by omega)
    have hs := (twenty_four_steps (A (epoch i)) 0
      ⟨(q i).hi,by have hh := (hq i).2.1; omega⟩).2.2.1
    apply (branchOriginalPhase i.val _ _ _ _).mpr
    simpa [patchedColumn,patchedProfile,h26,hn,he,hd,hfour,
      branchPort26] using hs
  by_cases h27 : phase i=27
  · have hn : phase (tick i)=28 := by omega
    have ha : x (tick i)=9 := by
      rw [tick_at_phase i 28 (by omega)]
      exact (hx (epoch i)).2.1
    have hs := (twenty_four_steps (A (epoch i)) 0 0).2.2.2
    apply (branchOriginalPhase i.val _ _ _ _).mpr
    simpa [patchedColumn,patchedProfile,h27,hn,ha,hd,hfour,
      branchPort27] using hs
  by_cases h44 : phase i=44
  · have hn : phase (tick i)=45 := by omega
    have he := epoch_tick i (by omega)
    have ha : x i=3 := by
      rw [at_phase i 44 h44]
      exact (hx (epoch i)).2.2.1
    have hs := (forty_four_steps (B (epoch i))
      ⟨(q i).hi,by have hh := (hq i).2.1; omega⟩).1
    apply (branchOriginalPhase i.val _ _ _ _).mpr
    simpa [patchedColumn,patchedProfile,h44,hn,he,ha,hd,hfour,
      branchPort44] using hs
  by_cases h45 : phase i=45
  · have hn : phase (tick i)=46 := by omega
    have ha : x (tick i)=9 := by
      rw [tick_at_phase i 46 (by omega)]
      exact (hx (epoch i)).2.2.2
    have hs := (forty_four_steps (B (epoch i)) 0).2
    apply (branchOriginalPhase i.val _ _ _ _).mpr
    simpa [patchedColumn,patchedProfile,h45,hn,ha,hd,hfour,
      branchPort45] using hs
  have hn25 : phase (tick i)≠25 := by omega
  have hn26 : phase (tick i)≠26 := by omega
  have hn27 : phase (tick i)≠27 := by omega
  have hn45 : phase (tick i)≠45 := by omega
  simpa [patchedColumn,patchedProfile,h24,h25,h26,h27,h44,h45,
    hn25,hn26,hn27,hn45] using h i

/-- Both branch choices in each epoch construct a SAME-source original Link.
Only four fixed actual head anchors are required from the supplied Link.
The target remains Valid; no canonical carry is selected. -/
theorem donor_branch_patch (A B : Branches) (x : Column) (q : Profile)
    (h : Link donor x q) (hq : ∀ i : Time, Valid i.val (q i))
    (hx : Anchors x) :
    Link donor (patchedColumn A B x) (patchedProfile A B q) ∧
      ∀ i : Time, Valid i.val (patchedProfile A B q i) :=
  ⟨patched_link A B x q h hq hx,patched_valid A B q hq⟩

/-- The operation leaves every coefficient and port outside the stated
original-time windows unchanged, including the cyclic seam. -/
theorem patch_support (A B : Branches) (x : Column) (q : Profile) :
    (∀ i : Time, phase i≠25 → phase i≠26 → phase i≠27 → phase i≠45 →
      patchedColumn A B x i=x i) ∧
    (∀ i : Time, phase i≠24 → phase i≠25 → phase i≠26 → phase i≠27 →
      phase i≠44 → phase i≠45 → patchedProfile A B q i=q i) := by
  constructor
  · intro i h25 h26 h27 h45
    simp [patchedColumn,h25,h26,h27,h45]
  · intro i h24 h25 h26 h27 h44 h45
    simp [patchedProfile,h24,h25,h26,h27,h44,h45]

/-- Replacing the two branch words twice retains only the last choices.
In particular the free even inward high carries are not overwritten. -/
theorem patch_overwrite (A B A' B' : Branches) (x : Column) (q : Profile) :
    patchedColumn A B (patchedColumn A' B' x)=patchedColumn A B x ∧
    patchedProfile A B (patchedProfile A' B' q)=patchedProfile A B q := by
  constructor
  · funext i
    by_cases h25 : phase i=25
    · simp [patchedColumn,h25]
    by_cases h26 : phase i=26
    · simp [patchedColumn,h26]
    by_cases h27 : phase i=27
    · simp [patchedColumn,h27]
    by_cases h45 : phase i=45
    · simp [patchedColumn,h45]
    simp [patchedColumn,h25,h26,h27,h45]
  · funext i
    by_cases h24 : phase i=24
    · simp [patchedProfile,h24]
    by_cases h25 : phase i=25
    · simp [patchedProfile,h25]
    by_cases h26 : phase i=26
    · simp [patchedProfile,h26]
    by_cases h27 : phase i=27
    · simp [patchedProfile,h27]
    by_cases h44 : phase i=44
    · simp [patchedProfile,h44]
    by_cases h45 : phase i=45
    · simp [patchedProfile,h45]
    simp [patchedProfile,h24,h25,h26,h27,h44,h45]

def SelectedHeads (A B : Branches) (x : Column) : Prop :=
  ∀ j : Epoch, x (at80 j 25)=6+2*(A j).val ∧
    x (at80 j 26)=12+5*(A j).val ∧
    x (at80 j 27)=9+5*(A j).val ∧
    x (at80 j 45)=4+5*(B j).val

private theorem column_fixed (A B : Branches) (x : Column)
    (h : SelectedHeads A B x) : patchedColumn A B x=x := by
  funext i
  by_cases h25 : phase i=25
  · have hx : x i=6+2*(A (epoch i)).val := by
      simpa only [← at_phase i 25 h25] using (h (epoch i)).1
    simpa [patchedColumn,h25] using hx.symm
  by_cases h26 : phase i=26
  · have hx : x i=12+5*(A (epoch i)).val := by
      simpa only [← at_phase i 26 h26] using (h (epoch i)).2.1
    simpa [patchedColumn,h26] using hx.symm
  by_cases h27 : phase i=27
  · have hx : x i=9+5*(A (epoch i)).val := by
      simpa only [← at_phase i 27 h27] using (h (epoch i)).2.2.1
    simpa [patchedColumn,h27] using hx.symm
  by_cases h45 : phase i=45
  · have hx : x i=4+5*(B (epoch i)).val := by
      simpa only [← at_phase i 45 h45] using (h (epoch i)).2.2.2
    simpa [patchedColumn,h45] using hx.symm
  simp [patchedColumn,h25,h26,h27,h45]

private theorem target_unique (t : Nat) (p q r : Port) (x y : Nat)
    (h : Step t p x y q) (h' : Step t p x y r) (hh : q.hi=r.hi) :
    q=r := by
  rcases h with ⟨hp,hx,hy,hl,hhi,he,hb⟩
  rcases h' with ⟨hp',hx',hy',hl',hhi',he',hb'⟩
  have hlo : q.lo=r.lo := hl.symm.trans hl'
  have hd : q.delay=r.delay := by
    rw [hh] at hb
    by_cases ha : advance t=1
    · simp only [W20Spatial.Bind,ha,↓reduceIte] at hb hb'
      omega
    by_cases hg : clock t=0
    · simp only [W20Spatial.Bind,ha,hg,↓reduceIte] at hb hb'
      omega
    · simp only [W20Spatial.Bind,ha,hg,↓reduceIte] at hb hb'
      omega
  cases q
  cases r
  simp only [Port.mk.injEq]
  exact ⟨hlo,hh,hd⟩

private theorem odd_target_unique (t : Nat) (p q r : Port) (x y : Nat)
    (ht : t%2≠0) (h : Step t p x y q) (h' : Step t p x y r) :
    q=r := by
  have hsave := h
  have hsave' := h'
  rcases h with ⟨hp,hx,hy,hl,hhi,he,hb⟩
  rcases h' with ⟨hp',hx',hy',hl',hhi',he',hb'⟩
  have h4 : t%4≠0 := by omega
  simp only [Emit,clock,advance,ht,h4,↓reduceIte] at he he'
  have hmq := Nat.mod_add_div (x+q.hi) 10
  have hmr := Nat.mod_add_div (x+r.hi) 10
  have hh : q.hi=r.hi := by omega
  exact target_unique t p q r x y hsave hsave' hh

private theorem even_high_preserved (A B : Branches) (q : Profile)
    (i : Time) (hi : i.val%2=0) :
    (patchedProfile A B q i).hi=(q i).hi := by
  have h25 : phase i≠25 := by dsimp only [phase]; omega
  have h27 : phase i≠27 := by dsimp only [phase]; omega
  have h45 : phase i≠45 := by dsimp only [phase]; omega
  by_cases h24 : phase i=24
  · simp [patchedProfile,h24]
  by_cases h26 : phase i=26
  · simp [patchedProfile,h26]
  by_cases h44 : phase i=44
  · simp [patchedProfile,h44]
  simp [patchedProfile,h24,h25,h26,h27,h44,h45]

/-- For the SAME actual head choices, the displayed port formulas are
necessary as well as sufficient. Both actual high carries at even sites
remain the supplied fields; no independent target is substituted. -/
theorem patch_complete (A B : Branches) (x : Column) (q : Profile)
    (h : Link donor x q) (hq : ∀ i : Time, Valid i.val (q i))
    (ha : Anchors x) (hs : SelectedHeads A B x) :
    patchedColumn A B x=x ∧ patchedProfile A B q=q := by
  have hx := column_fixed A B x hs
  refine ⟨hx,?_⟩
  have hp : Link donor x (patchedProfile A B q) := by
    simpa only [hx] using patched_link A B x q h hq ha
  funext i
  by_cases hi : i.val%2=0
  · exact target_unique i.val (donor i) (patchedProfile A B q i) (q i)
      (x i) (x (tick i)) (hp i) (h i) (even_high_preserved A B q i hi)
  · exact odd_target_unique i.val (donor i) (patchedProfile A B q i) (q i)
      (x i) (x (tick i)) hi (hp i) (h i)

#print axioms donor_branch_patch
#print axioms patch_support
#print axioms patch_overwrite
#print axioms patch_complete
end Rec0Rotation.CompactDonorBranchPatch
