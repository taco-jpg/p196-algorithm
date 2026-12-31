import CompactDonorEscapeFourColumns
import Lean.PrivateName

/-! A continuation barrier for the actual escaped second profile.
All later columns and full profiles remain arbitrary. The local proof
retains the intermediate high fields and the coefficient9 boundary case.
No claim is made for another second target or another donor-side recipe. -/
namespace Rec0Rotation.CompactDonorEscapeSecondBarrier
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSecondBranchPatch
open Rec0Rotation.CompactDonorThirdBranchPatch
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "secondBarrierDonorTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeFourColumns
    `Rec0Rotation.CompactDonorEscapeFourColumns.donor_two_at))

macro "secondBarrierSource" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeFourColumns
    `Rec0Rotation.CompactDonorEscapeFourColumns.third_source_window))

-- P196_SECOND_BARRIER_DIAGNOSTIC 00: before first private proof
#check profileTwo

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .writeNew
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 00: before first private proof\n"
    diagnosticHandle.flush) : IO Unit)

private theorem profile_two_before40 (i : Time) (h : phase80 i<40) :
    profileTwo i=donorProfile 2 i := by
  have h40 : phase80 i≠40 := by omega
  have h41 : phase80 i≠41 := by omega
  have h42 : phase80 i≠42 := by omega
  have h43 : phase80 i≠43 := by omega
  have h44 : phase80 i≠44 := by omega
  have h45 : phase80 i≠45 := by omega
  have h46 : phase80 i≠46 := by omega
  have h47 : phase80 i≠47 := by omega
  have h48 : phase80 i≠48 := by omega
  simp only [Rec0Rotation.CompactDonorEscapeFourColumns.profileTwo,
    Rec0Rotation.CompactDonorThirdBranchPatch.retargetedProfile,
    Rec0Rotation.CompactDonorSecondBranchPatch.innerProfile,
    h40,h41,h42,h43,h44,h45,h46,h47,h48,ite_false]

-- P196_SECOND_BARRIER_DIAGNOSTIC 01: after profile_two_before40
#check profile_two_before40

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 01: after profile_two_before40\n"
    diagnosticHandle.flush) : IO Unit)

private theorem profile_two_34 :
    profileTwo (⟨34,by omega⟩ : Time)=(⟨0,0,7⟩ : Port) := by
  have hd := secondBarrierDonorTwo (⟨34,by omega⟩ : Time) 34 (by omega) (by rfl)
  have hz := fourZeroPorts (⟨2,by omega⟩ : Fin 10)
  change donorProfile 2 (⟨34,by omega⟩ : Time)=donorPort 0 42 at hd
  change donorPort 0 42=(⟨0,0,7⟩ : Port) at hz
  have hp := hd.trans hz
  exact (profile_two_before40 (⟨34,by omega⟩ : Time)
    (by
      change (34 : Nat)%80<40
      omega)).trans hp

-- P196_SECOND_BARRIER_DIAGNOSTIC 02: after profile_two_34
#check profile_two_34

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 02: after profile_two_34\n"
    diagnosticHandle.flush) : IO Unit)

private theorem profile_two_35 :
    profileTwo (⟨35,by omega⟩ : Time)=(⟨0,1,0⟩ : Port) := by
  have hd := secondBarrierDonorTwo (⟨35,by omega⟩ : Time) 35 (by omega) (by rfl)
  have hz := fourZeroPorts (⟨3,by omega⟩ : Fin 10)
  change donorProfile 2 (⟨35,by omega⟩ : Time)=donorPort 0 43 at hd
  change donorPort 0 43=(⟨0,1,0⟩ : Port) at hz
  have hp := hd.trans hz
  exact (profile_two_before40 (⟨35,by omega⟩ : Time)
    (by
      change (35 : Nat)%80<40
      omega)).trans hp

-- P196_SECOND_BARRIER_DIAGNOSTIC 03: after profile_two_35
#check profile_two_35

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 03: after profile_two_35\n"
    diagnosticHandle.flush) : IO Unit)

private theorem delete_linear (t : Nat) (p q : Port) (x y : Nat)
    (h : Step t p x y q)
    (hc : W20ScalarT240.clock t=1) (ha : W20ScalarT240.advance t=1) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay≤9 ∧ x≤18 ∧ y≤18 ∧ q.lo≤1 ∧
    x+p.lo=10*q.lo+p.delay ∧
    x+q.hi+q.delay=10*p.hi+y ∧
    10*p.hi≤x+q.hi ∧ x+q.hi≤10*p.hi+9 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,hc,ha] at h
  omega

-- P196_SECOND_BARRIER_DIAGNOSTIC 04: after delete_linear
#check delete_linear

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 04: after delete_linear\n"
    diagnosticHandle.flush) : IO Unit)

private theorem grow_linear (t : Nat) (p q : Port) (x y : Nat)
    (h : Step t p x y q)
    (hc : W20ScalarT240.clock t=1) (ha : W20ScalarT240.advance t=0) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay≤9 ∧ x≤18 ∧ y≤18 ∧ q.lo≤1 ∧
    q.delay≤9 ∧ x+p.lo+p.delay=10*q.lo+y ∧
    x+q.hi=10*p.hi+q.delay ∧
    10*q.lo≤x+p.lo ∧ x+p.lo≤10*q.lo+9 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,hc,ha] at h
  omega

-- P196_SECOND_BARRIER_DIAGNOSTIC 05: after grow_linear
#check grow_linear

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 05: after grow_linear\n"
    diagnosticHandle.flush) : IO Unit)

private theorem odd_linear (t : Nat) (p q : Port) (x y : Nat)
    (h : Step t p x y q)
    (hc : W20ScalarT240.clock t=0) (ha : W20ScalarT240.advance t=0) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay=0 ∧ x≤18 ∧ y≤18 ∧ q.lo≤1 ∧
    q.delay=0 ∧ 2*x+p.lo+q.hi=10*q.lo+10*p.hi+y ∧
    10*q.lo≤x+p.lo ∧ x+p.lo≤10*q.lo+9 ∧
    10*p.hi≤x+q.hi ∧ x+q.hi≤10*p.hi+9 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,hc,ha] at h
  omega

-- P196_SECOND_BARRIER_DIAGNOSTIC 06: after odd_linear
#check odd_linear

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 06: after odd_linear\n"
    diagnosticHandle.flush) : IO Unit)

private theorem first_local_readout
    (p34 p35 p36 p37 p38 p39 p40 : Port)
    (x34 x35 x36 x37 x38 x39 x40 x41 : Nat)
    (h34 : Step 34 ⟨0,0,7⟩ x34 x35 p34)
    (h35 : Step 35 ⟨0,1,0⟩ x35 x36 p35)
    (h36 : Step 36 ⟨1,0,4⟩ x36 x37 p36)
    (h37 : Step 37 ⟨1,0,0⟩ x37 x38 p37)
    (h38 : Step 38 ⟨0,1,4⟩ x38 x39 p38)
    (h39 : Step 39 ⟨1,1,0⟩ x39 x40 p39)
    (h40 : Step 40 ⟨0,0,4⟩ x40 x41 p40)
    (hh34 : p34.hi≤1) (hh35 : p35.hi≤1) (hh36 : p36.hi≤1)
    (hh37 : p37.hi≤1) (hh38 : p38.hi≤1) (hh39 : p39.hi≤1)
    (hh40 : p40.hi≤1) :
    p34.delay+p34.lo=4+p34.hi ∧ p35.lo=1 ∧ p35.hi=1 ∧
    p36.lo=0 ∧ p36.delay+p36.hi=5 ∧ p37.hi=0 := by
  have l34 := grow_linear 34 ⟨0,0,7⟩ p34 x34 x35 h34 rfl rfl
  have l35 := odd_linear 35 ⟨0,1,0⟩ p35 x35 x36 h35 rfl rfl
  have l36 := delete_linear 36 ⟨1,0,4⟩ p36 x36 x37 h36 rfl rfl
  have l37 := odd_linear 37 ⟨1,0,0⟩ p37 x37 x38 h37 rfl rfl
  have l38 := grow_linear 38 ⟨0,1,4⟩ p38 x38 x39 h38 rfl rfl
  have l39 := odd_linear 39 ⟨1,1,0⟩ p39 x39 x40 h39 rfl rfl
  have l40 := delete_linear 40 ⟨0,0,4⟩ p40 x40 x41 h40 rfl rfl
  change (0 : Nat)≤1 ∧ 0≤1 ∧ 7≤9 ∧ x34≤18 ∧ x35≤18 ∧ p34.lo≤1 ∧
    p34.delay≤9 ∧ x34+0+7=10*p34.lo+x35 ∧
    x34+p34.hi=10*0+p34.delay ∧
    10*p34.lo≤x34+0 ∧ x34+0≤10*p34.lo+9 at l34
  change (0 : Nat)≤1 ∧ 1≤1 ∧ 0=0 ∧ x35≤18 ∧ x36≤18 ∧ p35.lo≤1 ∧
    p35.delay=0 ∧ 2*x35+0+p35.hi=10*p35.lo+10*1+x36 ∧
    10*p35.lo≤x35+0 ∧ x35+0≤10*p35.lo+9 ∧
    10*1≤x35+p35.hi ∧ x35+p35.hi≤10*1+9 at l35
  change (1 : Nat)≤1 ∧ 0≤1 ∧ 4≤9 ∧ x36≤18 ∧ x37≤18 ∧ p36.lo≤1 ∧
    x36+1=10*p36.lo+4 ∧ x36+p36.hi+p36.delay=10*0+x37 ∧
    10*0≤x36+p36.hi ∧ x36+p36.hi≤10*0+9 at l36
  change (1 : Nat)≤1 ∧ 0≤1 ∧ 0=0 ∧ x37≤18 ∧ x38≤18 ∧ p37.lo≤1 ∧
    p37.delay=0 ∧ 2*x37+1+p37.hi=10*p37.lo+10*0+x38 ∧
    10*p37.lo≤x37+1 ∧ x37+1≤10*p37.lo+9 ∧
    10*0≤x37+p37.hi ∧ x37+p37.hi≤10*0+9 at l37
  change (0 : Nat)≤1 ∧ 1≤1 ∧ 4≤9 ∧ x38≤18 ∧ x39≤18 ∧ p38.lo≤1 ∧
    p38.delay≤9 ∧ x38+0+4=10*p38.lo+x39 ∧
    x38+p38.hi=10*1+p38.delay ∧
    10*p38.lo≤x38+0 ∧ x38+0≤10*p38.lo+9 at l38
  change (1 : Nat)≤1 ∧ 1≤1 ∧ 0=0 ∧ x39≤18 ∧ x40≤18 ∧ p39.lo≤1 ∧
    p39.delay=0 ∧ 2*x39+1+p39.hi=10*p39.lo+10*1+x40 ∧
    10*p39.lo≤x39+1 ∧ x39+1≤10*p39.lo+9 ∧
    10*1≤x39+p39.hi ∧ x39+p39.hi≤10*1+9 at l39
  change (0 : Nat)≤1 ∧ 0≤1 ∧ 4≤9 ∧ x40≤18 ∧ x41≤18 ∧ p40.lo≤1 ∧
    x40+0=10*p40.lo+4 ∧ x40+p40.hi+p40.delay=10*0+x41 ∧
    10*0≤x40+p40.hi ∧ x40+p40.hi≤10*0+9 at l40
  clear h34 h35 h36 h37 h38 h39 h40
  have hx36 : x36=3 := by
    clear l34 l35 l37 l38 l39 l40 hh34 hh35 hh37 hh38 hh39 hh40
    omega
  have hx35 : x35=11 := by
    clear l34 l36 l37 l38 l39 l40 hh34 hh36 hh37 hh38 hh39 hh40
    omega
  have hx34 : x34=4 := by
    clear l35 l36 l37 l38 l39 l40 hh35 hh36 hh37 hh38 hh39 hh40 hx36
    omega
  have hx40 : x40=4 := by
    clear l34 l35 l36 l37 l38 l39 hh34 hh35 hh36 hh37 hh38 hh39 hx36 hx35 hx34
    omega
  have hx39 : x39=11 := by
    clear l34 l35 l36 l37 l38 l40 hh34 hh35 hh36 hh37 hh38 hh40 hx36 hx35 hx34
    omega
  have hx38 : x38=17 := by
    clear l34 l35 l36 l37 l39 l40 hh34 hh35 hh36 hh37 hh39 hh40 hx36 hx35 hx34 hx40
    omega
  have hx37 : x37=8 := by
    clear l34 l35 l36 l38 l39 l40 hh34 hh35 hh36 hh38 hh39 hh40 hx36 hx35 hx34 hx40 hx39
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · clear l35 l36 l37 l38 l39 l40 hh35 hh36 hh37 hh38 hh39 hh40 hx36 hx35 hx40 hx39 hx38 hx37
    omega
  · clear l34 l36 l37 l38 l39 l40 hh34 hh36 hh37 hh38 hh39 hh40 hx36 hx34 hx40 hx39 hx38 hx37
    omega
  · clear l34 l36 l37 l38 l39 l40 hh34 hh36 hh37 hh38 hh39 hh40 hx34 hx40 hx39 hx38 hx37
    omega
  · clear l34 l35 l37 l38 l39 l40 hh34 hh35 hh37 hh38 hh39 hh40 hx35 hx34 hx40 hx39 hx38 hx37
    omega
  · clear l34 l35 l37 l38 l39 l40 hh34 hh35 hh37 hh38 hh39 hh40 hx35 hx34 hx40 hx39 hx38
    omega
  · clear l34 l35 l36 l38 l39 l40 hh34 hh35 hh36 hh38 hh39 hh40 hx36 hx35 hx34 hx40 hx39
    omega

-- P196_SECOND_BARRIER_DIAGNOSTIC 07: after first_local_readout
#check first_local_readout

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 07: after first_local_readout\n"
    diagnosticHandle.flush) : IO Unit)

private theorem local_two_link_barrier
    (p q r : Profile) (x y : Column)
    (h1 : Link p x q) (h2 : Link q y r)
    (h34 : (p (⟨34,by omega⟩ : Time)).delay+
      (p (⟨34,by omega⟩ : Time)).lo=
      4+(p (⟨34,by omega⟩ : Time)).hi)
    (h35l : (p (⟨35,by omega⟩ : Time)).lo=1)
    (h35h : (p (⟨35,by omega⟩ : Time)).hi=1)
    (h36l : (p (⟨36,by omega⟩ : Time)).lo=0)
    (h36 : (p (⟨36,by omega⟩ : Time)).delay+
      (p (⟨36,by omega⟩ : Time)).hi=5)
    (h37h : (p (⟨37,by omega⟩ : Time)).hi=0) : False := by
  have s34 := h1 (⟨34,by decide +kernel⟩ : Time)
  change Step 34 (p ⟨34,by decide +kernel⟩) (x ⟨34,by decide +kernel⟩)
    (x ⟨35,by decide +kernel⟩) (q ⟨34,by decide +kernel⟩) at s34
  have s35 := h1 (⟨35,by decide +kernel⟩ : Time)
  change Step 35 (p ⟨35,by decide +kernel⟩) (x ⟨35,by decide +kernel⟩)
    (x ⟨36,by decide +kernel⟩) (q ⟨35,by decide +kernel⟩) at s35
  have s36 := h1 (⟨36,by decide +kernel⟩ : Time)
  change Step 36 (p ⟨36,by decide +kernel⟩) (x ⟨36,by decide +kernel⟩)
    (x ⟨37,by decide +kernel⟩) (q ⟨36,by decide +kernel⟩) at s36
  have s37 := h1 (⟨37,by decide +kernel⟩ : Time)
  change Step 37 (p ⟨37,by decide +kernel⟩) (x ⟨37,by decide +kernel⟩)
    (x ⟨38,by decide +kernel⟩) (q ⟨37,by decide +kernel⟩) at s37
  have t34 := h2 (⟨34,by decide +kernel⟩ : Time)
  change Step 34 (q ⟨34,by decide +kernel⟩) (y ⟨34,by decide +kernel⟩)
    (y ⟨35,by decide +kernel⟩) (r ⟨34,by decide +kernel⟩) at t34
  have t35 := h2 (⟨35,by decide +kernel⟩ : Time)
  change Step 35 (q ⟨35,by decide +kernel⟩) (y ⟨35,by decide +kernel⟩)
    (y ⟨36,by decide +kernel⟩) (r ⟨35,by decide +kernel⟩) at t35
  have t36 := h2 (⟨36,by decide +kernel⟩ : Time)
  change Step 36 (q ⟨36,by decide +kernel⟩) (y ⟨36,by decide +kernel⟩)
    (y ⟨37,by decide +kernel⟩) (r ⟨36,by decide +kernel⟩) at t36
  have l34 := grow_linear 34 (p ⟨34,by decide +kernel⟩) (q ⟨34,by decide +kernel⟩)
    (x ⟨34,by decide +kernel⟩) (x ⟨35,by decide +kernel⟩) s34 rfl rfl
  have l35 := odd_linear 35 (p ⟨35,by decide +kernel⟩) (q ⟨35,by decide +kernel⟩)
    (x ⟨35,by decide +kernel⟩) (x ⟨36,by decide +kernel⟩) s35 rfl rfl
  have l36 := delete_linear 36 (p ⟨36,by decide +kernel⟩) (q ⟨36,by decide +kernel⟩)
    (x ⟨36,by decide +kernel⟩) (x ⟨37,by decide +kernel⟩) s36 rfl rfl
  have l37 := odd_linear 37 (p ⟨37,by decide +kernel⟩) (q ⟨37,by decide +kernel⟩)
    (x ⟨37,by decide +kernel⟩) (x ⟨38,by decide +kernel⟩) s37 rfl rfl
  have m34 := grow_linear 34 (q ⟨34,by decide +kernel⟩) (r ⟨34,by decide +kernel⟩)
    (y ⟨34,by decide +kernel⟩) (y ⟨35,by decide +kernel⟩) t34 rfl rfl
  have m35 := odd_linear 35 (q ⟨35,by decide +kernel⟩) (r ⟨35,by decide +kernel⟩)
    (y ⟨35,by decide +kernel⟩) (y ⟨36,by decide +kernel⟩) t35 rfl rfl
  have m36 := delete_linear 36 (q ⟨36,by decide +kernel⟩) (r ⟨36,by decide +kernel⟩)
    (y ⟨36,by decide +kernel⟩) (y ⟨37,by decide +kernel⟩) t36 rfl rfl
  clear s34 s35 s36 s37 t34 t35 t36 h1 h2
  have bq34 := m34.2.1
  have bq35 := m35.2.1
  have bq36 := m36.2.1
  have upper35 : x (⟨35,by decide +kernel⟩ : Time)≤14 := by
    clear h35l h35h h36l h36 h37h l35 l36 l37 m34 m35 m36 bq34 bq35 bq36
    omega
  have h36h : (p (⟨36,by decide +kernel⟩ : Time)).hi=0 := by
    clear h34 h37h l34 l37 m34 m35 m36 bq34
    have cap36 := l36.2.1
    have bit36 : (p (⟨36,by decide +kernel⟩ : Time)).hi=0 ∨ (p (⟨36,by decide +kernel⟩ : Time)).hi=1 := by
      clear h35l h35h h36l h36 l35 l36 bq35 bq36 upper35
      omega
    rcases bit36 with hz | ho
    · exact hz
    · have large36 : x (⟨36,by decide +kernel⟩ : Time)=14 := by
        clear l35 h35l h35h bq35 upper35
        omega
      have large35 : x (⟨35,by decide +kernel⟩ : Time)=16 := by
        clear l36 h36l h36 bq36 cap36 ho upper35
        omega
      clear h35l h35h h36l h36 l35 l36 bq35 bq36 cap36 ho large36
      omega
  have hx36 : x (⟨36,by decide +kernel⟩ : Time)=5 := by
    clear h34 h35l h35h h37h l34 l35 l37 m34 m35 m36 bq34 bq35 upper35
    omega
  have hx35 : x (⟨35,by decide +kernel⟩ : Time)=12 := by
    clear h34 h36l h36 h37h l34 l36 l37 m34 m35 m36 bq34 bq36 upper35 h36h
    omega
  have hx34 : x (⟨34,by decide +kernel⟩ : Time)=8+9*(p (⟨34,by decide +kernel⟩ : Time)).hi := by
    clear h35l h35h h36l h36 h37h l35 l36 l37 m34 m35 m36 bq35 bq36 upper35 h36h hx36
    omega
  have hq34d : 7≤(q (⟨34,by decide +kernel⟩ : Time)).delay := by
    clear h34 h35l h35h h36l h36 h37h l35 l36 l37 m34 m35 m36 bq34 bq35 bq36 upper35 h36h hx36 hx35
    omega
  have hq35l : (q (⟨35,by decide +kernel⟩ : Time)).lo=1 := by
    clear h34 h35h h36l h36 h37h l34 l36 l37 m34 m35 m36 bq34 bq35 bq36 upper35 h36h hx36 hx34 hq34d
    omega
  have hq35h : (q (⟨35,by decide +kernel⟩ : Time)).hi=0 := by
    clear h34 h36l h36 h37h l34 l36 l37 m34 m35 m36 bq34 bq35 bq36 upper35 h36h hx34 hq34d
    omega
  have hx37 : x (⟨37,by decide +kernel⟩ : Time)≤9 := by
    clear h34 h35l h35h h36l h36 l34 l35 l36 m34 m35 m36 bq34 bq35 bq36 upper35 h36h hx36 hx35 hx34 hq34d hq35l hq35h
    omega
  have hq36l : (q (⟨36,by decide +kernel⟩ : Time)).lo=0 := by
    clear h34 h35l h35h h37h l34 l35 l37 m34 m35 m36 bq34 bq35 bq36 upper35 hx35 hx34 hq34d hq35l hq35h hx37
    omega
  have hq36d : (q (⟨36,by decide +kernel⟩ : Time)).delay≤4 := by
    clear h34 h35l h35h h36l h36 h37h l34 l35 l37 m34 m35 m36 bq34 bq35 bq36 upper35 hx35 hx34 hq34d hq35l hq35h hq36l
    omega
  have hy36 : y (⟨36,by decide +kernel⟩ : Time)≤14 ∧ y (⟨36,by decide +kernel⟩ : Time)≠9 := by
    clear h34 h35l h35h h36l h36 h37h l34 l35 l36 l37 m34 m35 bq34 bq35 bq36 upper35 h36h hx36 hx35 hx34 hq34d hq35l hq35h hx37
    omega
  have hy35 : y (⟨35,by decide +kernel⟩ : Time)≤6 := by
    clear h34 h35l h35h h36l h36 h37h l34 l35 l36 l37 m34 m36 bq34 bq35 bq36 upper35 h36h hx36 hx35 hx34 hq34d hx37 hq36l hq36d
    omega
  clear h34 h35l h35h h36l h36 h37h l34 l35 l36 l37 m35 m36 bq34 bq35 bq36 upper35 h36h hx36 hx35 hx34 hq35l hq35h hx37 hq36l hq36d hy36
  omega

-- P196_SECOND_BARRIER_DIAGNOSTIC 08: after local_two_link_barrier
#check local_two_link_barrier

#eval (IO.FS.withFile "../evidence/SECOND_BARRIER_CHECKPOINTS.log" .append
  (fun diagnosticHandle => do
    diagnosticHandle.putStr "P196_SECOND_BARRIER_DIAGNOSTIC 08: after local_two_link_barrier\n"
    diagnosticHandle.flush) : IO Unit)

/-- The escaped second profile cannot have three further original Links,
even when all three later columns and profiles are left arbitrary. -/
theorem profile_two_no_three_more (p q r : Profile) (x y z : Column)
    (h1 : Link profileTwo x p)
    (h2 : Link p y q)
    (h3 : Link q z r) : False := by
  have hp34 := profile_two_34
  have hp35 := profile_two_35
  have hp36 := secondBarrierSource (⟨36,by omega⟩ : Time)
    (⟨0,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨36,by omega⟩ : Time)=(⟨1,0,4⟩ : Port) at hp36
  have hp37 := secondBarrierSource (⟨37,by omega⟩ : Time)
    (⟨1,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨37,by omega⟩ : Time)=(⟨1,0,0⟩ : Port) at hp37
  have hp38 := secondBarrierSource (⟨38,by omega⟩ : Time)
    (⟨2,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨38,by omega⟩ : Time)=(⟨0,1,4⟩ : Port) at hp38
  have hp39 := secondBarrierSource (⟨39,by omega⟩ : Time)
    (⟨3,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨39,by omega⟩ : Time)=(⟨1,1,0⟩ : Port) at hp39
  have hp40 := secondBarrierSource (⟨40,by omega⟩ : Time)
    (⟨4,by omega⟩ : Fin 7) (by rfl)
  change profileTwo (⟨40,by omega⟩ : Time)=(⟨0,0,4⟩ : Port) at hp40
  have s34 := h1 (⟨34,by omega⟩ : Time)
  change Step 34 (profileTwo ⟨34,by omega⟩) (x ⟨34,by omega⟩)
    (x ⟨35,by omega⟩) (p ⟨34,by omega⟩) at s34
  rw [hp34] at s34
  have hh34 := (h2 (⟨34,by omega⟩ : Time)).1.2.1
  have s35 := h1 (⟨35,by omega⟩ : Time)
  change Step 35 (profileTwo ⟨35,by omega⟩) (x ⟨35,by omega⟩)
    (x ⟨36,by omega⟩) (p ⟨35,by omega⟩) at s35
  rw [hp35] at s35
  have hh35 := (h2 (⟨35,by omega⟩ : Time)).1.2.1
  have s36 := h1 (⟨36,by omega⟩ : Time)
  change Step 36 (profileTwo ⟨36,by omega⟩) (x ⟨36,by omega⟩)
    (x ⟨37,by omega⟩) (p ⟨36,by omega⟩) at s36
  rw [hp36] at s36
  have hh36 := (h2 (⟨36,by omega⟩ : Time)).1.2.1
  have s37 := h1 (⟨37,by omega⟩ : Time)
  change Step 37 (profileTwo ⟨37,by omega⟩) (x ⟨37,by omega⟩)
    (x ⟨38,by omega⟩) (p ⟨37,by omega⟩) at s37
  rw [hp37] at s37
  have hh37 := (h2 (⟨37,by omega⟩ : Time)).1.2.1
  have s38 := h1 (⟨38,by omega⟩ : Time)
  change Step 38 (profileTwo ⟨38,by omega⟩) (x ⟨38,by omega⟩)
    (x ⟨39,by omega⟩) (p ⟨38,by omega⟩) at s38
  rw [hp38] at s38
  have hh38 := (h2 (⟨38,by omega⟩ : Time)).1.2.1
  have s39 := h1 (⟨39,by omega⟩ : Time)
  change Step 39 (profileTwo ⟨39,by omega⟩) (x ⟨39,by omega⟩)
    (x ⟨40,by omega⟩) (p ⟨39,by omega⟩) at s39
  rw [hp39] at s39
  have hh39 := (h2 (⟨39,by omega⟩ : Time)).1.2.1
  have s40 := h1 (⟨40,by omega⟩ : Time)
  change Step 40 (profileTwo ⟨40,by omega⟩) (x ⟨40,by omega⟩)
    (x ⟨41,by omega⟩) (p ⟨40,by omega⟩) at s40
  rw [hp40] at s40
  have hh40 := (h2 (⟨40,by omega⟩ : Time)).1.2.1
  have hd := first_local_readout
    (p ⟨34,by omega⟩) (p ⟨35,by omega⟩) (p ⟨36,by omega⟩)
    (p ⟨37,by omega⟩) (p ⟨38,by omega⟩) (p ⟨39,by omega⟩)
    (p ⟨40,by omega⟩)
    (x ⟨34,by omega⟩) (x ⟨35,by omega⟩) (x ⟨36,by omega⟩)
    (x ⟨37,by omega⟩) (x ⟨38,by omega⟩) (x ⟨39,by omega⟩)
    (x ⟨40,by omega⟩) (x ⟨41,by omega⟩)
    s34 s35 s36 s37 s38 s39 s40 hh34 hh35 hh36 hh37 hh38 hh39 hh40
  exact local_two_link_barrier p q r y z h2 h3
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2

#check @profile_two_no_three_more
#print axioms profile_two_no_three_more
end Rec0Rotation.CompactDonorEscapeSecondBarrier
