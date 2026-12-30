import P196.W20ScalarT240.Terminal56SixSixthAlgebra

namespace W20ScalarT240.Terminal56SixFifteenEightSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh56 (r alpha : Nat) : Nat := (r+1)%10+(r+alpha)%10
def sixth57 (s beta : Nat) : Nat := s%10+(8+(s+beta)/10)%10
def sixth58 (z a : Nat) : Nat := (z+1)%10+(z+a)%10
def sixth59 (u b : Nat) : Nat := (u+1)%10+(9+(u+b)/10)%10

private def SeedGate (v : Fin 19) (f : Fin 2) : Prop :=
  (v.val+f.val)/10=1 →
  ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=8 →
  v.val=14 ∧ f.val=0
private noncomputable instance (v : Fin 19) (f : Fin 2) :
    Decidable (SeedGate v f) := by unfold SeedGate; infer_instance
private theorem seed_checked : ∀ v : Fin 19, ∀ f : Fin 2, SeedGate v f := by
  decide +kernel

theorem eight_inverse (v : Fin 19) (f : Fin 2)
    (cut55 : (v.val+f.val)/10=1)
    (image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=8) :
    v.val=14 ∧ f.val=0 := seed_checked v f cut55 image

theorem row56_literal : ∀ r : Fin 19, ∀ alpha : Fin 2,
    (r.val+alpha.val)/10=0 →
    (step 55 [7,6,3,5,7,14,r.val] alpha.val).take 7=
      [14,12,6,10,15,8,seventh56 r.val alpha.val] := by
  decide +kernel

theorem row57_literal : ∀ s : Fin 19, ∀ beta : Fin 2,
    (step 56 [14,12,6,10,15,8,s.val] beta.val).take 6=
      [8,9,7,7,14,sixth57 s.val beta.val] := by
  decide +kernel

theorem row58_literal : ∀ z : Fin 19, ∀ a : Fin 2,
    (z.val+a.val)/10=1 →
    (step 57 [8,9,7,7,14,z.val] a.val).take 6=
      [16,18,14,15,9,sixth58 z.val a.val] := by
  decide +kernel

theorem row59_literal : ∀ u : Fin 19, ∀ b : Fin 2,
    (step 58 [16,18,14,15,9,u.val] b.val).take 6=
      [15,16,14,11,5+(u.val+b.val)/10,sixth59 u.val b.val] := by
  decide +kernel

/-- Each pair retains the source55 seventh/cut7, the actual56 cut6 and
the actual57 sixth. The actual56 cut7 remains independent. -/
def SourcePairs (r alpha g z : Nat) : Prop :=
  (r,alpha,g,z)∈[
    (0,0,0,9),(4,1,1,9),
    (0,1,0,10),(5,0,1,10),
    (1,0,0,11),(5,1,1,11),
    (1,1,0,12),(6,0,1,12),
    (2,0,0,13),(6,1,1,13),
    (2,1,0,14),(7,0,1,14),
    (3,0,0,15),(7,1,1,15),
    (3,1,0,16),(8,0,1,16),
    (4,0,0,17),(8,1,1,17),(9,0,0,17),
    (4,0,1,18),(9,0,1,18)]
private noncomputable instance (r alpha g z : Nat) :
    Decidable (SourcePairs r alpha g z) := by unfold SourcePairs; infer_instance

private def SourceGate (r : Fin 19) (alpha beta : Fin 2) : Prop :=
  (r.val+alpha.val)/10=0 →
  sixth57 (seventh56 r.val alpha.val) beta.val∈[9,10,11,12,13,14,15,16,17,18] →
  SourcePairs r.val alpha.val ((seventh56 r.val alpha.val+beta.val)/10)
    (sixth57 (seventh56 r.val alpha.val) beta.val)
set_option synthInstance.maxSize 4096 in
private noncomputable instance (r : Fin 19) (alpha beta : Fin 2) :
    Decidable (SourceGate r alpha beta) := by unfold SourceGate; infer_instance
private theorem source_checked : ∀ r : Fin 19, ∀ alpha beta : Fin 2,
    SourceGate r alpha beta := by
  decide +kernel

theorem source_certificate (r : Fin 19) (alpha beta : Fin 2)
    (cut55 : (r.val+alpha.val)/10=0)
    (values : sixth57 (seventh56 r.val alpha.val) beta.val∈[9,10,11,12,13,14,15,16,17,18]) :
    SourcePairs r.val alpha.val ((seventh56 r.val alpha.val+beta.val)/10)
      (sixth57 (seventh56 r.val alpha.val) beta.val) :=
  source_checked r alpha beta cut55 values

private def Nine (z a h j : Nat) : Prop :=
  z=9 ∧ a=1 ∧ h=0 ∧ j=1
private def Small (z h j : Nat) : Prop :=
  (z=10 ∨ z=11 ∨ z=12 ∨ z=13) ∧ h=0 ∧ j=1
private def FourteenLow (z a b c h j : Nat) : Prop :=
  z=14 ∧ a=0 ∧ b=0 ∧ c=1 ∧ h=0 ∧ j=1
private def FourteenHigh (z a b h j : Nat) : Prop :=
  z=14 ∧ (a=1 ∨ b=1) ∧ h=1 ∧ j=0
private def Large (z h j : Nat) : Prop :=
  (z=15 ∨ z=16 ∨ z=17) ∧ h=1 ∧ j=0
private def Eighteen (z a c h j : Nat) : Prop :=
  z=18 ∧ (a=0 ∨ c=0) ∧ h=1 ∧ j=0

/-- a,b,c are the distinct actual57/58/59 cut6 values; h,j are the
actual58/59 cut5 values. No suffix bit is silently identified. -/
def LateProfile (z a b c h j : Nat) : Prop :=
  Nine z a h j ∨ Small z h j ∨ FourteenLow z a b c h j ∨
  FourteenHigh z a b h j ∨ Large z h j ∨ Eighteen z a c h j

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a h j : Nat) :
    Decidable (Nine z a h j) := by unfold Nine; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z h j : Nat) :
    Decidable (Small z h j) := by unfold Small; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b c h j : Nat) :
    Decidable (FourteenLow z a b c h j) := by unfold FourteenLow; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b h j : Nat) :
    Decidable (FourteenHigh z a b h j) := by unfold FourteenHigh; infer_instance
private noncomputable instance (z h j : Nat) :
    Decidable (Large z h j) := by unfold Large; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a c h j : Nat) :
    Decidable (Eighteen z a c h j) := by unfold Eighteen; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a b c h j : Nat) :
    Decidable (LateProfile z a b c h j) := by unfold LateProfile; infer_instance

private def LateGate (z : Fin 19) (a b c : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  (sixth58 z.val a.val+b.val)/10+
    (sixth59 (sixth58 z.val a.val) b.val+c.val)/10=1 →
  LateProfile z.val a.val b.val c.val
    ((sixth58 z.val a.val+b.val)/10)
    ((sixth59 (sixth58 z.val a.val) b.val+c.val)/10)
set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c : Fin 2) :
    Decidable (LateGate z a b c) := by unfold LateGate; infer_instance
private theorem late_checked : ∀ z : Fin 19, ∀ a b c : Fin 2,
    LateGate z a b c := by
  decide +kernel

theorem late_certificate (z : Fin 19) (a b c : Fin 2)
    (cut57 : (z.val+a.val)/10=1)
    (opposite : (sixth58 z.val a.val+b.val)/10+
      (sixth59 (sixth58 z.val a.val) b.val+c.val)/10=1) :
    LateProfile z.val a.val b.val c.val
      ((sixth58 z.val a.val+b.val)/10)
      ((sixth59 (sixth58 z.val a.val) b.val+c.val)/10) :=
  late_checked z a b c cut57 opposite

theorem late_values (z a b c h j : Nat) (p : LateProfile z a b c h j) :
    z∈[9,10,11,12,13,14,15,16,17,18] := by
  rcases p with p | p | p | p | p | p
  · rw [p.1]; decide
  · rcases p.1 with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  · rw [p.1]; decide
  · rw [p.1]; decide
  · rcases p.1 with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  · rw [p.1]; decide

theorem source_cover (r alpha g z : Nat) (p : SourcePairs r alpha g z) :
    r∈[0,1,2,3,4,5,6,7,8,9] ∧ (r=9 → alpha=0) := by
  simp only [SourcePairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p ⊢
  omega

/-- Structural reuse of the accepted complete fifth57 profile. -/
theorem fourteen_rows (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Terminal57SevenFourthFifth.Profile z a b c q58 q59 q60 q61)
    (hz : z=14) :
    a=1 ∧ q58=[16,18,14,15,9] ∧ q59=[15,16,14,11,5+b] ∧
      q60=[11,14,10,3,11+2*b+c] ∧ q61=[7,6,4,5+2*b+c] := by
  rcases p with p | p
  · exact p.2
  · have zz := p.1
    omega

#print axioms eight_inverse
#print axioms row56_literal
#print axioms row57_literal
#print axioms row58_literal
#print axioms row59_literal
#print axioms source_certificate
#print axioms late_certificate
#print axioms late_values
#print axioms source_cover
#print axioms fourteen_rows
end W20ScalarT240.Terminal56SixFifteenEightSeventh
