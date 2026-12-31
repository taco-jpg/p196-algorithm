import CompactDonorBranchPatch
import Lean.PrivateName

/-! The actual second-column window at original phases32 through40.
The source profile and all successor coefficients belong to the same Link.
Target high carries stay explicit; a following Link can supply their bounds.
No donor lookup, target selection, or temporal-periodicity premise occurs. -/
namespace Rec0Rotation.CompactDonorSecondWindow32
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "window32StepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "window32PhaseAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.phase_at))
macro "window32EpochAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.epoch_at))
macro "window32PhaseFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.phase_four))
macro "window32TickAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.tick_at_phase))

/-- These are full source ports, including the three still-free high bits. -/
structure SourceWindow (a b c : Nat) (p : Nat → Port) : Prop where
  port32 : p 32 = ⟨1,0,2⟩
  port33 : p 33 = ⟨1,0,0⟩
  port34 : p 34 = ⟨0,a,1+a⟩
  port35 : p 35 = ⟨0,0,0⟩
  port36 : p 36 = ⟨1,b,9-b⟩
  port37 : p 37 = ⟨1,1,0⟩
  port38 : p 38 = ⟨0,c,6+c⟩
  port39 : p 39 = ⟨1,1,0⟩
  port40 : p 40 = ⟨0,0,0⟩

/-- Necessary data for the same actual coefficient and target functions.
The four odd ports are determined. Every displayed even high carry remains
the actual field of q, including the exit at phase40. -/
structure WindowData (a b c : Nat) (y : Nat → Nat) (q : Nat → Port) : Prop where
  coefficient32 : y 32 = 1
  coefficient33 : y 33 = 1+4*a+2*b
  coefficient34 : y 34 = 3+9*a+4*b
  coefficient35 : y 35 = 4+4*b
  coefficient36 : y 36 = 8+9*b
  coefficient37 : y 37 = 11+4*c
  coefficient38 : y 38 = 3+9*c
  coefficient39 : y 39 = 9
  coefficient40 : y 40 = 0
  odd33 : q 33 = ⟨0,a,0⟩
  odd35 : q 35 = ⟨0,b,0⟩
  odd37 : q 37 = ⟨1,c,0⟩
  odd39 : q 39 = ⟨1,1,0⟩
  low32 : (q 32).lo = 0
  delay32 : (q 32).delay+(q 32).hi = 4*a+2*b
  low34 : (q 34).lo = a
  delay34 : (q 34).delay+(q 34).lo = 3+4*b+(q 34).hi
  low36 : (q 36).lo = b
  delay36 : (q 36).delay+(q 36).hi = 3+b+4*c
  low38 : (q 38).lo = c
  delay38 : (q 38).delay+(q 38).lo = 3+(q 38).hi
  low40 : (q 40).lo = 0
  exit40 : (q 40).delay+(q 40).hi = y 41
  next_bound : y 41 ≤ 10

private theorem moving_zero (x y : Nat) (q : Port)
    (hhi : q.hi ≤ 1) (hd : q.delay ≤ 9)
    (h : Step 0 ⟨0,0,0⟩ x y q) :
    x=0 ∧ q.lo=0 ∧ q.delay+q.hi=y ∧ y≤10 := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  change d≤9 at hd
  have hh : hi=0 ∨ hi=1 := by omega
  rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h ⊢ <;> omega

private theorem odd_ones_zero (x : Nat) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 3 ⟨1,1,0⟩ x 0 q) :
    x=9 ∧ q=⟨1,1,0⟩ := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Port.mk.injEq] at h ⊢ <;> omega

private theorem grow_six (c x : Nat) (hc : c≤1) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 2 ⟨0,c,6+c⟩ x 9 q) :
    x=3+9*c ∧ q.lo=c ∧ q.delay+q.lo=3+q.hi := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  rcases hc' with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h ⊢ <;> omega

private theorem odd_ones_three (c x : Nat) (hc : c≤1) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 1 ⟨1,1,0⟩ x (3+9*c) q) :
    x=11+4*c ∧ q=⟨1,c,0⟩ := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  rcases hc' with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Port.mk.injEq] at h ⊢ <;> omega

private theorem moving_eight (b c x : Nat) (hb : b≤1) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 0 ⟨1,b,9-b⟩ x (11+4*c) q) :
    x=8+9*b ∧ q.lo=b ∧ q.delay+q.hi=3+b+4*c := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  have hb' : b=0 ∨ b=1 := by omega
  rcases hb' with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h ⊢ <;> omega

private theorem odd_zero_eight (b x : Nat) (hb : b≤1) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 3 ⟨0,0,0⟩ x (8+9*b) q) :
    x=4+4*b ∧ q=⟨0,b,0⟩ := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  have hb' : b=0 ∨ b=1 := by omega
  rcases hb' with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Port.mk.injEq] at h ⊢ <;> omega

private theorem grow_one (a b x : Nat) (ha : a≤1) (hb : b≤1) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 2 ⟨0,a,1+a⟩ x (4+4*b) q) :
    x=3+9*a+4*b ∧ q.lo=a ∧ q.delay+q.lo=3+4*b+q.hi := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  have ha' : a=0 ∨ a=1 := by omega
  have hb' : b=0 ∨ b=1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h ⊢ <;> omega

private theorem odd_one_three (a b x : Nat) (ha : a≤1) (hb : b≤1) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 1 ⟨1,0,0⟩ x (3+9*a+4*b) q) :
    x=1+4*a+2*b ∧ q=⟨0,a,0⟩ := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  have ha' : a=0 ∨ a=1 := by omega
  have hb' : b=0 ∨ b=1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Port.mk.injEq] at h ⊢ <;> omega

private theorem moving_one (a b x : Nat) (q : Port)
    (hhi : q.hi ≤ 1) (h : Step 0 ⟨1,0,2⟩ x (1+4*a+2*b) q) :
    x=1 ∧ q.lo=0 ∧ q.delay+q.hi=4*a+2*b := by
  rcases q with ⟨lo,hi,d⟩
  change hi≤1 at hhi
  have hh : hi=0 ∨ hi=1 := by omega
  rcases hh with rfl | rfl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h ⊢ <;> omega

/-- The local arithmetic requires only the displayed target high bounds
and the actual phase40 target delay bound. -/
theorem local_window (a b c : Fin 2) (y : Nat → Nat) (q : Nat → Port)
    (h32 : Step 0 ⟨1,0,2⟩ (y 32) (y 33) (q 32))
    (h33 : Step 1 ⟨1,0,0⟩ (y 33) (y 34) (q 33))
    (h34 : Step 2 ⟨0,a.val,1+a.val⟩ (y 34) (y 35) (q 34))
    (h35 : Step 3 ⟨0,0,0⟩ (y 35) (y 36) (q 35))
    (h36 : Step 0 ⟨1,b.val,9-b.val⟩ (y 36) (y 37) (q 36))
    (h37 : Step 1 ⟨1,1,0⟩ (y 37) (y 38) (q 37))
    (h38 : Step 2 ⟨0,c.val,6+c.val⟩ (y 38) (y 39) (q 38))
    (h39 : Step 3 ⟨1,1,0⟩ (y 39) (y 40) (q 39))
    (h40 : Step 0 ⟨0,0,0⟩ (y 40) (y 41) (q 40))
    (hhi : ∀ n, 32≤n → n≤40 → (q n).hi≤1)
    (hdelay : (q 40).delay≤9) :
    WindowData a.val b.val c.val y q := by
  have ha : a.val≤1 := by have := a.isLt; omega
  have hb : b.val≤1 := by have := b.isLt; omega
  have hc : c.val≤1 := by have := c.isLt; omega
  obtain ⟨hy40,hl40,he40,hy41⟩ :=
    moving_zero (y 40) (y 41) (q 40) (hhi 40 (by omega) (by omega)) hdelay h40
  rw [hy40] at h39
  obtain ⟨hy39,hq39⟩ :=
    odd_ones_zero (y 39) (q 39) (hhi 39 (by omega) (by omega)) h39
  rw [hy39] at h38
  obtain ⟨hy38,hl38,hd38⟩ :=
    grow_six c.val (y 38) hc (q 38) (hhi 38 (by omega) (by omega)) h38
  rw [hy38] at h37
  obtain ⟨hy37,hq37⟩ :=
    odd_ones_three c.val (y 37) hc (q 37) (hhi 37 (by omega) (by omega)) h37
  rw [hy37] at h36
  obtain ⟨hy36,hl36,hd36⟩ :=
    moving_eight b.val c.val (y 36) hb (q 36) (hhi 36 (by omega) (by omega)) h36
  rw [hy36] at h35
  obtain ⟨hy35,hq35⟩ :=
    odd_zero_eight b.val (y 35) hb (q 35) (hhi 35 (by omega) (by omega)) h35
  rw [hy35] at h34
  obtain ⟨hy34,hl34,hd34⟩ :=
    grow_one a.val b.val (y 34) ha hb (q 34) (hhi 34 (by omega) (by omega)) h34
  rw [hy34] at h33
  obtain ⟨hy33,hq33⟩ :=
    odd_one_three a.val b.val (y 33) ha hb (q 33) (hhi 33 (by omega) (by omega)) h33
  rw [hy33] at h32
  obtain ⟨hy32,hl32,hd32⟩ :=
    moving_one a.val b.val (y 32) (q 32) (hhi 32 (by omega) (by omega)) h32
  exact ⟨hy32,hy33,hy34,hy35,hy36,hy37,hy38,hy39,hy40,
    hq33,hq35,hq37,hq39,hl32,hd32,hl34,hd34,hl36,hd36,
    hl38,hd38,hl40,he40,hy41⟩

def readColumn (j : Epoch) (y : Column) (n : Nat) : Nat :=
  y (at80 j ⟨n%80,by omega⟩)

def readProfile (j : Epoch) (p : Profile) (n : Nat) : Port :=
  p (at80 j ⟨n%80,by omega⟩)

private theorem readColumn_at (j : Epoch) (y : Column) (r : Fin 80) :
    readColumn j y r.val=y (at80 j r) := by
  have he : (⟨r.val%80,by omega⟩ : Fin 80)=r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  exact congrArg (fun k : Fin 80 => y (at80 j k)) he

private theorem readProfile_at (j : Epoch) (p : Profile) (r : Fin 80) :
    readProfile j p r.val=p (at80 j r) := by
  have he : (⟨r.val%80,by omega⟩ : Fin 80)=r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  exact congrArg (fun k : Fin 80 => p (at80 j k)) he

private theorem link_at (p q : Profile) (y : Column) (h : Link p y q)
    (j : Epoch) (r s : Fin 80) (hrs : r.val+1=s.val) :
    Step (r.val%4) (readProfile j p r.val) (readColumn j y r.val)
      (readColumn j y s.val) (readProfile j q r.val) := by
  have ht : tick (at80 j r)=at80 j s := by
    have hz := window32TickAt (at80 j r) s
      (by simpa only [window32PhaseAt] using hrs)
    simpa only [window32EpochAt] using hz
  have hm : (at80 j r).val%4=r.val%4 := by
    exact (window32PhaseFour (at80 j r)).trans
      (congrArg (fun n : Nat => n%4) (window32PhaseAt j r))
  have hz := (window32StepPhase (at80 j r).val _ _ _ _).mp (h (at80 j r))
  simpa only [readColumn_at,readProfile_at,ht,hm] using hz

/-- Every displayed row is sampled from the same original Time240 Link.
There is no equality assumption between the three eighty-step epochs. -/
theorem link_window (p q : Profile) (y : Column)
    (h : Link p y q) (hq : ∀ i, Valid i.val (q i))
    (j : Epoch) (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    WindowData a.val b.val c.val (readColumn j y) (readProfile j q) := by
  have hphase32 : ((⟨32,by omega⟩ : Fin 80).val%4)=0 := by
    change (32 : Nat) % 4 = 0
    decide +kernel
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
  have h32 : Step 0 (readProfile j p 32) (readColumn j y 32)
      (readColumn j y 33) (readProfile j q 32) := by
    simpa only [hphase32] using
      (link_at p q y h j ⟨32,by omega⟩ ⟨33,by omega⟩ (by rfl))
  have h33 : Step 1 (readProfile j p 33) (readColumn j y 33)
      (readColumn j y 34) (readProfile j q 33) := by
    simpa only [hphase33] using
      (link_at p q y h j ⟨33,by omega⟩ ⟨34,by omega⟩ (by rfl))
  have h34 : Step 2 (readProfile j p 34) (readColumn j y 34)
      (readColumn j y 35) (readProfile j q 34) := by
    simpa only [hphase34] using
      (link_at p q y h j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl))
  have h35 : Step 3 (readProfile j p 35) (readColumn j y 35)
      (readColumn j y 36) (readProfile j q 35) := by
    simpa only [hphase35] using
      (link_at p q y h j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl))
  have h36 : Step 0 (readProfile j p 36) (readColumn j y 36)
      (readColumn j y 37) (readProfile j q 36) := by
    simpa only [hphase36] using
      (link_at p q y h j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl))
  have h37 : Step 1 (readProfile j p 37) (readColumn j y 37)
      (readColumn j y 38) (readProfile j q 37) := by
    simpa only [hphase37] using
      (link_at p q y h j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl))
  have h38 : Step 2 (readProfile j p 38) (readColumn j y 38)
      (readColumn j y 39) (readProfile j q 38) := by
    simpa only [hphase38] using
      (link_at p q y h j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl))
  have h39 : Step 3 (readProfile j p 39) (readColumn j y 39)
      (readColumn j y 40) (readProfile j q 39) := by
    simpa only [hphase39] using
      (link_at p q y h j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl))
  have h40 : Step 0 (readProfile j p 40) (readColumn j y 40)
      (readColumn j y 41) (readProfile j q 40) := by
    simpa only [hphase40] using
      (link_at p q y h j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  rw [hp.port32] at h32
  rw [hp.port33] at h33
  rw [hp.port34] at h34
  rw [hp.port35] at h35
  rw [hp.port36] at h36
  rw [hp.port37] at h37
  rw [hp.port38] at h38
  rw [hp.port39] at h39
  rw [hp.port40] at h40
  apply local_window a b c (readColumn j y) (readProfile j q)
    h32 h33 h34 h35 h36 h37 h38 h39 h40
  · intro n _ _
    exact (hq (at80 j ⟨n%80,by omega⟩)).2.1
  · exact (hq (at80 j ⟨40%80,by omega⟩)).2.2.1

/-- A following actual Link supplies target validity; its final target is
arbitrary and has no additional validity premise. -/
theorem next_link_window (p q r : Profile) (y z : Column)
    (h : Link p y q) (hnext : Link q z r)
    (j : Epoch) (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    WindowData a.val b.val c.val (readColumn j y) (readProfile j q) := by
  exact link_window p q y h (fun i => (hnext i).1) j a b c hp

end Rec0Rotation.CompactDonorSecondWindow32
