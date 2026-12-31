import CompactSpatialIncomingTransfer
import Lean.PrivateName

/-! Exact source-facing use of the original incoming transfer.
Exchange low/high carries and shift time by two to reverse a spatial Link.
The inverse shift is238; original Time240 endpoints and successors remain exact.
Validity of the reversed source is explicit. -/
namespace Rec0Rotation.CompactSpatialOutgoingTransfer
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def ValidProfile (p : Profile) : Prop := ∀ i : Time, Valid i.val (p i)
def exchange (p : Port) : Port := ⟨p.hi,p.lo,p.delay⟩
def shiftTime (r : Nat) (i : Time) : Time := ⟨(i.val+r)%240,by omega⟩
def exchangeShift (r : Nat) (p : Profile) : Profile :=
  fun i => exchange (p (shiftTime r i))
def columnShift (r : Nat) (x : Column) : Column :=
  fun i => x (shiftTime r i)
def dualProfile (p : Profile) : Profile := exchangeShift 2 p
def dualColumn (x : Column) : Column := columnShift 2 x
def restoreProfile (p : Profile) : Profile := exchangeShift 238 p
def restoreColumn (x : Column) : Column := columnShift 238 x
def outgoingProfile (p : Profile) (O M : Time → Fin 2) : Profile :=
  restoreProfile (predecessorProfile (dualProfile p) O M)
def outgoingColumn (p : Profile) (O : Time → Fin 2) : Column :=
  restoreColumn (predecessorColumn (dualProfile p) O)

macro "outgoingOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "outgoingOriginalCompatible" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.link_of_compatible))
macro "outgoingOriginalGrowing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.column_growing))

private theorem exchange_twice (p : Port) : exchange (exchange p)=p := by
  cases p
  rfl

private theorem shift_tick (r : Nat) (i : Time) :
    shiftTime r (tick i)=tick (shiftTime r i) := by
  apply Fin.ext
  change (((i.val+1)%240+r)%240)=(((i.val+r)%240+1)%240)
  omega

private theorem two_after_restore (i : Time) :
    shiftTime 2 (shiftTime 238 i)=i := by
  apply Fin.ext
  change (((i.val+238)%240+2)%240)=i.val
  have hi:=i.isLt
  omega

private theorem restore_after_two (i : Time) :
    shiftTime 238 (shiftTime 2 i)=i := by
  apply Fin.ext
  change (((i.val+2)%240+238)%240)=i.val
  have hi:=i.isLt
  omega

private theorem restore_dual_profile (p : Profile) :
    restoreProfile (dualProfile p)=p := by
  funext i
  change exchange (exchange (p (shiftTime 2 (shiftTime 238 i))))=p i
  simpa only [two_after_restore] using exchange_twice (p i)

private theorem dual_restore_profile (p : Profile) :
    dualProfile (restoreProfile p)=p := by
  funext i
  change exchange (exchange (p (shiftTime 238 (shiftTime 2 i))))=p i
  simpa only [restore_after_two] using exchange_twice (p i)

private theorem restore_dual_column (x : Column) :
    restoreColumn (dualColumn x)=x := by
  funext i
  change x (shiftTime 2 (shiftTime 238 i))=x i
  rw [two_after_restore]

private theorem dual_restore_column (x : Column) :
    dualColumn (restoreColumn x)=x := by
  funext i
  change x (shiftTime 238 (shiftTime 2 i))=x i
  rw [restore_after_two]

private theorem valid_exchange_at (t s : Nat) (hpar : t%2=s%2) (p : Port) :
    Valid t (exchange p) ↔ Valid s p := by
  simp only [Valid,Legal,exchange,W20ScalarT240.clock,hpar]
  constructor
  · rintro ⟨hh,hl,hd⟩
    exact ⟨hl,hh,hd⟩
  · rintro ⟨hl,hh,hd⟩
    exact ⟨hh,hl,hd⟩

private theorem valid_phase (t : Nat) (p : Port) :
    Valid t p ↔ Valid (t%4) p := by
  have he : (t%4)%2=t%2 := by omega
  simp only [Valid,Legal,W20ScalarT240.clock,he]

private theorem valid_exchange_shift (r : Nat) (hr : r%2=0)
    (p : Profile) (hp : ValidProfile p) :
    ValidProfile (exchangeShift r p) := by
  intro i
  have he : i.val%2=(shiftTime r i).val%2 := by
    dsimp only [shiftTime]
    omega
  exact (valid_exchange_at i.val (shiftTime r i).val he (p (shiftTime r i))).mpr
    (hp (shiftTime r i))

private theorem reverse_phase (r : Nat) (hr : r<4) (p q : Port) (x y : Nat)
    (hq : Valid r q) (h : Step r p x y q) :
    Step ((r+2)%4) (exchange q) x y (exchange p) := by
  have hp:=h.1
  have he:=h.2.2.2.2.2.1
  have hb:=h.2.2.2.2.2.2
  have hpar : ((r+2)%4)%2=r%2 := by omega
  have hv : Valid ((r+2)%4) (exchange q) :=
    (valid_exchange_at _ _ hpar q).mpr hq
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  have hem : Emit ((r+2)%4) (exchange q).delay
      ((x+(exchange q).lo)%10) ((x+(exchange p).hi)%10) y := by
    rcases hc with rfl | rfl | rfl | rfl
    · simpa [Emit,W20Spatial.Bind,exchange,W20ScalarT240.clock,
        W20ScalarT240.advance] using hb
    · simpa [Emit,exchange,W20ScalarT240.clock,W20ScalarT240.advance,
        Nat.add_comm] using he
    · have hh : q.delay=(x+q.hi)%10 := by
        simpa [W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance] using hb
      simpa [Emit,exchange,W20ScalarT240.clock,W20ScalarT240.advance] using hh.symm
    · simpa [Emit,exchange,W20ScalarT240.clock,W20ScalarT240.advance,
        Nat.add_comm] using he
  have hbind : W20Spatial.Bind ((r+2)%4) ((x+(exchange p).hi)%10) y
      (exchange p).delay := by
    rcases hc with rfl | rfl | rfl | rfl
    · have hh : (x+p.lo)%10=p.delay := by
        simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance] using he
      simpa [W20Spatial.Bind,exchange,W20ScalarT240.clock,
        W20ScalarT240.advance] using hh.symm
    · have hz : p.delay=0 := hp.2.2.2 rfl
      simpa [W20Spatial.Bind,exchange,W20ScalarT240.clock,W20ScalarT240.advance] using hz
    · simpa [Emit,W20Spatial.Bind,exchange,W20ScalarT240.clock,
        W20ScalarT240.advance] using he
    · have hz : p.delay=0 := hp.2.2.2 rfl
      simpa [W20Spatial.Bind,exchange,W20ScalarT240.clock,W20ScalarT240.advance] using hz
  exact ⟨hv,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.1,hem,hbind⟩

private theorem reverse_link_shift (r : Nat) (hr : r%4=2)
    (p q : Profile) (x : Column) (hq : ValidProfile q) (h : Link p x q) :
    Link (exchangeShift r q) (columnShift r x) (exchangeShift r p) := by
  intro i
  let j:=shiftTime r i
  have hs := (outgoingOriginalPhase j.val (p j) (q j) (x j) (x (tick j))).mp (h j)
  have hv := (valid_phase j.val (q j)).mp (hq j)
  have ht := reverse_phase (j.val%4) (by omega) (p j) (q j)
    (x j) (x (tick j)) hv hs
  have hphase : (j.val%4+2)%4=i.val%4 := by
    dsimp only [j,shiftTime]
    omega
  rw [hphase] at ht
  apply (outgoingOriginalPhase i.val (exchangeShift r q i) (exchangeShift r p i)
    (columnShift r x i) (columnShift r x (tick i))).mpr
  simpa only [exchangeShift,columnShift,j,shift_tick] using ht

/-- Exact spatial reversal retains the same column and cyclic successor. -/
theorem dual_link_iff (p q : Profile) (x : Column)
    (hp : ValidProfile p) (hq : ValidProfile q) :
    Link p x q ↔ Link (dualProfile q) (dualColumn x) (dualProfile p) := by
  constructor
  · exact reverse_link_shift 2 (by omega) p q x hq
  · intro h
    have hv : ValidProfile (dualProfile p) :=
      valid_exchange_shift 2 (by omega) p hp
    have hr := reverse_link_shift 238 (by omega)
      (dualProfile q) (dualProfile p) (dualColumn x) hv h
    change Link (restoreProfile (dualProfile p)) (restoreColumn (dualColumn x))
      (restoreProfile (dualProfile q)) at hr
    simpa only [restore_dual_profile,restore_dual_column] using hr

/-- Feasible choices construct an actual inward neighbor of the prescribed source. -/
theorem outgoing_construct (p : Profile) (hp : ValidProfile p)
    (O M : Time → Fin 2) (h : CarryCompatible (dualProfile p) O M) :
    ValidProfile (outgoingProfile p O M) ∧
    Link p (outgoingColumn p O) (outgoingProfile p O M) ∧
    W20Spatial.rebuild p (outgoingProfile p O M)=outgoingColumn p O := by
  have hv : ValidProfile (dualProfile p) :=
    valid_exchange_shift 2 (by omega) p hp
  have hh : ∀ i, (dualProfile p i).hi≤1 := fun i => (hv i).2.1
  have hl := outgoingOriginalCompatible (dualProfile p) O M hh h
  have hs : ValidProfile (predecessorProfile (dualProfile p) O M) :=
    fun i => (hl i).1
  have hq : ValidProfile (outgoingProfile p O M) :=
    valid_exchange_shift 238 (by omega)
      (predecessorProfile (dualProfile p) O M) hs
  have hr := reverse_link_shift 238 (by omega)
    (predecessorProfile (dualProfile p) O M) (dualProfile p)
    (predecessorColumn (dualProfile p) O) hv hl
  change Link (restoreProfile (dualProfile p)) (outgoingColumn p O)
    (outgoingProfile p O M) at hr
  rw [restore_dual_profile] at hr
  exact ⟨hq,hr,W20Spatial.rebuild_eq p (outgoingProfile p O M) (outgoingColumn p O) hr⟩

/-- All valid inward neighbors, with the actual carry bits and full target equality. -/
theorem outgoing_transfer_iff (p : Profile) (hp : ValidProfile p)
    (q : Profile) (x : Column) :
    (ValidProfile q ∧ Link p x q) ↔
    ∃ O M : Time → Fin 2,
      q=outgoingProfile p O M ∧ x=outgoingColumn p O ∧
      (∀ i, (M i).val=(dualProfile q i).lo) ∧
      (∀ i, i.val%2≠0 →
        ((O i).val=1 ↔ (dualProfile q i).hi≠(dualProfile p i).lo)) ∧
      CarryCompatible (dualProfile p) O M := by
  constructor
  · rintro ⟨hq,hl⟩
    have hv : ValidProfile (dualProfile p) :=
      valid_exchange_shift 2 (by omega) p hp
    have hh : ∀ i, (dualProfile p i).hi≤1 := fun i => (hv i).2.1
    have hd := (dual_link_iff p q x hp hq).mp hl
    rcases (incoming_transfer_iff (dualProfile q) (dualProfile p)
      (dualColumn x) hh).mp hd with ⟨O,M,hp',hx',hM,hO,hc⟩
    have heq : q=outgoingProfile p O M := by
      have ht:=congrArg restoreProfile hp'
      simpa only [restore_dual_profile,outgoingProfile] using ht
    have hex : x=outgoingColumn p O := by
      have ht:=congrArg restoreColumn hx'
      simpa only [restore_dual_column,outgoingColumn] using ht
    exact ⟨O,M,heq,hex,hM,hO,hc⟩
  · rintro ⟨O,M,rfl,rfl,_,_,hc⟩
    obtain ⟨hv,hl,_⟩:=outgoing_construct p hp O M hc
    exact ⟨hv,hl⟩

/-- A deleting-site coefficient is fixed by the actual outer port alone. -/
theorem outgoing_deleting_column (p : Profile) (O : Time → Fin 2)
    (i : Time) (hi : i.val%4=0) :
    outgoingColumn p O i=residueValue (p i).hi (p i).lo (p i).delay := by
  have hj : (shiftTime 238 i).val%4=2 := by
    dsimp only [shiftTime]
    omega
  change predecessorColumn (dualProfile p) O (shiftTime 238 i)=_
  rw [outgoingOriginalGrowing (dualProfile p) O (shiftTime 238 i) hj]
  change residueValue (exchange (p (shiftTime 2 (shiftTime 238 i)))).lo
    (exchange (p (shiftTime 2 (shiftTime 238 i)))).hi
    (exchange (p (shiftTime 2 (shiftTime 238 i)))).delay=_
  simp only [two_after_restore,exchange]

#print axioms dual_link_iff
#print axioms outgoing_construct
#print axioms outgoing_transfer_iff
#print axioms outgoing_deleting_column
end Rec0Rotation.CompactSpatialOutgoingTransfer
