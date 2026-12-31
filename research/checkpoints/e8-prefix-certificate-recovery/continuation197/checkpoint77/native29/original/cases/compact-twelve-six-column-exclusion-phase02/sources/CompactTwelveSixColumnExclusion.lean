import CompactTwelveSixCapObstruction
import CompactCutActualExclusion
import Lean.PrivateName

/-! Complete a supplied actual 12/6 column to the stock interface.
The adjacent actual carry bound is retained; its profile is not assumed
to equal the stock. The new edge precedes the same reversed physical cap. -/
namespace Rec0Rotation.CompactTwelveSixColumnExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactTwelveSixPredecessor
open Rec0Rotation.CompactTwelveSixCapObstruction
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactCutCapExtraction
open Rec0Rotation.CompactCutActualExclusion
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

macro "twelveColumnLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))
macro "twelveColumnBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactTwelveSixPredecessor
    `Rec0Rotation.CompactTwelveSixPredecessor.block))
macro "twelveColumnCutValid" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.cut_valid))
macro "twelveColumnDonorValid" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.donor_valid))
macro "twelveColumnRowBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.same_row_bounds))

private theorem twelve_six_step_port (t : Nat) (p q : Port)
    (hstep : Step t p (if t%2=0 then 12 else 6)
      (if (t+1)%2=0 then 12 else 6) q)
    (hq : q.hi≤1) :
    p=if t%4=0 then ⟨p.lo,1,2+p.lo⟩
      else if t%4=2 then ⟨p.lo,1,4-p.lo⟩ else ⟨0,0,0⟩ := by
  rcases p with ⟨l,h,d⟩
  rcases q with ⟨u,v,e⟩
  have hl : l≤1 := hstep.1.1
  change v≤1 at hq
  have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  have hlc : l=0 ∨ l=1 := by omega
  have hvc : v=0 ∨ v=1 := by omega
  have h2 : t%2=(t%4)%2 := by omega
  have hn : (t+1)%2=(t%4+1)%2 := by omega
  rcases hc with hc|hc|hc|hc <;>
    rcases hlc with hlc|hlc <;> rcases hvc with hvc|hvc
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
      W20ScalarT240.clock,W20ScalarT240.advance,
      h2,hn,hc,hlc,hvc] at hstep
  all_goals
    simp [hc,hlc,Port.mk.injEq]
  all_goals omega

private theorem stock_column_parity (i : Time80) :
    stockColumn i=if i.val%2=0 then 12 else 6 := by
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  have h2 : i.val%2=(i.val%4)%2 := by omega
  rcases hc with hc|hc|hc|hc <;> simp_all [stockColumn]

private def blockStart (j : Block) : Time80 := ⟨4*j.val,by omega⟩
private def blockMiddle (j : Block) : Time80 := ⟨4*j.val+2,by omega⟩

/-- The actual 12/6 column determines the outer predecessor family.
The completed edge keeps the same outer profile and actual column, with S
as its proved target. The actual adjacent profile is only used for its
original high-carry bound. -/
theorem actual_cut_twelve_six_predecessor
    (u : Nat) (C : List Nat) (k : Nat)
    (hb : Bounded C) (hs : C.reverse=C) (hk : k+3≤C.length)
    (hcheck : compactCheck u C=true)
    (hhead : ∀ i : Time80, cutColumnEighty u C k i =
      if i.val%2=0 then 12 else 6) :
    ∃ e v : Block → Bit,
      cutProfileEighty u C k=incomingProfile e v ∧
      Link (liftEighty (cutProfileEighty u C k))
        (liftEighty (cutColumnEighty u C k)) (liftEighty stockProfile) := by
  have hlinks := (compact_check_cut_cap_links u C hb hs hcheck (k+1) (by omega)).2
  let p := cutProfileEighty u C k
  let q := cutProfileEighty u C (k+1)
  let x := cutColumnEighty u C k
  have hstep (i : Time80) :
      Step i.val (p i) (x i) (x ⟨(i.val+1)%80,by omega⟩) (q i) :=
    twelveColumnLiftedStep p q x (hlinks k (by omega)) i
  have hvalid (i : Time80) : Valid i.val (q i) :=
    twelveColumnCutValid i.val (donorPort u i.val) (coreRow u C i.val) (k+1)
      (twelveColumnDonorValid u i.val)
      (twelveColumnRowBounds u C hb hs i.val).1
  have hshape (i : Time80) :
      p i=if i.val%4=0 then ⟨(p i).lo,1,2+(p i).lo⟩
        else if i.val%4=2 then ⟨(p i).lo,1,4-(p i).lo⟩ else ⟨0,0,0⟩ := by
    let ni : Time80 := ⟨(i.val+1)%80,by omega⟩
    have hi : x i=(if i.val%2=0 then 12 else 6) := hhead i
    have hn : x ni=(if ni.val%2=0 then 12 else 6) := hhead ni
    have hn2 : ni.val%2=(i.val+1)%2 := by dsimp only [ni]; omega
    have he : Step i.val (p i) (x i) (x ni) (q i) := hstep i
    rw [hi,hn,hn2] at he
    exact twelve_six_step_port i.val (p i) (q i) he (hvalid i).2.1
  let e : Block → Bit := fun j =>
    ⟨(p (blockStart j)).lo,by have hh := (hstep (blockStart j)).1.1; omega⟩
  let v : Block → Bit := fun j =>
    ⟨(p (blockMiddle j)).lo,by have hh := (hstep (blockMiddle j)).1.1; omega⟩
  have hp : p=incomingProfile e v := by
    funext i
    have hh := hshape i
    have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
    rcases hc with hc|hc|hc|hc
    · have hz : blockStart (twelveColumnBlock i)=i := by
        apply Fin.ext
        change 4*(i.val/4)=i.val
        omega
      simpa [incomingProfile,hc,e,hz] using hh
    · simpa [incomingProfile,hc] using hh
    · have hz : blockMiddle (twelveColumnBlock i)=i := by
        apply Fin.ext
        change 4*(i.val/4)+2=i.val
        omega
      simpa [incomingProfile,hc,v,hz] using hh
    · simpa [incomingProfile,hc] using hh
  have hx : x=stockColumn := by
    funext i
    exact (hhead i).trans (stock_column_parity i).symm
  refine ⟨e,v,hp,?_⟩
  exact (twelve_six_predecessor_eighty_iff p x).mpr ⟨hx,e,v,hp⟩

/-- Uniform original fixed-return exclusion for an actual 12/6 column.
One proved edge is prepended to the SAME reversed actual cap. Its target S
need not be the actual adjacent cut profile. -/
theorem no_compact_cut_twelve_six_column
    (u : Fin 20) (C : List Nat) (k : Nat)
    (hb : Bounded C) (hs : C.reverse=C) (hk : k+3≤C.length)
    (hhead : ∀ i : Time80, cutColumnEighty u.val C k i =
      if i.val%2=0 then 12 else 6) :
    ¬ compactCheck u.val C=true := by
  intro hcheck
  obtain ⟨e,v,hshape,hinner⟩ :=
    actual_cut_twelve_six_predecessor u.val C k hb hs hk hcheck hhead
  obtain ⟨hstart,hpath,hend⟩ :=
    compact_check_reversed_cut_path u.val C hb hs hcheck k (by omega)
  let P : Nat → Time80 → Port := fun i =>
    match i with
    | 0 => stockProfile
    | j+1 => reversedCutProfile u.val C k j
  let X : Nat → Time80 → Nat := fun i =>
    match i with
    | 0 => cutColumnEighty u.val C k
    | j+1 => reversedCutColumn u.val C k j
  have hpath' : Path (k+1) P X := by
    intro i hi
    cases i with
    | zero =>
      change Link (liftEighty (reversedCutProfile u.val C k 0))
        (liftEighty (cutColumnEighty u.val C k)) (liftEighty stockProfile)
      rw [hstart]
      exact hinner
    | succ i =>
      change Link (liftEighty (reversedCutProfile u.val C k (i+1)))
        (liftEighty (reversedCutColumn u.val C k i))
        (liftEighty (reversedCutProfile u.val C k i))
      exact hpath i (by omega)
  have hend' : liftEighty (P (k+1))=
      liftEighty (fun t : Time80 => donorPort u.val t.val) := hend
  exact (no_finite_twelve_six_to_cut_donor_path u (k+1) P X rfl hpath') hend'

#print axioms actual_cut_twelve_six_predecessor
#print axioms no_compact_cut_twelve_six_column
end Rec0Rotation.CompactTwelveSixColumnExclusion
