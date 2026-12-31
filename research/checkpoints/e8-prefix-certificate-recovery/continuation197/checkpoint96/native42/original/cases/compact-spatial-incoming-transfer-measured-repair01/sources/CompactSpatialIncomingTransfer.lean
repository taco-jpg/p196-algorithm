import CompactSpatialTwelveSecondSourceInverse
import Lean.PrivateName

/-! An explicit original predecessor transfer over all of Time240.
The target profile is arbitrary. Its high-carry bound is stated separately.
Only odd carry-exception bits and even source low bits are selected; the
column and all source Port fields are then computed. -/
namespace Rec0Rotation.CompactSpatialIncomingTransfer
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveSecondExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Lean in
macro "incomingTransferOriginalPhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase)
open Lean in
macro "incomingTransferSourceUnique" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveSourceInverse
    `Rec0Rotation.CompactSpatialTwelveSourceInverse.source_unique)

/-- The two boundary residues both denote the physical coefficient9. -/
def residueValue (lo hi r : Nat) : Nat :=
  if (hi=0 ∧ r=9) ∨ (hi=1 ∧ r=0) then 9 else 10*lo+r-hi

def growingValue (q : Port) : Nat := residueValue q.lo q.hi q.delay

/-- e=1 selects the exceptional odd coefficient9; e=0 is the regular branch. -/
def oddValue (q : Port) (y : Nat) (e : Fin 2) : Nat :=
  if e.val=1 then 9 else (y+20*q.lo-q.hi)/2

def movingValue (q : Port) (y : Nat) : Nat :=
  residueValue q.lo q.hi (y-q.delay)

/-- All look-ahead indices are original tick indices, including239→0. -/
def predecessorColumn (q : Profile) (O : Time → Fin 2) : Column :=
  fun i =>
    match i.val%4 with
    | 0 => movingValue (q i)
        (oddValue (q (tick i)) (growingValue (q (tick (tick i)))) (O (tick i)))
    | 1 => oddValue (q i) (growingValue (q (tick i))) (O i)
    | 2 => growingValue (q i)
    | _ => oddValue (q i)
        (movingValue (q (tick i))
          (oddValue (q (tick (tick i))) (growingValue (q (tick (tick (tick i)))))
            (O (tick (tick i))))) (O i)

def predecessorLow (q : Profile) (O M : Time → Fin 2) (i : Time) : Nat :=
  if i.val%2=0 then (M i).val
  else (predecessorColumn q O (tick i)+(q i).hi)%2

def predecessorProfile (q : Profile) (O M : Time → Fin 2) : Profile :=
  fun i =>
    let x:=predecessorColumn q O i
    let y:=predecessorColumn q O (tick i)
    let l:=predecessorLow q O M i
    ⟨l,(x+(q i).hi)/10,
      if i.val%4=0 then (x+l)%10
      else if i.val%2=0 then y-(x+l)%10 else 0⟩

/-- Explicit arithmetic conditions; no Step, Link, or existential column is hidden here. -/
def CarryCompatible (q : Profile) (O M : Time → Fin 2) : Prop :=
  ∀ i : Time,
    let x:=predecessorColumn q O i
    let y:=predecessorColumn q O (tick i)
    let l:=predecessorLow q O M i
    x≤18 ∧ (x+l)/10=(q i).lo ∧
    if i.val%2=0 then
      if i.val%4=0 then (q i).delay≤y ∧ y≤(q i).delay+9
      else (q i).delay≤9 ∧ (x+l)%10≤y ∧ y≤(x+l)%10+9
    else
      (q i).delay=0 ∧
      if (O i).val=1 then y=9 ∧ (q i).lo≠(q i).hi
      else (q i).hi≤y+20*(q i).lo ∧ (x+(q i).hi)/10=(q i).lo

private theorem quotient_away_nine (x a b : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hn : x≠9) :
    (x+a)/10=(x+b)/10 := by
  omega

private theorem residue_recover (x a lo hi r : Nat)
    (hx : x≤18) (ha : a≤1) (hh : hi≤1)
    (hl : (x+a)/10=lo) (hr : (x+hi)%10=r) :
    x=residueValue lo hi r := by
  by_cases he : (hi=0 ∧ r=9) ∨ (hi=1 ∧ r=0)
  · simp only [residueValue,he,ite_true]
    rcases he with ⟨hh0,hr9⟩ | ⟨hh1,hr0⟩ <;> omega
  · have hn : x≠9 := by
      intro h9
      have hc : hi=0 ∨ hi=1 := by omega
      rcases hc with h0 | h1
      · have hres : r=9 := by omega
        exact he (Or.inl ⟨h0,hres⟩)
      · have hres : r=0 := by omega
        exact he (Or.inr ⟨h1,hres⟩)
    have hq := quotient_away_nine x a hi hx ha hh hn
    simp only [residueValue,he,ite_false]
    omega

private theorem residue_correct (lo hi r : Nat) (hh : hi≤1) (hr : r≤9) :
    (residueValue lo hi r+hi)%10=r := by
  by_cases he : (hi=0 ∧ r=9) ∨ (hi=1 ∧ r=0)
  · rcases he with ⟨h0,h9⟩ | ⟨h1,hz⟩
    · simp [residueValue,h0,h9]
    · simp [residueValue,h1,hz]
  · have hrh : hi≤r := by omega
    simp only [residueValue,he,ite_false]
    omega

private theorem growing_data (p q : Port) (x y : Nat)
    (hh : q.hi≤1) (h : Step 2 p x y q) :
    x=growingValue q ∧ q.delay≤9 ∧
    (x+p.lo)%10≤y ∧ y≤(x+p.lo)%10+9 := by
  have hv : p.lo≤1 := h.1.1
  have hx : x≤18 := h.2.1
  have hl : (x+p.lo)/10=q.lo := h.2.2.2.1
  have hr : (x+q.hi)%10=q.delay := by
    symm
    simpa [W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance]
      using h.2.2.2.2.2.2
  have hc := residue_recover x p.lo q.lo q.hi q.delay hx hv hh hl hr
  refine ⟨hc,?_⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] at h
  omega

private theorem moving_data (p q : Port) (x y : Nat)
    (hh : q.hi≤1) (h : Step 0 p x y q) :
    x=movingValue q y ∧ q.delay≤y ∧ y≤q.delay+9 := by
  have hv : p.lo≤1 := h.1.1
  have hx : x≤18 := h.2.1
  have hl : (x+p.lo)/10=q.lo := h.2.2.2.1
  have hr : (x+q.hi)%10+q.delay=y := by
    simpa [W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance]
      using h.2.2.2.2.2.2
  have he : (x+q.hi)%10=y-q.delay := by omega
  have hc := residue_recover x p.lo q.lo q.hi (y-q.delay) hx hv hh hl he
  exact ⟨hc,by omega,by omega⟩

private theorem odd_data (p q : Port) (x y : Nat)
    (hh : q.hi≤1) (h : Step 1 p x y q) :
    p.lo=(y+q.hi)%2 ∧ q.delay=0 ∧
    (if p.hi=q.lo then
      q.hi≤y+20*q.lo ∧ x=(y+20*q.lo-q.hi)/2
     else y=9 ∧ q.lo≠q.hi ∧ x=9) := by
  have hlow : p.lo≤1 := h.1.1
  have hx : x≤18 := h.2.1
  have hl : (x+p.lo)/10=q.lo := h.2.2.2.1
  have hhigh : (x+q.hi)/10=p.hi := h.2.2.2.2.1
  have hemit : (x+p.lo)%10+(x+q.hi)%10=y := by
    simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance]
      using h.2.2.2.2.2.1
  have hd : q.delay=0 := by
    simpa [W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance]
      using h.2.2.2.2.2.2
  have hpar : p.lo=(y+q.hi)%2 := by omega
  refine ⟨hpar,hd,?_⟩
  by_cases hr : p.hi=q.lo
  · simp only [hr,ite_true]
    omega
  · simp only [hr,ite_false]
    have hx9 : x=9 := by
      by_cases hn : x=9
      · exact hn
      · have hq := quotient_away_nine x p.lo q.hi hx hlow hh hn
        exact False.elim (by omega)
    have hhi : p.hi=q.hi := by omega
    have hlo : q.lo=p.lo := by omega
    have hneq : q.lo≠q.hi := by omega
    have hy : y=9 := by omega
    exact ⟨hy,hneq,hx9⟩

private theorem tick_four (i : Time) : (tick i).val%4=(i.val+1)%4 := by
  dsimp only [W20Spatial.tick]
  omega

private theorem column_growing (q : Profile) (O : Time → Fin 2)
    (i : Time) (hi : i.val%4=2) :
    predecessorColumn q O i=growingValue (q i) := by
  simp only [predecessorColumn,hi]

private theorem column_moving (q : Profile) (O : Time → Fin 2)
    (i : Time) (hi : i.val%4=0) :
    predecessorColumn q O i=movingValue (q i) (predecessorColumn q O (tick i)) := by
  have ht : (tick i).val%4=1 := by have h:=tick_four i; omega
  simp only [predecessorColumn,hi,ht]

private theorem column_odd (q : Profile) (O : Time → Fin 2)
    (i : Time) (hi : i.val%2≠0) :
    predecessorColumn q O i=oddValue (q i) (predecessorColumn q O (tick i)) (O i) := by
  have hc : i.val%4=1 ∨ i.val%4=3 := by omega
  rcases hc with h1 | h3
  · have ht : (tick i).val%4=2 := by have h:=tick_four i; omega
    simp only [predecessorColumn,h1,ht]
  · have ht : (tick i).val%4=0 := by have h:=tick_four i; omega
    simp only [predecessorColumn,h3,ht]

private theorem low_bound (q : Profile) (O M : Time → Fin 2) (i : Time) :
    predecessorLow q O M i≤1 := by
  by_cases hi : i.val%2=0
  · have hm:=(M i).isLt
    simpa only [predecessorLow,hi,ite_true] using (show (M i).val≤1 by omega)
  · simp only [predecessorLow,hi,ite_false]
    omega

private theorem phase_step {p q : Profile} {x : Column}
    (h : Link p x q) (i : Time) :
    Step (i.val%4) (p i) (x i) (x (tick i)) (q i) :=
  (incomingTransferOriginalPhase i.val (p i) (q i) (x i) (x (tick i))).mp (h i)

private theorem odd_step {p q : Profile} {x : Column}
    (h : Link p x q) (i : Time) (hi : i.val%2≠0) :
    Step 1 (p i) (x i) (x (tick i)) (q i) := by
  have hs:=phase_step h i
  have hc : i.val%4=1 ∨ i.val%4=3 := by omega
  rcases hc with hm | hm <;>
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hm] using hs

private theorem build_moving (q : Port) (x y l : Nat)
    (hh : q.hi≤1) (hl : l≤1) (hx : x≤18) (hy : y≤18)
    (hcarry : (x+l)/10=q.lo) (hwindow : q.delay≤y ∧ y≤q.delay+9)
    (hvalue : x=movingValue q y) :
    Step 0 ⟨l,(x+q.hi)/10,(x+l)%10⟩ x y q := by
  have hr : (x+q.hi)%10=y-q.delay := by
    have hd:=residue_correct q.lo q.hi (y-q.delay) hh (by omega)
    simpa only [hvalue,movingValue] using hd
  have hhigh : (x+q.hi)/10≤1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] <;> omega

private theorem build_growing (q : Port) (x y l : Nat)
    (hh : q.hi≤1) (hl : l≤1) (hx : x≤18) (hy : y≤18)
    (hcarry : (x+l)/10=q.lo)
    (hwindow : q.delay≤9 ∧ (x+l)%10≤y ∧ y≤(x+l)%10+9)
    (hvalue : x=growingValue q) :
    Step 2 ⟨l,(x+q.hi)/10,y-(x+l)%10⟩ x y q := by
  have hr : (x+q.hi)%10=q.delay := by
    have hd:=residue_correct q.lo q.hi q.delay hh hwindow.1
    simpa only [hvalue,growingValue] using hd
  have hhigh : (x+q.hi)/10≤1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] <;> omega

private theorem build_odd (q : Port) (x y : Nat) (e : Fin 2)
    (hh : q.hi≤1) (hx : x≤18) (hy : y≤18)
    (hcarry : (x+(y+q.hi)%2)/10=q.lo) (hdelay : q.delay=0)
    (hchoice : if e.val=1 then y=9 ∧ q.lo≠q.hi
      else q.hi≤y+20*q.lo ∧ (x+q.hi)/10=q.lo)
    (hvalue : x=oddValue q y e) :
    Step 1 ⟨(y+q.hi)%2,(x+q.hi)/10,0⟩ x y q := by
  have hemit : (x+(y+q.hi)%2)%10+(x+q.hi)%10=y := by
    by_cases he : e.val=1
    · have hc : y=9 ∧ q.lo≠q.hi := by simpa only [he,ite_true] using hchoice
      have hx9 : x=9 := by simpa only [oddValue,he,ite_true] using hvalue
      have hb : q.hi=0 ∨ q.hi=1 := by omega
      rcases hb with hq | hq <;> simp [hx9,hc.1,hq]
    · have hc : q.hi≤y+20*q.lo ∧ (x+q.hi)/10=q.lo := by
        simpa only [he,ite_false] using hchoice
      have hxv : x=(y+20*q.lo-q.hi)/2 := by
        simpa only [oddValue,he,ite_false] using hvalue
      omega
  have hhigh : (x+q.hi)/10≤1 := by omega
  have hlow : (y+q.hi)%2≤1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance,hdelay] <;> omega

private theorem link_of_compatible (q : Profile) (O M : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (h : CarryCompatible q O M) :
    Link (predecessorProfile q O M) (predecessorColumn q O) q := by
  intro i
  let x:=predecessorColumn q O i
  let y:=predecessorColumn q O (tick i)
  let l:=predecessorLow q O M i
  have hc:=h i
  have hx : x≤18 := hc.1
  have hy : y≤18 := (h (tick i)).1
  have hl : l≤1 := low_bound q O M i
  have hcarry : (x+l)/10=(q i).lo := hc.2.1
  by_cases he : i.val%2=0
  · by_cases hm : i.val%4=0
    · have hw : (q i).delay≤y ∧ y≤(q i).delay+9 := by
        simpa only [he,hm,ite_true] using hc.2.2
      have hv : x=movingValue (q i) y := column_moving q O i hm
      have hb:=build_moving (q i) x y l (hhi i) hl hx hy hcarry hw hv
      simpa [x,y,l,predecessorProfile,Step,Valid,Legal,Emit,W20Spatial.Bind,
        W20ScalarT240.clock,W20ScalarT240.advance,he,hm] using hb
    · have hg : i.val%4=2 := by omega
      have hw : (q i).delay≤9 ∧ (x+l)%10≤y ∧ y≤(x+l)%10+9 := by
        simpa only [he,hm,ite_true,ite_false] using hc.2.2
      have hv : x=growingValue (q i) := column_growing q O i hg
      have hb:=build_growing (q i) x y l (hhi i) hl hx hy hcarry hw hv
      simpa [x,y,l,predecessorProfile,Step,Valid,Legal,Emit,W20Spatial.Bind,
        W20ScalarT240.clock,W20ScalarT240.advance,he,hm] using hb
  · have hm : i.val%4≠0 := by omega
    have hw : (q i).delay=0 ∧
        (if (O i).val=1 then y=9 ∧ (q i).lo≠(q i).hi
         else (q i).hi≤y+20*(q i).lo ∧ (x+(q i).hi)/10=(q i).lo) := by
      simpa only [he,ite_false] using hc.2.2
    have hv : x=oddValue (q i) y (O i) := column_odd q O i he
    have hcarry' : (x+(y+(q i).hi)%2)/10=(q i).lo := by
      simpa only [l,predecessorLow,he,ite_false] using hcarry
    have hb:=build_odd (q i) x y (O i) (hhi i) hx hy hcarry' hw.1 hw.2 hv
    simpa [x,y,l,predecessorProfile,predecessorLow,Step,Valid,Legal,Emit,
      W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,he,hm] using hb

private theorem odd_recover (p q : Port) (x y : Nat) (e : Fin 2)
    (hh : q.hi≤1) (h : Step 1 p x y q)
    (he : e.val=1 ↔ p.hi≠q.lo) :
    x=oddValue q y e := by
  have hd:=odd_data p q x y hh h
  by_cases hr : p.hi=q.lo
  · have hn : e.val≠1 := by intro hv; exact (he.mp hv) hr
    have hc : q.hi≤y+20*q.lo ∧ x=(y+20*q.lo-q.hi)/2 := by
      simpa only [hr,ite_true] using hd.2.2
    simpa only [oddValue,hn,ite_false] using hc.2
  · have hv : e.val=1 := he.mpr hr
    have hc : y=9 ∧ q.lo≠q.hi ∧ x=9 := by
      simpa only [hr,ite_false] using hd.2.2
    simpa only [oddValue,hv,ite_true] using hc.2.2

private theorem recover_column (p q : Profile) (x : Column) (O : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (h : Link p x q)
    (hO : ∀ i, i.val%2≠0 → ((O i).val=1 ↔ (p i).hi≠(q i).lo)) :
    x=predecessorColumn q O := by
  have hg (i : Time) (hi : i.val%4=2) : x i=growingValue (q i) := by
    have hs : Step 2 (p i) (x i) (x (tick i)) (q i) := by
      simpa only [hi] using phase_step h i
    exact (growing_data (p i) (q i) (x i) (x (tick i)) (hhi i) hs).1
  have hm (i : Time) (hi : i.val%4=0) :
      x i=movingValue (q i) (x (tick i)) := by
    have hs : Step 0 (p i) (x i) (x (tick i)) (q i) := by
      simpa only [hi] using phase_step h i
    exact (moving_data (p i) (q i) (x i) (x (tick i)) (hhi i) hs).1
  have ho (i : Time) (hi : i.val%2≠0) :
      x i=oddValue (q i) (x (tick i)) (O i) :=
    odd_recover (p i) (q i) (x i) (x (tick i)) (O i)
      (hhi i) (odd_step h i hi) (hO i hi)
  funext i
  have hcases : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have ht1 : (tick i).val%4=1 := by have ht:=tick_four i; omega
    have ht2 : (tick (tick i)).val%4=2 := by have ht:=tick_four (tick i); omega
    have hx1:=ho (tick i) (by omega)
    have hx2:=hg (tick (tick i)) ht2
    simpa only [predecessorColumn,h0,hx1,hx2] using hm i h0
  · have ht2 : (tick i).val%4=2 := by have ht:=tick_four i; omega
    have hx2:=hg (tick i) ht2
    simpa only [predecessorColumn,h1,hx2] using ho i (by omega)
  · simpa only [predecessorColumn,h2] using hg i h2
  · have ht0 : (tick i).val%4=0 := by have ht:=tick_four i; omega
    have ht1 : (tick (tick i)).val%4=1 := by have ht:=tick_four (tick i); omega
    have ht2 : (tick (tick (tick i))).val%4=2 := by
      have ht:=tick_four (tick (tick i)); omega
    have hx0:=hm (tick i) ht0
    have hx1:=ho (tick (tick i)) (by omega)
    have hx2:=hg (tick (tick (tick i))) ht2
    simpa only [predecessorColumn,h3,hx0,hx1,hx2] using ho i (by omega)

private theorem compatible_of_actual (p q : Profile) (x : Column)
    (O M : Time → Fin 2) (hhi : ∀ i, (q i).hi≤1) (h : Link p x q)
    (hO : ∀ i, i.val%2≠0 → ((O i).val=1 ↔ (p i).hi≠(q i).lo))
    (hM : ∀ i, (M i).val=(p i).lo)
    (hx : x=predecessorColumn q O) : CarryCompatible q O M := by
  have hl (i : Time) : predecessorLow q O M i=(p i).lo := by
    by_cases he : i.val%2=0
    · simpa only [predecessorLow,he,ite_true] using hM i
    · have hd:=odd_data (p i) (q i) (x i) (x (tick i)) (hhi i) (odd_step h i he)
      simpa only [predecessorLow,he,ite_false,hx] using hd.1.symm
  intro i
  have hbound : predecessorColumn q O i≤18 := by
    simpa only [hx] using (h i).2.1
  have hcarry :
      (predecessorColumn q O i+predecessorLow q O M i)/10=(q i).lo := by
    simpa only [hx,hl i] using (h i).2.2.2.1
  refine ⟨hbound,hcarry,?_⟩
  by_cases he : i.val%2=0
  · by_cases hm : i.val%4=0
    · have hs : Step 0 (p i) (x i) (x (tick i)) (q i) := by
        simpa only [hm] using phase_step h i
      have hd:=moving_data (p i) (q i) (x i) (x (tick i)) (hhi i) hs
      simpa only [he,hm,ite_true,hx] using hd.2
    · have hg : i.val%4=2 := by omega
      have hs : Step 2 (p i) (x i) (x (tick i)) (q i) := by
        simpa only [hg] using phase_step h i
      have hd:=growing_data (p i) (q i) (x i) (x (tick i)) (hhi i) hs
      simpa only [he,hm,ite_true,ite_false,hx,hl i] using hd.2
  · have hd:=odd_data (p i) (q i) (x i) (x (tick i)) (hhi i) (odd_step h i he)
    by_cases ho : (O i).val=1
    · have hr : (p i).hi≠(q i).lo := (hO i he).mp ho
      have hc : x (tick i)=9 ∧ (q i).lo≠(q i).hi ∧ x i=9 := by
        simpa only [hr,ite_false] using hd.2.2
      have ht : (q i).delay=0 ∧ x (tick i)=9 ∧ (q i).lo≠(q i).hi :=
        ⟨hd.2.1,hc.1,hc.2.1⟩
      simpa only [he,ho,ite_true,ite_false,hx] using ht
    · have hr : (p i).hi=(q i).lo := by
        by_cases hp : (p i).hi=(q i).lo
        · exact hp
        · exact False.elim (ho ((hO i he).mpr hp))
      have hc : (q i).hi≤x (tick i)+20*(q i).lo ∧
          x i=(x (tick i)+20*(q i).lo-(q i).hi)/2 := by
        simpa only [hr,ite_true] using hd.2.2
      have hh : (x i+(q i).hi)/10=(q i).lo :=
        ((h i).2.2.2.2.1).trans hr
      have ht : (q i).delay=0 ∧ (q i).hi≤x (tick i)+20*(q i).lo ∧
          (x i+(q i).hi)/10=(q i).lo := ⟨hd.2.1,hc.1,hh⟩
      simpa only [he,ho,ite_true,ite_false,hx] using ht

/-- Every actual incoming Link has the explicit transfer form. The target
high-carry bound is an explicit hypothesis, not inferred from Step.
The residual CarryCompatible predicate contains arithmetic only. -/
theorem incoming_transfer_iff (p q : Profile) (x : Column)
    (hhi : ∀ i, (q i).hi≤1) :
    Link p x q ↔
    ∃ O M : Time → Fin 2,
      p=predecessorProfile q O M ∧ x=predecessorColumn q O ∧
      (∀ i, (M i).val=(p i).lo) ∧
      (∀ i, i.val%2≠0 → ((O i).val=1 ↔ (p i).hi≠(q i).lo)) ∧
      CarryCompatible q O M := by
  constructor
  · intro h
    let O : Time → Fin 2 := fun i => if (p i).hi=(q i).lo then 0 else 1
    let M : Time → Fin 2 := fun i =>
      ⟨(p i).lo,by have hb : (p i).lo≤1 := (h i).1.1; omega⟩
    have hO : ∀ i, i.val%2≠0 → ((O i).val=1 ↔ (p i).hi≠(q i).lo) := by
      intro i _
      by_cases hh : (p i).hi=(q i).lo <;> simp [O,hh]
    have hM (i : Time) : (M i).val=(p i).lo := rfl
    have hx:=recover_column p q x O hhi h hO
    have hcompat:=compatible_of_actual p q x O M hhi h hO hM hx
    have ha : Link p (predecessorColumn q O) q := by
      simpa only [hx] using h
    have hc:=link_of_compatible q O M hhi hcompat
    have hp : p=predecessorProfile q O M := by
      funext i
      apply incomingTransferSourceUnique i.val (predecessorColumn q O i)
        (predecessorColumn q O (tick i)) (p i) (predecessorProfile q O M i)
        (q i) (ha i) (hc i)
      intro he
      change (p i).lo=predecessorLow q O M i
      simpa only [predecessorLow,he,ite_true] using (hM i).symm
    exact ⟨O,M,hp,hx,hM,hO,hcompat⟩
  · rintro ⟨O,M,hp,hx,_,_,hcompat⟩
    simpa only [hp,hx] using link_of_compatible q O M hhi hcompat

/-- Concrete constructive use for the complete five-word Second family.
The only new premise is its explicit arithmetic transfer certificate.
Both resulting Links use the same computed middle profile. -/
theorem second_family_transfer (B C D E F : TwelveBlock → Fin 2)
    (N O M : Time → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val)
    (h2 : ∀ i, (phase i).val=2 →
      (N i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(N i).val)
    (hcarry : CarryCompatible (outerProfile B C D E F N) O M) :
    Link (predecessorProfile (outerProfile B C D E F N) O M)
      (predecessorColumn (outerProfile B C D E F N) O) (outerProfile B C D E F N) ∧
    Link (outerProfile B C D E F N) (outerColumn B C D E F)
      (innerProfile B C D E F) := by
  have hs:=second_extension_link B C D E F N hBD hEB h2 h6
  have hhi (i : Time) : (outerProfile B C D E F N i).hi≤1 := (hs i).1.2.1
  exact ⟨link_of_compatible (outerProfile B C D E F N) O M hhi hcarry,hs⟩

#print axioms incoming_transfer_iff
#print axioms second_family_transfer
end Rec0Rotation.CompactSpatialIncomingTransfer
