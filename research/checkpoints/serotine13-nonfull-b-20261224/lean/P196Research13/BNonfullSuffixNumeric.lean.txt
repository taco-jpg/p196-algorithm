import P196.Direct196Overflow.ZeroGapBSecond

/-! A new terminal obstruction for the shortest NONFULL B word.
The twelve affine rows are reused verbatim from BTwoOverflowObstruction.
This module proves only the new suffix/centre arithmetic; the old invariant
and the actual-history bridge are separate dependencies, not assumptions
silently discharged by this finite check. -/
namespace P196Research13.BNonfullSuffixNumeric

abbrev GState := Direct196Overflow.ZeroGapBSecond.State
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

structure Ports where
  pl : Nat
  ph : Nat
  pd : Nat
  ol : Nat
  oh : Nat
  od : Nat
  nl : Nat
  nh : Nat
  deriving DecidableEq

def Bounded (u : Ports) : Prop :=
  u.pl ≤ 1 ∧ u.ph ≤ 1 ∧ u.pd ≤ 9 ∧ u.ol ≤ 1 ∧
  u.oh ≤ 1 ∧ u.od ≤ 9 ∧ u.nl ≤ 1 ∧ u.nh ≤ 1

def row (u : Ports) (g : GState) (fb sb sl tl th : Nat) (s : GState) : Bool :=
  (u.pd + u.pl + 1 == fb + u.ph) &&
  (u.od + u.ol + 1 == sb + u.oh) &&
  (u.ol == sl) && (u.nl == tl) && (u.nh == th) && decide (g = s)

def profile (u : Ports) (g : GState) : Bool :=
  row u g 9 8 0 0 1 .s11 || row u g 2 0 0 1 0 .s10 ||
  row u g 9 0 0 1 0 .s10 || row u g 0 3 1 0 1 .s00 ||
  row u g 4 3 1 0 1 .s00 || row u g 7 6 1 0 0 .s10 ||
  row u g 4 11 1 0 1 .s10 || row u g 2 5 0 1 1 .s10 ||
  row u g 7 11 1 0 1 .s10 || row u g 11 3 0 1 0 .s00 ||
  row u g 7 8 0 1 1 .s00 || row u g 8 5 1 1 1 .s01

def first (u : Ports) (a : Nat) : Nat := (a + u.pl) % 10 + u.pd
def second (u : Ports) (a : Nat) : Nat := (first u a + u.ol) % 10 + u.od
def output (u : Ports) (a e : Nat) : Nat :=
  (second u a + u.nl) % 10 + (second u a + e) % 10
def Controls (u : Ports) (a b c e : Nat) : Prop :=
  a ≤ 18 ∧ b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
  (a + b) / 10 = u.ph ∧ (first u a + c) / 10 = u.oh ∧
  (second u a + e) / 10 = u.nh
instance (u : Ports) (a b c e : Nat) : Decidable (Controls u a b c e) := by
  unfold Controls
  infer_instance
def advance (u : Ports) (a b c e : Nat) : Ports :=
  ⟨(a + u.pl) / 10,b,(a + b) % 10,
   (first u a + u.ol) / 10,c,(first u a + c) % 10,
   (second u a + u.nl) / 10,e⟩
def centreInput (u : Ports) : Nat := (2 * u.pd + u.ol) % 10 + u.od
def Closes (u : Ports) (y : Nat) : Prop :=
  u.pl = u.ph ∧ (2 * u.pd + u.ol) / 10 = u.oh ∧
  ∃ e : Fin 2,
    (centreInput u + e.val) / 10 = u.nh ∧
    (centreInput u + u.nl) / 10 = e.val ∧
    (centreInput u + u.nl) % 10 + (centreInput u + e.val) % 10 = y
instance (u : Ports) (y : Nat) : Decidable (Closes u y) := by
  unfold Closes
  infer_instance

def suffixFirst : GState → Nat
  | .s00 | .s10 => 7
  | .s01 | .s11 => 17
def suffixLast : GState → Nat
  | .s00 | .s01 => 12
  | .s11 | .s10 => 2

private def CheckAt (g : GState) : Prop :=
  ∀ (pl ph : Fin 2) (pd : Fin 10) (ol oh : Fin 2)
    (od : Fin 10) (nl nh : Fin 2),
    let u : Ports := ⟨pl.val,ph.val,pd.val,ol.val,oh.val,od.val,nl.val,nh.val⟩
    profile u g = true → ∀ (a : Fin 19) (b c e : Fin 2),
      Controls u a.val b.val c.val e.val →
      output u a.val e.val = suffixFirst g →
      ¬ Closes (advance u a.val b.val c.val e.val) (suffixLast g)

private theorem check00 : CheckAt .s00 := by unfold CheckAt; decide +kernel
private theorem check01 : CheckAt .s01 := by unfold CheckAt; decide +kernel
private theorem check11 : CheckAt .s11 := by unfold CheckAt; decide +kernel
private theorem check10 : CheckAt .s10 := by unfold CheckAt; decide +kernel

/-- Every port tuple in the reused affine invariant fails the genuine
two-letter terminal suffix after one remaining source-half transition. -/
theorem profile_no_suffix (u : Ports) (g : GState) (a b c e : Nat)
    (hu : Bounded u) (hg : profile u g = true)
    (hc : Controls u a b c e) (hy : output u a e = suffixFirst g) :
    ¬ Closes (advance u a b c e) (suffixLast g) := by
  rcases hu with ⟨hpl,hph,hpd,hol,hoh,hod,hnl,hnh⟩
  have chk : CheckAt g := by
    cases g with
    | s00 => exact check00
    | s01 => exact check01
    | s11 => exact check11
    | s10 => exact check10
  exact chk ⟨u.pl,by omega⟩ ⟨u.ph,by omega⟩ ⟨u.pd,by omega⟩
    ⟨u.ol,by omega⟩ ⟨u.oh,by omega⟩ ⟨u.od,by omega⟩
    ⟨u.nl,by omega⟩ ⟨u.nh,by omega⟩ hg
    ⟨a,by have := hc.1; omega⟩ ⟨b,by have := hc.2.1; omega⟩
    ⟨c,by have := hc.2.2.1; omega⟩ ⟨e,by have := hc.2.2.2.1; omega⟩ hc hy

#print axioms profile_no_suffix
end P196Research13.BNonfullSuffixNumeric
