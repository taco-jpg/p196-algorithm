import Lean.Elab.Command
import P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn

/-!
Exact padding commutation for the original folded-word update.
The existing central zero stock is a hypothesis, including its true center.
The diagonal recurrence is a derived identity for the quiet-gap family;
it is not an alternate definition of the literal196 orbit or a safety claim.
The post-split formula still uses the unchanged original forward dynamics.
Authoring-time status: no compiler, official checker or imported driver has run.
Later exact verification records determine the qualification of these bytes.
-/
namespace P196.OriginalCountObserver.QuietGapPaddingCommutation

open Lean Elab
open Lean.Elab.Command (modifyScope)
open OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

elab "use_padding_inverse " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.QuietGapInverseStock
      (`P196.OriginalCountObserver.QuietGapInverseStock ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

elab "use_padding_stock " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn
      (`P196.OriginalCountObserver.QuietGapNoFixedPaddingReturn ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

elab "use_padding_family " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.FirstHit89QuietGapFamily
      (`P196.OriginalCountObserver.FirstHit89QuietGapFamily ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_padding_inverse ready_pair_path path_end_shape port_bounds path_overflow
use_padding_stock path_split_input zero_low zero_input_high family_zero_stock
use_padding_family quiet padded_path_semantics

/-- Insert genuine zero pairs immediately before the unchanged true center. -/
def padZero (w : Word) (k : Nat) : Word :=
  ⟨w.pairs ++ List.replicate k 0, w.center⟩

/-- The original orbit of the member whose initial padding equals its clock. -/
def diagonal (n : Nat) : Word := forward n (family n)

private theorem stock_terminal_quiet (w : Word) (b : Nat)
    (ys : List Nat) (t : State) (hb : b ≤ 1)
    (hp : PairPath (initial b) w.pairs ys t)
    (ht : Terminal t w.center) (hz : ZeroStock w 1) :
    t = quiet b := by
  obtain ⟨⟨front,hpairs⟩,hc⟩ := hz
  rw [hpairs] at hp
  obtain ⟨a,back,s,hys,hfront,htail⟩ :=
    path_split_input front (List.replicate 1 0) hp
  have hsl : s.low ≤ 1 := by
    by_cases hf : front = []
    · subst front
      cases hfront
      change 0 ≤ 1
      decide
    · exact (port_bounds
        (path_end_shape hfront hb (by change 0 ≤ 1; decide) hf)).2
  have hbs : s.overflow = b := (path_overflow hfront).symm
  simp only [List.replicate_succ,List.replicate_zero] at htail
  cases htail with
  | @cons s u t q xs zs he hrest =>
    cases hrest
    have hul : u.low = 0 := zero_low he hsl
    have huh : u.high = 0 :=
      zero_input_high 0 (PairPath.nil u) hul ht hc
    have hdiv : s.low / 10 = 0 := by omega
    calc
      u = nextState s 0 u.high := he.2.2.2.2
      _ = quiet b := by
        simp [nextState,quiet,hbs,huh,hdiv]

/-- Padding commutes with one original step whenever a genuine central zero
pair is already present. No observer quotient or alternate update is used. -/
theorem step_pad_zero (w : Word) (k : Nat)
    (hr : Ready w) (hz : ZeroStock w 1) :
    stepWord (padZero w k) = padZero (stepWord w) k := by
  obtain ⟨b,ys,t,hb,hpath,ht,hstep⟩ := ready_pair_path w hr
  have hquiet := stock_terminal_quiet w b ys t hb hpath ht hz
  rw [hquiet] at hpath ht hstep
  have hextra :
      terminalExtra (quiet b) w.center = none ∨
      terminalExtra (quiet b) w.center = some 0 := by
    have hc := hz.2
    by_cases hg : b = 0
    · rcases hc with hc | hc <;>
        simp [terminalExtra,quiet,hg,hc]
    · rcases hc with hc | hc <;>
        simp [terminalExtra,quiet,hg,hc]
  have hpadded := padded_path_semantics b hb w.pairs ys w.center k
    hpath ht hextra
  calc
    stepWord (padZero w k) =
        ⟨(ys ++ (terminalExtra (quiet b) w.center).toList) ++
          List.replicate k 0, terminalCenter (quiet b) w.center⟩ :=
      hpadded.2
    _ = padZero (stepWord w) k := by rw [hstep]; rfl

private theorem stock_one (w : Word) (n : Nat)
    (hz : ZeroStock w (n+1)) : ZeroStock w 1 := by
  obtain ⟨⟨front,hpairs⟩,hc⟩ := hz
  refine ⟨⟨front ++ List.replicate n 0,?_⟩,hc⟩
  change w.pairs = (front ++ List.replicate n 0) ++ [0]
  rw [hpairs,List.replicate_succ',List.append_assoc]

/-- Every available zero pair pays for one use of the original commutation
law. The same original word and true center are retained throughout. -/
theorem forward_pad_zero (n k : Nat) (w : Word)
    (hr : Ready w) (hz : ZeroStock w n) :
    forward n (padZero w k) = padZero (forward n w) k := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change forward n (stepWord (padZero w k)) =
      padZero (forward n (stepWord w)) k
    rw [step_pad_zero w k hr (stock_one w n hz)]
    have hready : Ready (stepWord w) :=
      P196.OriginalArithmeticGuard.ready_foldPrefix
        (NormalizationBridge.admissible_next _ _ (ready_admissible hr))
    exact ih (stepWord w) hready (zero_stock_step w n hr hz)

private theorem family_pad (d k : Nat) :
    family (d+k) = padZero (family d) k := by
  change (⟨[8,8,1,3,2,0,0,0,2,3,1,8,8] ++ List.replicate (d+k) 0,
      some 0⟩ : Word) =
    ⟨([8,8,1,3,2,0,0,0,2,3,1,8,8] ++ List.replicate d 0) ++
      List.replicate k 0, some 0⟩
  rw [← List.replicate_append_replicate (n := d) (m := k) (a := 0),
    List.append_assoc]

/-- The exact diagonal identity at the padding-index clock d. -/
theorem family_diagonal_padding (d k : Nat) :
    forward d (family (d+k)) = padZero (forward d (family d)) k := by
  rw [family_pad d k]
  exact forward_pad_zero d k (family d)
    (history_ready 10 _ (family_history_ten d)).1 (family_zero_stock d)

private theorem forward_succ_last (n : Nat) (w : Word) :
    forward (n+1) w = stepWord (forward n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (stepWord w)

private theorem forward_add (n m : Nat) (w : Word) :
    forward (n+m) w = forward m (forward n w) := by
  induction n generalizing w with
  | zero => simp only [Nat.zero_add,forward]
  | succ n ih =>
    rw [Nat.succ_add]
    change forward (n+m) (stepWord w) = forward m (forward n (stepWord w))
    exact ih (stepWord w)

theorem diagonal_zero : diagonal 0 = family 0 := rfl

/-- A closed recurrence for the exact padding-index diagonal. Its transition
is the original stepWord after insertion of one genuine central zero pair. -/
theorem diagonal_succ (n : Nat) :
    diagonal (n+1) = stepWord (padZero (diagonal n) 1) := by
  unfold diagonal
  rw [forward_succ_last n (family (n+1)),family_diagonal_padding n 1]

/-- At and before the k-step algebraic split, the same original orbit is the
current diagonal word with its exact remaining padding. Physical contact is
not asserted: the diagonal word may itself retain additional central zeros. -/
theorem family_before_split (r k : Nat) (hrk : r ≤ k) :
    forward r (family k) = padZero (diagonal r) (k-r) := by
  have hs : r + (k-r) = k := Nat.add_sub_of_le hrk
  simpa only [hs,diagonal] using family_diagonal_padding r (k-r)

/-- At and after the k-step algebraic split, the same original orbit is the
ordinary forward orbit of its diagonal word. This does not assert safety,
physical contact, or closure of that orbit. -/
theorem family_after_split (r k : Nat) (hkr : k ≤ r) :
    forward r (family k) = forward (r-k) (diagonal k) := by
  have hs : k + (r-k) = r := Nat.add_sub_of_le hkr
  simpa only [hs,diagonal] using forward_add k (r-k) (family k)

#print axioms step_pad_zero
#print axioms forward_pad_zero
#print axioms family_diagonal_padding
#print axioms diagonal_zero
#print axioms diagonal_succ
#print axioms family_before_split
#print axioms family_after_split

end P196.OriginalCountObserver.QuietGapPaddingCommutation
