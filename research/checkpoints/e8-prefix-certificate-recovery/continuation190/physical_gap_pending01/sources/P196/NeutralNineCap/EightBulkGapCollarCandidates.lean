import P196.NeutralNineCap.EightBulkConstantMarginBarrier
import P196.Foundations.LychrelDigitSums

/-! Finite literal collar positions determined by a physical gap observation.
A collar's existence is an explicit premise. The spatial conclusion uses
eight-cell margins. The full fifteen-cell boundary-carry reconstruction
uses a ninth right-margin cell, so no outside carry is guessed.
No temporal crop alignment or E8 edge map is asserted here. -/
namespace NeutralNineCap.EightBulkGapCollarCandidates

open DecimalDigits FoldedDecimal
open NeutralNineCap.FrontierZeroCycle NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkConstantMarginBarrier

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Relative cell0 is the last left-margin coefficient. Relative
cells1,...,gap.length are the literal gap; later cells use the
right label. Only explicitly bounded physical indices are compared. -/
def gapCell (x y : Nat) (gap : List Nat) (i : Nat) : Nat :=
  if i=0 then x else if i≤gap.length then gap.getD (i-1) 0 else y

def IsCandidate (x y : Nat) (gap : List Nat) (t : Nat)
    (c : Fin (gap.length+1)) : Prop :=
  c.val+6≤gap.length ∧
    ∀ i : Fin 8,gapCell x y gap (c.val+i.val)=(word t).getD i.val 0

private theorem first_two_table :
    ∀ p : Fin 2, ∀ r : Fin 8,
      ((if p.val=0 then eightEven else eightOdd).rotateLeft r.val).getD 0 0 ≠
      ((if p.val=0 then eightEven else eightOdd).rotateLeft r.val).getD 1 0 := by
  decide +kernel

private theorem word_first_two_ne (t : Nat) :
    (word t).getD 0 0 ≠ (word t).getD 1 0 := by
  let p : Fin 2 := ⟨phase t%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t,Nat.mod_lt _ (by decide)⟩
  simpa only [word,p,r] using first_two_table p r

private theorem actual_gap_cell
    (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hm : 1≤m) (hn : 8≤n) (hfit : m≤a)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (i : Nat) (hi : i<gap.length+9) :
    q (a-1+i)=gapCell x y gap i := by
  unfold gapCell
  split
  next hz =>
    have he : a-1+i=a-1 := by omega
    rw [he]
    exact hleft _ (by omega) (by omega)
  next hz =>
    split
    next hmid =>
      have he : a-1+i=a+(i-1) := by omega
      rw [he]
      exact hgap _ (by omega)
    next hfar =>
      exact hright _ (by omega) (by omega)

/-- Every literal E8 collar overlapping the selected gap has a
finite relative position determined by the rich observation.
It consumes at most one constant cell at either end. The same
position reconstructs all fifteen source-window coefficients.
This theorem supplies no collar when the premise has none. -/
theorem actual_collar_has_observed_candidate
    (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat) (j t : Nat)
    (hm : 8≤m) (hn : 8≤n) (hfit : m≤a)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (hoverLeft : a<j+8) (hoverRight : j<a+gap.length)
    (hcollar : ∀ i,i<8→q (j+i)=(word t).getD i 0) :
    ∃ c : Fin (gap.length+1),
      IsCandidate x y gap t c ∧ j=a-1+c.val ∧
      ∀ i,i<15→q (j+i)=gapCell x y gap (c.val+i) := by
  have hlo : a≤j+1 := by
    apply Classical.byContradiction
    intro hbad
    have h0 := hcollar 0 (by decide)
    have h1 := hcollar 1 (by decide)
    simp only [Nat.add_zero] at h0
    have hl0 := hleft j (by omega) (by omega)
    have hl1 := hleft (j+1) (by omega) (by omega)
    exact word_first_two_ne t
      (h0.symm.trans (hl0.trans (hl1.symm.trans h1)))
  have hhi : j+8≤a+gap.length+1 := by
    apply Classical.byContradiction
    intro hbad
    have h6 := hcollar 6 (by decide)
    have h7 := hcollar 7 (by decide)
    have hr6 := hright (j+6) (by omega) (by omega)
    have hr7 := hright (j+7) (by omega) (by omega)
    exact word_last_two_ne t
      (h6.symm.trans (hr6.trans (hr7.symm.trans h7)))
  let c : Nat := j+1-a
  have hc : c+6≤gap.length := by dsimp [c];omega
  have hclt : c<gap.length+1 := by omega
  have hcoord : j=a-1+c := by dsimp [c];omega
  have hwindow : ∀ i,i<15→q (j+i)=gapCell x y gap (c+i) := by
    intro i hi
    have he : j+i=a-1+(c+i) := by omega
    rw [he]
    exact actual_gap_cell q a m n x y gap (by omega) hn hfit
      hleft hgap hright (c+i) (by omega)
  refine ⟨⟨c,hclt⟩,⟨hc,?_⟩,hcoord,hwindow⟩
  intro i
  exact (hwindow i.val (by have :=i.isLt;omega)).symm.trans
    (hcollar i.val i.isLt)

/-- A deterministic digit scan with an explicit, derived initial
carry. It is used only to express the rich observation's carries. -/
def localScan (f : Nat→Nat) (c : Nat) : Nat→Nat
  | 0 => c
  | i+1 => (f i+localScan f c i)/10

private theorem stable_reset (x c : Nat)
    (hx : x=6 ∨ x=12) (hc : c≤1) :
    (x+c)/10=x/10 := by
  rcases hx with rfl|rfl <;> omega

/-- Both directional carries of the observed finite buffer are
forced by the SAME admissible full row. The ninth right-margin
cell resets the reverse carry at the end of the fifteen-cell
window even for the rightmost possible collar. No arbitrary
outside carry occurs on the right-hand side. This does not
determine the full row's global overflow or its next cut. -/
theorem actual_observed_buffer_carries
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    ∀ i,i≤gap.length+9 →
      carry q (a-1+i)=localScan (gapCell x y gap) (x/10) i ∧
      carry q (L-(a-1+i))=
        localScan (fun d=>gapCell x y gap (gap.length+8-d))
          (y/10) (gap.length+9-i) := by
  have hb := carry_bounded q L hAd.2.2.1
  have hsym := hAd.2.2.2.1
  have back (i : Nat) (hi : i<L) :
      carry q (L-i)=(q i+carry q (L-(i+1)))/10 := by
    have hidx : L-i=(L-(i+1))+1 := by omega
    have hmidx : L-1-i=L-(i+1) := by omega
    have hs := hsym i hi
    rw [hmidx] at hs
    calc
      carry q (L-i)=carry q ((L-(i+1))+1) := by rw [hidx]
      _=(q (L-(i+1))+carry q (L-(i+1)))/10 := rfl
      _=(q i+carry q (L-(i+1)))/10 := by rw [←hs]
  have hinitLow : carry q (a-1)=x/10 := by
    have he : a-1=(a-2)+1 := by omega
    rw [he]
    change (q (a-2)+carry q (a-2))/10=x/10
    rw [hleft (a-2) (by omega) (by omega)]
    exact stable_reset x _ hx (hb _ (by omega))
  have hinitHigh : carry q (L-(a+gap.length+8))=y/10 := by
    have he := back (a+gap.length+8) (by omega)
    rw [hright (a+gap.length+8) (by omega) (by omega)] at he
    exact he.trans (stable_reset y _ hy (hb _ (by omega)))
  have hlo : ∀ i,i≤gap.length+9 →
      carry q (a-1+i)=localScan (gapCell x y gap) (x/10) i := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [Nat.add_zero,localScan] using hinitLow
    | succ i ih =>
      intro hi
      have he := actual_gap_cell q a m n x y gap (by omega) (by omega)
        hfit hleft hgap hright i (by omega)
      have hs : a-1+(i+1)=(a-1+i)+1 := by omega
      rw [hs]
      change (q (a-1+i)+carry q (a-1+i))/10=
        (gapCell x y gap i+localScan (gapCell x y gap) (x/10) i)/10
      rw [he,ih (by omega)]
  have hhi : ∀ d,d≤gap.length+9 →
      carry q (L-(a+gap.length+8-d))=
        localScan (fun e=>gapCell x y gap (gap.length+8-e)) (y/10) d := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.sub_zero,localScan] using hinitHigh
    | succ d ih =>
      intro hd
      have he := back (a+gap.length+8-(d+1)) (by omega)
      have hs : a+gap.length+8-(d+1)+1=a+gap.length+8-d := by omega
      rw [hs] at he
      have hc := actual_gap_cell q a m n x y gap (by omega) (by omega)
        hfit hleft hgap hright (gap.length+8-d) (by omega)
      have hcoord : a+gap.length+8-(d+1)=a-1+(gap.length+8-d) := by omega
      rw [←hcoord] at hc
      rw [hc,ih (by omega)] at he
      exact he
  intro i hi
  have hh := hhi (gap.length+9-i) (by omega)
  have he : a+gap.length+8-(gap.length+9-i)=a-1+i := by omega
  rw [he] at hh
  exact ⟨hlo i hi,hh⟩

end NeutralNineCap.EightBulkGapCollarCandidates
