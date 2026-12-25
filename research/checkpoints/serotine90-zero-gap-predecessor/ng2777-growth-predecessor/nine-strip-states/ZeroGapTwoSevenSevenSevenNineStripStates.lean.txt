import P196.Foundations.LychrelDigitSums
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

structure StripState where
  previous : Nat
  qLow : Nat
  qHigh : Nat
  rLow : Nat
  rHigh : Nat
  pLow : Nat
  pHigh : Nat
  deriving DecidableEq, Repr
def stripStates : List StripState := [
⟨9,1,0,0,1,1,0⟩,
⟨2,0,0,1,0,0,0⟩,
⟨2,0,1,1,0,0,0⟩,
⟨4,0,0,1,1,1,0⟩,
⟨4,0,1,1,1,1,0⟩,
⟨7,0,0,1,1,0,0⟩,
⟨7,0,1,1,1,0,0⟩,
⟨9,0,1,1,0,1,0⟩,
⟨16,1,0,1,1,0,0⟩,
⟨16,1,1,1,1,0,0⟩,
⟨4,0,0,1,1,0,1⟩,
⟨4,0,1,1,1,0,1⟩,
⟨13,1,0,1,1,0,1⟩,
⟨13,1,1,1,1,0,1⟩,
⟨11,1,0,0,1,0,0⟩,
⟨11,1,1,0,1,0,0⟩,
⟨14,1,0,0,0,1,0⟩,
⟨14,1,1,0,0,1,0⟩,
⟨9,0,1,1,0,0,1⟩,
⟨14,1,0,0,0,0,1⟩,
⟨14,1,1,0,0,0,1⟩,
⟨16,1,0,0,1,1,1⟩,
⟨16,1,1,0,1,1,1⟩,
⟨2,0,0,0,0,1,1⟩,
⟨2,0,1,0,0,1,1⟩,
⟨9,1,0,0,1,0,1⟩,
⟨11,1,0,0,0,1,1⟩,
⟨11,1,1,0,0,1,1⟩,
⟨5,0,0,0,0,1,0⟩,
⟨5,0,1,0,0,1,0⟩,
⟨7,0,0,1,0,1,1⟩,
⟨7,0,1,1,0,1,1⟩]
def liveStates : List StripState := [
⟨9,1,0,0,1,1,0⟩,
⟨4,0,0,1,1,1,0⟩,
⟨4,0,1,1,1,1,0⟩,
⟨7,0,0,1,1,0,0⟩,
⟨7,0,1,1,1,0,0⟩,
⟨9,0,1,1,0,1,0⟩,
⟨16,1,0,1,1,0,0⟩,
⟨16,1,1,1,1,0,0⟩,
⟨4,0,1,1,1,0,1⟩,
⟨11,1,1,0,1,0,0⟩,
⟨14,1,0,0,0,1,0⟩,
⟨9,0,1,1,0,0,1⟩,
⟨14,1,0,0,0,0,1⟩,
⟨14,1,1,0,0,0,1⟩,
⟨16,1,0,0,1,1,1⟩,
⟨16,1,1,0,1,1,1⟩,
⟨2,0,0,0,0,1,1⟩,
⟨2,0,1,0,0,1,1⟩,
⟨9,1,0,0,1,0,1⟩,
⟨11,1,0,0,0,1,1⟩,
⟨11,1,1,0,0,1,1⟩]

def actualState (q r p : Nat → Nat) (L W V i : Nat) : StripState :=
  ⟨q (i-1), carry q i, carry q (L-i), carry r i, carry r (W-i),
    carry p i, carry p (V-i)⟩
def rowR (s : StripState) (x : Nat) : Nat :=
  (x+s.qLow)%10 + (s.previous+s.qHigh)%10
def rowP (s : StripState) (x b : Nat) : Nat :=
  (rowR s x+s.rLow)%10 + (rowR s x+b)%10
def nextState (s : StripState) (x a b c : Nat) : StripState :=
  ⟨x, (x+s.qLow)/10, a, (rowR s x+s.rLow)/10, b,
    (rowP s x b+s.pLow)/10, c⟩
def ValidCell (out : Nat) (s : StripState) (x a b c : Nat) : Prop :=
  s.qHigh = (x+a)/10 ∧ s.rHigh = (rowR s x+b)/10 ∧
  s.pHigh = (rowP s x b+c)/10 ∧
  (rowP s x b+s.pLow)%10 + (rowP s x b+c)%10 = out
instance validCellDecidable (out : Nat) (s : StripState) (x a b c : Nat) :
    Decidable (ValidCell out s x a b c) := by
  unfold ValidCell
  infer_instance
def CellLaws (s : StripState) (x a b c : Nat) : Prop :=
  (ValidCell 9 s x a b c → nextState s x a b c ∈ stripStates) ∧
  (ValidCell 9 s x a b c → s ∈ liveStates) ∧
  (ValidCell 4 s x a b c → s ∈ liveStates)
instance cellLawsDecidable (s : StripState) (x a b c : Nat) :
    Decidable (CellLaws s x a b c) := by
  unfold CellLaws
  infer_instance
def tableCheck : Bool :=
  stripStates.all fun s => (List.range 19).all fun x =>
    (List.range 2).all fun a => (List.range 2).all fun b =>
      (List.range 2).all fun c => decide (CellLaws s x a b c)
private theorem table_certificate : tableCheck = true := by decide
private theorem table_cell_laws
    (s : StripState) (x a b c : Nat) (hs : s ∈ stripStates)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    CellLaws s x a b c := by
  have ht := table_certificate
  simp only [tableCheck, List.all_eq_true] at ht
  exact of_decide_eq_true
    (ht s hs x (List.mem_range.mpr (by omega))
      a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
      c (List.mem_range.mpr (by omega)))

theorem physical_cell_laws
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hi0 : 1 ≤ i) (hi : i < L)
    (hs : actualState q r p L W V i ∈ stripStates) :
    (nextColumns p V i = 9 → actualState q r p L W V (i+1) ∈ stripStates) ∧
    (nextColumns p V i = 9 → actualState q r p L W V i ∈ liveStates) ∧
    (nextColumns p V i = 4 → actualState q r p L W V i ∈ liveStates) := by
  let s := actualState q r p L W V i
  let a := carry q (L-(i+1))
  let b := carry r (W-(i+1))
  let c := carry p (V-(i+1))
  have hWeq : W = L+1 := by simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by simpa [nextWidth, hrNG] using hV.symm
  have hir : i < W := by omega
  have hip : i < V := by omega
  have hqi : L-1-i = L-(i+1) := by omega
  have hri : W-1-i = W-(i+1) := by omega
  have hpi : V-1-i = V-(i+1) := by omega
  have hsymidx : L-1-(i-1) = L-i := by omega
  have hsym : q (L-i) = q (i-1) := by
    rw [← hsymidx]
    exact (hq.2.2.2.1 (i-1) (by omega)).symm
  have hidx : L-i < L := by omega
  have hR : r i = rowR s (q i) := by
    have he := (hqr i hir).symm.trans (folded_emission_overflow q L i hi hqG)
    simpa only [rowR, s, actualState, extended, if_pos hidx, output, hsym] using he
  have hP : p i = rowP s (q i) b := by
    have he := (hrp i hip).symm.trans
      (folded_emission_no_overflow r W i hir hr.2.2.2.1 hrNG)
    change p i = (rowR s (q i)+carry r i)%10 +
      (rowR s (q i)+carry r (W-(i+1)))%10
    rw [← hR]
    simpa only [hri] using he
  have hQH : s.qHigh = (q i+a)/10 := by
    simpa only [s, actualState, a, hqi] using
      (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hRH : s.rHigh = (rowR s (q i)+b)/10 := by
    change carry r (W-i) = (rowR s (q i)+carry r (W-(i+1)))/10
    rw [← hR]
    simpa only [hri] using (folded_carry_transition r W i hir hr.2.2.2.1).2
  have hPH : s.pHigh = (rowP s (q i) b+c)/10 := by
    change carry p (V-i) = (rowP s (q i) b+carry p (V-(i+1)))/10
    rw [← hP]
    simpa only [hpi] using (folded_carry_transition p V i hip hp.2.2.2.1).2
  have hOut : nextColumns p V i =
      (rowP s (q i) b+s.pLow)%10+(rowP s (q i) b+c)%10 := by
    change nextColumns p V i = (rowP s (q i) b+carry p i)%10+
      (rowP s (q i) b+carry p (V-(i+1)))%10
    rw [← hP]
    simpa only [hpi] using
      folded_emission_no_overflow p V i hip hp.2.2.2.1 hpNG
  have valid : ∀ out, nextColumns p V i = out → ValidCell out s (q i) a b c := by
    intro out hout
    exact ⟨hQH, hRH, hPH, hOut.symm.trans hout⟩
  have hqNext : carry q (i+1) = (q i+carry q i)/10 :=
    (folded_carry_transition q L i hi hq.2.2.2.1).1
  have hrNext : carry r (i+1) = (r i+carry r i)/10 :=
    (folded_carry_transition r W i hir hr.2.2.2.1).1
  have hpNext : carry p (i+1) = (p i+carry p i)/10 :=
    (folded_carry_transition p V i hip hp.2.2.2.1).1
  have hn : nextState s (q i) a b c = actualState q r p L W V (i+1) := by
    change
      (⟨q i, (q i+carry q i)/10, a, (rowR s (q i)+carry r i)/10, b,
        (rowP s (q i) b+carry p i)/10, c⟩ : StripState) =
      ⟨q ((i+1)-1), carry q (i+1), a, carry r (i+1), b, carry p (i+1), c⟩
    rw [Nat.add_sub_cancel, hqNext, hrNext, hpNext, hR, hP]
  have ha : a ≤ 1 := carry_bounded q L hq.2.2.1 _ (by omega)
  have hb : b ≤ 1 := carry_bounded r W hr.2.2.1 _ (by omega)
  have hc : c ≤ 1 := carry_bounded p V hp.2.2.1 _ (by omega)
  have laws := table_cell_laws s (q i) a b c hs (hq.2.2.1 i hi) ha hb hc
  refine ⟨?_, ?_, ?_⟩
  · intro hout
    rw [← hn]
    exact laws.1 (valid 9 hout)
  · intro hout
    exact laws.2.1 (valid 9 hout)
  · intro hout
    exact laws.2.2 (valid 4 hout)

theorem physical_nine_prefix_four_live_states
    (q r p : Nat → Nat) (L W V first last : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hfirst : 1 ≤ first) (horder : first ≤ last) (hlast : last < L)
    (hstart : actualState q r p L W V first ∈ stripStates)
    (hnine : ∀ i, first ≤ i → i < last → nextColumns p V i = 9)
    (hfour : nextColumns p V last = 4) :
    ∀ i, first ≤ i → i ≤ last → actualState q r p L W V i ∈ liveStates := by
  have forward_nat : ∀ n, first+n ≤ last →
      actualState q r p L W V (first+n) ∈ stripStates := by
    intro n
    induction n with
    | zero =>
        intro h
        simpa only [Nat.add_zero] using hstart
    | succ n ih =>
        intro hn
        have hk : first+n < L := by omega
        have hs := ih (by omega)
        have step := physical_cell_laws q r p L W V (first+n)
          hq hr hp hqG hrNG hpNG hW hqr hV hrp (by omega) hk hs
        have hm := step.1 (hnine (first+n) (by omega) (by omega))
        simpa only [Nat.add_assoc] using hm
  have forward : ∀ i, first ≤ i → i ≤ last →
      actualState q r p L W V i ∈ stripStates := by
    intro i hi hj
    have h := forward_nat (i-first) (by omega)
    have he : first+(i-first) = i := by omega
    simpa only [he] using h
  intro i hi hj
  have ls := physical_cell_laws q r p L W V i
    hq hr hp hqG hrNG hpNG hW hqr hV hrp
    (by omega) (by omega) (forward i hi hj)
  by_cases hbefore : i < last
  · exact ls.2.1 (hnine i hi hbefore)
  · have he : i = last := by omega
    have hout : nextColumns p V i = 4 := by simpa only [he] using hfour
    exact ls.2.2 hout

#print axioms physical_cell_laws
#print axioms physical_nine_prefix_four_live_states
end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates
