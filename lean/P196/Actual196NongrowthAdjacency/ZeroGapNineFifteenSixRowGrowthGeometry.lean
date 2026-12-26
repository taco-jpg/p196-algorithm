import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Ordinary physical model for the SAME six rows with clocks G/NG/G/NG/G/NG.
Growing emissions retain the previous coefficient and current reflected cut.
This file contains no state census and asserts no exclusion.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

structure SixState where
  sPrevious : Nat
  rPrevious : Nat
  qPrevious : Nat
  bPrevious : Nat
  rPreviousLow : Nat
  qPreviousLow : Nat
  sLow : Nat
  sHigh : Nat
  rLow : Nat
  rHigh : Nat
  qLow : Nat
  qHigh : Nat
  aLow : Nat
  aHigh : Nat
  bLow : Nat
  bHigh : Nat
  pLow : Nat
  pHigh : Nat
  deriving DecidableEq

def sixR (z : SixState) (x : Nat) : Nat :=
  (x+z.sLow)%10+(z.sPrevious+z.sHigh)%10

def sixQ (z : SixState) (x rn : Nat) : Nat :=
  (sixR z x+z.rLow)%10+(sixR z x+rn)%10

def sixA (z : SixState) (x rn : Nat) : Nat :=
  (sixQ z x rn+z.qLow)%10+(z.qPrevious+z.qHigh)%10

def sixB (z : SixState) (x rn an : Nat) : Nat :=
  (sixA z x rn+z.aLow)%10+(sixA z x rn+an)%10

def sixP (z : SixState) (x rn an : Nat) : Nat :=
  (sixB z x rn an+z.bLow)%10+(z.bPrevious+z.bHigh)%10

def nextSix (z : SixState) (x sn rn qn an bn pn : Nat) : SixState :=
  ⟨x, sixR z x, sixQ z x rn, sixB z x rn an,
   z.rLow, z.qLow,
   (x+z.sLow)/10, sn,
   (sixR z x+z.rLow)/10, rn,
   (sixQ z x rn+z.qLow)/10, qn,
   (sixA z x rn+z.aLow)/10, an,
   (sixB z x rn an+z.bLow)/10, bn,
   (sixP z x rn an+z.pLow)/10, pn⟩

def ValidSixCell
    (out : Nat) (z : SixState) (x sn rn qn an bn pn : Nat) : Prop :=
  x ≤ 18 ∧ sn ≤ 1 ∧ rn ≤ 1 ∧ qn ≤ 1 ∧
  an ≤ 1 ∧ bn ≤ 1 ∧ pn ≤ 1 ∧
  z.sHigh = (x+sn)/10 ∧
  z.rHigh = (sixR z x+rn)/10 ∧
  z.qHigh = (sixQ z x rn+qn)/10 ∧
  z.aHigh = (sixA z x rn+an)/10 ∧
  z.bHigh = (sixB z x rn an+bn)/10 ∧
  z.pHigh = (sixP z x rn an+pn)/10 ∧
  (sixP z x rn an+z.pLow)%10+(sixP z x rn an+pn)%10 = out

def actualSix (s r q a b p : Nat → Nat) (S i : Nat) : SixState :=
  ⟨s (i-1), r (i-1), q (i-1), b (i-1),
   carry r (i-1), carry q (i-1),
   carry s i, carry s (S-i),
   carry r i, carry r ((S+1)-i),
   carry q i, carry q ((S+1)-i),
   carry a i, carry a ((S+2)-i),
   carry b i, carry b ((S+2)-i),
   carry p i, carry p ((S+3)-i)⟩

private theorem carry_frame
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q) (hi : i < L) :
    carry q (i+1) = (q i+carry q i)/10 ∧
    carry q (L-i) = (q i+carry q (L-(i+1)))/10 := by
  have hidx : L-1-i = L-(i+1) := by omega
  simpa only [hidx] using
    folded_carry_transition q L i hi hq.2.2.2.1

private theorem nongrowing_emission
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hNG : carry q L = 0) (hi : i < L) :
    nextColumns q L i =
      (q i+carry q i)%10+(q i+carry q (L-(i+1)))%10 := by
  have hidx : L-1-i = L-(i+1) := by omega
  simpa only [hidx] using
    folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG

private theorem growing_emission
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hG : carry q L = 1) (hi0 : 1 ≤ i) (hi : i < L) :
    nextColumns q L i =
      (q i+carry q i)%10+(q (i-1)+carry q (L-i))%10 := by
  have hprev : i-1+1 = i := by omega
  have hidx : L-1-(i-1) = L-i := by omega
  have hd := folded_delay_update q L (i-1) (by omega) hq.2.2.2.1
  rw [hprev, hidx] at hd
  exact (folded_emission_overflow q L i hi hG).trans
    (congrArg (fun z => (q i+carry q i)%10+z) hd)

/-- Every actual interior six-row cell satisfies the exact joint model.
The widths are the widths forced by G/NG/G/NG/G/NG; all five finite joins
refer to the same supplied rows. -/
theorem actual_six_cell_and_next
    (s r q a b p : Nat → Nat) (S i : Nat)
    (hs : Admissible S s)
    (hr : Admissible (S+1) r) (hq : Admissible (S+1) q)
    (ha : Admissible (S+2) a) (hb : Admissible (S+2) b)
    (hp : Admissible (S+3) p)
    (hsG : carry s S = 1) (hrNG : carry r (S+1) = 0)
    (hqG : carry q (S+1) = 1) (haNG : carry a (S+2) = 0)
    (hbG : carry b (S+2) = 1) (hpNG : carry p (S+3) = 0)
    (hsr : ∀ k, k < S+1 → nextColumns s S k = r k)
    (hrq : ∀ k, k < S+1 → nextColumns r (S+1) k = q k)
    (hqa : ∀ k, k < S+2 → nextColumns q (S+1) k = a k)
    (hab : ∀ k, k < S+2 → nextColumns a (S+2) k = b k)
    (hbp : ∀ k, k < S+3 → nextColumns b (S+2) k = p k)
    (hi0 : 1 ≤ i) (hi : i < S) :
    let z := actualSix s r q a b p S i
    let sn := carry s (S-(i+1))
    let rn := carry r ((S+1)-(i+1))
    let qn := carry q ((S+1)-(i+1))
    let an := carry a ((S+2)-(i+1))
    let bn := carry b ((S+2)-(i+1))
    let pn := carry p ((S+3)-(i+1))
    ValidSixCell (nextColumns p (S+3) i) z (s i) sn rn qn an bn pn ∧
      actualSix s r q a b p S (i+1) = nextSix z (s i) sn rn qn an bn pn := by
  dsimp only
  let z := actualSix s r q a b p S i
  let sn := carry s (S-(i+1))
  let rn := carry r ((S+1)-(i+1))
  let qn := carry q ((S+1)-(i+1))
  let an := carry a ((S+2)-(i+1))
  let bn := carry b ((S+2)-(i+1))
  let pn := carry p ((S+3)-(i+1))
  have hiRQ : i < S+1 := by omega
  have hiAB : i < S+2 := by omega
  have hiP : i < S+3 := by omega
  have hR : sixR z (s i) = r i := by
    change (s i+carry s i)%10+(s (i-1)+carry s (S-i))%10 = r i
    exact (growing_emission s S i hs hsG hi0 hi).symm.trans (hsr i hiRQ)
  have hQ : sixQ z (s i) rn = q i := by
    unfold sixQ
    rw [hR]
    change (r i+carry r i)%10+(r i+carry r ((S+1)-(i+1)))%10 = q i
    exact (nongrowing_emission r (S+1) i hr hrNG hiRQ).symm.trans (hrq i hiRQ)
  have hA : sixA z (s i) rn = a i := by
    unfold sixA
    rw [hQ]
    change (q i+carry q i)%10+(q (i-1)+carry q ((S+1)-i))%10 = a i
    exact (growing_emission q (S+1) i hq hqG hi0 hiRQ).symm.trans (hqa i hiAB)
  have hB : sixB z (s i) rn an = b i := by
    unfold sixB
    rw [hA]
    change (a i+carry a i)%10+(a i+carry a ((S+2)-(i+1)))%10 = b i
    exact (nongrowing_emission a (S+2) i ha haNG hiAB).symm.trans (hab i hiAB)
  have hP : sixP z (s i) rn an = p i := by
    unfold sixP
    rw [hB]
    change (b i+carry b i)%10+(b (i-1)+carry b ((S+2)-i))%10 = p i
    exact (growing_emission b (S+2) i hb hbG hi0 hiAB).symm.trans (hbp i hiP)
  have hSFrame := carry_frame s S i hs hi
  have hRFrame := carry_frame r (S+1) i hr hiRQ
  have hQFrame := carry_frame q (S+1) i hq hiRQ
  have hAFrame := carry_frame a (S+2) i ha hiAB
  have hBFrame := carry_frame b (S+2) i hb hiAB
  have hPFrame := carry_frame p (S+3) i hp hiP
  have hsn : sn ≤ 1 := carry_bounded s S hs.2.2.1 _ (by omega)
  have hrn : rn ≤ 1 := carry_bounded r (S+1) hr.2.2.1 _ (by omega)
  have hqn : qn ≤ 1 := carry_bounded q (S+1) hq.2.2.1 _ (by omega)
  have han : an ≤ 1 := carry_bounded a (S+2) ha.2.2.1 _ (by omega)
  have hbn : bn ≤ 1 := carry_bounded b (S+2) hb.2.2.1 _ (by omega)
  have hpn : pn ≤ 1 := carry_bounded p (S+3) hp.2.2.1 _ (by omega)
  constructor
  · change ValidSixCell _ z (s i) sn rn qn an bn pn
    unfold ValidSixCell
    refine ⟨hs.2.2.1 i hi, hsn, hrn, hqn, han, hbn, hpn,
      hSFrame.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hR] using hRFrame.2
    · simpa only [hQ] using hQFrame.2
    · simpa only [hA] using hAFrame.2
    · simpa only [hB] using hBFrame.2
    · simpa only [hP] using hPFrame.2
    · simpa only [hP] using
        (nongrowing_emission p (S+3) i hp hpNG hiP).symm
  · change actualSix s r q a b p S (i+1) =
      nextSix z (s i) sn rn qn an bn pn
    unfold nextSix
    rw [hR, hQ, hA, hB, hP]
    simp only [actualSix, z, sn, rn, qn, an, bn, pn, Nat.add_sub_cancel,
      hSFrame.1, hRFrame.1, hQFrame.1, hAFrame.1, hBFrame.1, hPFrame.1]

/-- The odd growing source reaches its centre one column before r and q.
These are the exact parity and crossing-cut tests used by the model. -/
theorem actual_six_source_centre
    (s : Nat → Nat) (S i : Nat) (hs : Admissible S s)
    (hS : S = 2*i+1) :
    s i % 2 = 0 ∧
      carry s (i+1) = carry s (S-i) ∧
      carry s (S-(i+1)) = carry s i := by
  have hi : i < S := by omega
  have hmid : i = S-1-i := by omega
  have hh : S-i = i+1 := by omega
  have hl : S-(i+1) = i := by omega
  exact ⟨hs.2.2.2.2 i hi hmid,
    congrArg (carry s) hh.symm, congrArg (carry s) hl⟩

private theorem even_centre_frame
    (r : Nat → Nat) (m : Nat) (hm : 1 ≤ m)
    (hr : Admissible (2*m) r) :
    r m = r (m-1) ∧
      carry r m = carry r (2*m-m) ∧
      carry r (2*m-(m+1)) = carry r (m-1) ∧
      carry r m = (r (m-1)+carry r (m-1))/10 := by
  have hi : m < 2*m := by omega
  have href : 2*m-1-m = m-1 := by omega
  have hhigh : 2*m-m = m := by omega
  have hnext : 2*m-(m+1) = m-1 := by omega
  have hprev : m-1+1 = m := by omega
  refine ⟨?_, congrArg (carry r) hhigh.symm,
    congrArg (carry r) hnext, ?_⟩
  · simpa only [href] using hr.2.2.2.1 m hi
  · have hc : carry r (m-1+1) =
        (r (m-1)+carry r (m-1))/10 := rfl
    simpa only [hprev] using hc

/-- Exact later centre relations for r/q even, a/b odd and p even.
No centre coefficient is guessed; p contributes only its actual meeting cut. -/
theorem actual_six_later_centres
    (r q a b p : Nat → Nat) (m : Nat) (hm : 1 ≤ m)
    (hr : Admissible (2*m) r) (hq : Admissible (2*m) q)
    (ha : Admissible (2*m+1) a) (hb : Admissible (2*m+1) b) :
    (r m = r (m-1) ∧
      carry r m = carry r (2*m-m) ∧
      carry r (2*m-(m+1)) = carry r (m-1) ∧
      carry r m = (r (m-1)+carry r (m-1))/10) ∧
    (q m = q (m-1) ∧
      carry q m = carry q (2*m-m) ∧
      carry q (2*m-(m+1)) = carry q (m-1) ∧
      carry q m = (q (m-1)+carry q (m-1))/10) ∧
    (a m % 2 = 0 ∧
      carry a (m+1) = carry a ((2*m+1)-m) ∧
      carry a ((2*m+1)-(m+1)) = carry a m) ∧
    (b m % 2 = 0 ∧
      carry b (m+1) = carry b ((2*m+1)-m) ∧
      carry b ((2*m+1)-(m+1)) = carry b m) ∧
    carry p (m+1) = carry p ((2*m+2)-(m+1)) := by
  have hmeet : (2*m+2)-(m+1) = m+1 := by omega
  exact ⟨even_centre_frame r m hm hr, even_centre_frame q m hm hq,
    actual_six_source_centre a (2*m+1) m ha rfl,
    actual_six_source_centre b (2*m+1) m hb rfl,
    congrArg (carry p) hmeet.symm⟩

#print axioms actual_six_cell_and_next
#print axioms actual_six_source_centre
#print axioms actual_six_later_centres

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry
