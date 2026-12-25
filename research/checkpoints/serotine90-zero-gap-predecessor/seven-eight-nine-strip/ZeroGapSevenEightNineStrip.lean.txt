import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine

/-!
A nonempty literal nine interval transports the two actual carry families
from the accepted one-column theorem. The current K-low bit stays free.
In the H-high-one family only the internal K-high cuts are zero; the final
inward K-high carry remains the actual endpoint bit.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip

open DecimalDigits FoldedDecimal
open ZeroGapSevenEightNextNine ZeroGapFourMarkerNextSevenEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Closed E/H port transport and the two correlated K/output families.
The second family deliberately leaves the final inward K-high free. -/
def NineStripTransfer (e : Nat → Nat) (N u v : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  (∀ i, u ≤ i → i ≤ v →
    carry e i = 0 ∧ carry h i = 1 ∧ carry e (N-i) = 1 ∧
      carry h (N-i) = carry h (N-u)) ∧
  (∀ i, u ≤ i → i < v → h i = 9) ∧
  ((carry h (N-u) = 0 ∧
      (∀ i, u ≤ i → i ≤ v →
        carry k i = carry k u ∧ carry k (N-i) = carry k (N-u)) ∧
      1 ≤ carry k u+carry k (N-u) ∧
      (∀ i, u ≤ i → i < v →
        k i = 9 ∧ m i = 9*(1-carry k u)+9*(1-carry k (N-u)))) ∨
   (carry h (N-u) = 1 ∧
      (∀ i, u ≤ i → i < v →
        carry k (N-i) = 0 ∧ k i = 0 ∧
          m i = carry k i+carry k (N-(i+1))) ∧
      (∀ i, u < i → i ≤ v → carry k i = 0)))

private theorem offset_step_bounds (u v d : Nat) (h : u+(d+1) ≤ v) :
    u ≤ u+d ∧ u+d < v := by
  constructor <;> omega

private theorem offset_eq (u i : Nat) (h : u ≤ i) :
    u+(i-u) = i := by
  omega

private theorem predecessor_in_interval (u v i : Nat)
    (hlo : u < i) (hhi : i ≤ v) :
    u ≤ i-1 ∧ i-1 < v ∧ i-1+1 = i := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem interval_constant (f : Nat → Nat) (u v : Nat)
    (hstep : ∀ i, u ≤ i → i < v → f (i+1) = f i) :
    ∀ i, u ≤ i → i ≤ v → f i = f u := by
  have hoffset : ∀ d, u+d ≤ v → f (u+d) = f u := by
    intro d
    induction d with
    | zero =>
        intro _
        rfl
    | succ d ih =>
        intro hd
        obtain ⟨hlo, hlt⟩ := offset_step_bounds u v d hd
        have hh : f ((u+d)+1) = f u :=
          (hstep (u+d) hlo hlt).trans (ih (Nat.le_of_lt hlt))
        simpa only [Nat.add_assoc] using hh
  intro i hui hiv
  have hi := offset_eq u i hui
  exact (congrArg f hi).symm.trans
    (hoffset (i-u) (by simpa only [hi] using hiv))

private theorem strip_low_ports
    (e : Nat → Nat) (N u v : Nat) (ha : Admissible N e) (hv : v ≤ N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (he0 : carry e u = 0) (hh1 : carry (nextColumns e N) u = 1)
    (hstrip : ∀ i, u ≤ i → i < v → e i = 9) :
    ∀ i, u ≤ i → i ≤ v →
      carry e i = 0 ∧ carry (nextColumns e N) i = 1 := by
  have hoffset : ∀ d, u+d ≤ v →
      carry e (u+d) = 0 ∧ carry (nextColumns e N) (u+d) = 1 := by
    intro d
    induction d with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using And.intro he0 hh1
    | succ d ih =>
        intro hd
        obtain ⟨hlo, hlt⟩ := offset_step_bounds u v d hd
        have hp := ih (Nat.le_of_lt hlt)
        have ht := physical_seven_eight_next_nine_transfer
          e N (u+d) ha (Nat.lt_of_lt_of_le hlt hv)
          hc0 hc1 hc2 hsmall hp.1 hp.2 (hstrip (u+d) hlo hlt)
        obtain ⟨_, _, _, _, heNext, hhNext, _, _⟩ := ht
        have hh :
            carry e ((u+d)+1) = 0 ∧
              carry (nextColumns e N) ((u+d)+1) = 1 :=
          ⟨heNext, hhNext⟩
        simpa only [Nat.add_assoc] using hh
  intro i hui hiv
  have hi := offset_eq u i hui
  simpa only [hi] using hoffset (i-u) (by simpa only [hi] using hiv)

private theorem transfer_high_equalities
    (e : Nat → Nat) (N i : Nat) (ht : NextNineTransfer e N i) :
    carry e (N-(i+1)) = carry e (N-i) ∧
    carry (nextColumns e N) (N-(i+1)) =
      carry (nextColumns e N) (N-i) := by
  obtain ⟨_, _, eh, _, _, _, ehn, hcases⟩ := ht
  refine ⟨ehn.trans eh.symm, ?_⟩
  rcases hcases with
    ⟨hh0, _, _, _, hn0, _, _⟩ | ⟨hh1, _, _, _, _, hn1⟩
  · exact hn0.trans hh0.symm
  · exact hn1.trans hh1.symm

private theorem transfer_zero_family
    (e : Nat → Nat) (N i : Nat) (ht : NextNineTransfer e N i)
    (hz : carry (nextColumns e N) (N-i) = 0) :
    let h := nextColumns e N
    let k := nextColumns h N
    let m := nextColumns k N
    k i = 9 ∧
    m i = 9*(1-carry k i)+9*(1-carry k (N-i)) ∧
    carry k (i+1) = carry k i ∧
    carry k (N-(i+1)) = carry k (N-i) ∧
    1 ≤ carry k i+carry k (N-i) := by
  obtain ⟨_, _, _, _, _, _, _, hcases⟩ := ht
  rcases hcases with
    ⟨_, hk, hm, hkl, _, hkh, hsmall⟩ | ⟨hh1, _, _, _, _, _⟩
  · exact ⟨hk, hm, hkl, hkh, hsmall⟩
  · have hbad : (0 : Nat) = 1 := hz.symm.trans hh1
    cases hbad

private theorem transfer_one_family
    (e : Nat → Nat) (N i : Nat) (ht : NextNineTransfer e N i)
    (ho : carry (nextColumns e N) (N-i) = 1) :
    let h := nextColumns e N
    let k := nextColumns h N
    let m := nextColumns k N
    carry k (N-i) = 0 ∧ k i = 0 ∧
    m i = carry k i+carry k (N-(i+1)) ∧ carry k (i+1) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hcases⟩ := ht
  rcases hcases with
    ⟨hh0, _, _, _, _, _, _⟩ | ⟨_, hkh, hk, hm, hkl, _⟩
  · have hbad : (1 : Nat) = 0 := ho.symm.trans hh0
    cases hbad
  · exact ⟨hkh, hk, hm, hkl⟩

/-- A nonempty literal nine interval propagates both actual carry families.
The K-low carry is unrestricted at the initial cut. -/
theorem physical_seven_eight_nine_strip
    (e : Nat → Nat) (N u v : Nat) (ha : Admissible N e)
    (huv : u < v) (hv : v ≤ N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (he0 : carry e u = 0) (hh1 : carry (nextColumns e N) u = 1)
    (hstrip : ∀ i, u ≤ i → i < v → e i = 9) :
    NineStripTransfer e N u v := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have lows := strip_low_ports e N u v ha hv hc0 hc1 hc2 hsmall he0 hh1 hstrip
  have steps : ∀ i, u ≤ i → i < v → NextNineTransfer e N i := by
    intro i hui hiv
    have hp := lows i hui (Nat.le_of_lt hiv)
    exact physical_seven_eight_next_nine_transfer
      e N i ha (Nat.lt_of_lt_of_le hiv hv)
      hc0 hc1 hc2 hsmall hp.1 hp.2 (hstrip i hui hiv)
  have firstStep := steps u (Nat.le_refl u) huv
  have eInitial : carry e (N-u) = 1 := firstStep.2.2.1
  have eHighConstant :
      ∀ i, u ≤ i → i ≤ v → carry e (N-i) = carry e (N-u) :=
    interval_constant (fun i => carry e (N-i)) u v
      (fun i hui hiv => (transfer_high_equalities e N i (steps i hui hiv)).1)
  have hHighConstant :
      ∀ i, u ≤ i → i ≤ v → carry h (N-i) = carry h (N-u) :=
    interval_constant (fun i => carry h (N-i)) u v
      (fun i hui hiv => (transfer_high_equalities e N i (steps i hui hiv)).2)
  have common :
      ∀ i, u ≤ i → i ≤ v →
        carry e i = 0 ∧ carry h i = 1 ∧ carry e (N-i) = 1 ∧
          carry h (N-i) = carry h (N-u) := by
    intro i hui hiv
    exact ⟨(lows i hui hiv).1, (lows i hui hiv).2,
      (eHighConstant i hui hiv).trans eInitial, hHighConstant i hui hiv⟩
  have hNines : ∀ i, u ≤ i → i < v → h i = 9 := by
    intro i hui hiv
    exact (steps i hui hiv).2.2.2.1
  dsimp only [NineStripTransfer]
  refine ⟨common, hNines, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, initialCases⟩ := firstStep
  rcases initialCases with zeroCase | oneCase
  · have epsZero : carry h (N-u) = 0 := zeroCase.1
    have zeroSteps : ∀ i, u ≤ i → i < v →
        k i = 9 ∧
        m i = 9*(1-carry k i)+9*(1-carry k (N-i)) ∧
        carry k (i+1) = carry k i ∧
        carry k (N-(i+1)) = carry k (N-i) ∧
        1 ≤ carry k i+carry k (N-i) := by
      intro i hui hiv
      exact transfer_zero_family e N i (steps i hui hiv)
        ((hHighConstant i hui (Nat.le_of_lt hiv)).trans epsZero)
    have kLowConstant : ∀ i, u ≤ i → i ≤ v → carry k i = carry k u :=
      interval_constant (carry k) u v
        (fun i hui hiv => (zeroSteps i hui hiv).2.2.1)
    have kHighConstant :
        ∀ i, u ≤ i → i ≤ v → carry k (N-i) = carry k (N-u) :=
      interval_constant (fun i => carry k (N-i)) u v
        (fun i hui hiv => (zeroSteps i hui hiv).2.2.2.1)
    refine Or.inl ⟨epsZero, ?_,
      (zeroSteps u (Nat.le_refl u) huv).2.2.2.2, ?_⟩
    · intro i hui hiv
      exact ⟨kLowConstant i hui hiv, kHighConstant i hui hiv⟩
    · intro i hui hiv
      have ht := zeroSteps i hui hiv
      have hm := ht.2.1
      change m i = 9*(1-carry k i)+9*(1-carry k (N-i)) at hm
      rw [kLowConstant i hui (Nat.le_of_lt hiv),
        kHighConstant i hui (Nat.le_of_lt hiv)] at hm
      exact ⟨ht.1, hm⟩
  · have epsOne : carry h (N-u) = 1 := oneCase.1
    have oneSteps : ∀ i, u ≤ i → i < v →
        carry k (N-i) = 0 ∧ k i = 0 ∧
        m i = carry k i+carry k (N-(i+1)) ∧ carry k (i+1) = 0 := by
      intro i hui hiv
      exact transfer_one_family e N i (steps i hui hiv)
        ((hHighConstant i hui (Nat.le_of_lt hiv)).trans epsOne)
    refine Or.inr ⟨epsOne, ?_, ?_⟩
    · intro i hui hiv
      have ht := oneSteps i hui hiv
      exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
    · intro i hui hiv
      obtain ⟨hprevlo, hprevhi, hprev⟩ := predecessor_in_interval u v i hui hiv
      have hz := (oneSteps (i-1) hprevlo hprevhi).2.2.2
      simpa only [hprev] using hz

/-- Preserve the exact original-q growth/support/first-nine facts, then
transport the same literal nonempty nine interval. The initial K-low one
is source-specific; the generic strip theorem does not assume it. -/
theorem physical_four_marker_seven_eight_nine_strip
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) (huv : j+2 < v) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    v ≤ N →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    NextNineTransfer e N (j+2) ∧
    carry (nextColumns (nextColumns e N) N) (j+2) = 1 ∧
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) ∧
    NineStripTransfer e N (j+2) v := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → (e (j+1) = 7 ∨ e (j+1) = 8) →
    v ≤ N → (∀ i, j+2 ≤ i → i < v → e i = 9) → _
  intro hc0 hc1 hc2 hsmall hE78 hv hstrip
  have hfirstNine : e (j+2) = 9 := hstrip (j+2) (Nat.le_refl _) huv
  obtain ⟨hcq, hW, hcg, hN, hs, hfirst, hk1, htransient⟩ :=
    physical_four_marker_seven_eight_next_nine
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hE78 hfirstNine
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change NextNineTransfer e N (j+2) at hfirst
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have hfull : NineStripTransfer e N (j+2) v :=
    physical_seven_eight_nine_strip e N (j+2) v ea huv hv
      hc0 hc1 hc2 hsmall hfirst.1 hfirst.2.1 hstrip
  exact ⟨hcq, hW, hcg, hN, hs, hfirst, hk1, htransient, hfull⟩

#print axioms physical_seven_eight_nine_strip
#print axioms physical_four_marker_seven_eight_nine_strip

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip
