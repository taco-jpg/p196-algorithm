import P196.Actual196NongrowthAdjacency.IncomingNineParity
import P196.Actual196NongrowthAdjacency.Incoming1000NineExclusion

/-!
The next unresolved boundary core has three physical columns. Its labels
are constrained by the SAME overflowing predecessor and the SAME two
post-growth carry tracks. The finite alternative which extends the nine run
is excluded on the actual196 orbit by the existing single-center consumer.
No claim that the remaining alternative occurs in that orbit is made.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreThree
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open IncomingNineParity Incoming1000NineBoundary Incoming1000NineExclusion
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Swap the actual low/high carry bits in both temporal layers. -/
def reflectState (p : ProductState) : ProductState :=
  pack
    (mkState (high (first p)) (low (first p))
      (high_bound (first p)) (low_bound (first p)))
    (mkState (high (second p)) (low (second p))
      (high_bound (second p)) (low_bound (second p)))

theorem profileState_reflected (q : Nat → Nat) (N : Nat)
    (hq : ∀ j, j < N → q j ≤ 18) (hc : carry q N = 0)
    (i : Nat) (hi : i ≤ N) :
    profileState q N hq hc (N-i) (by omega) =
      reflectState (profileState q N hq hc i hi) := by
  apply Fin.ext
  change (2 * carry q (N-i) + carry q (N-(N-i))) +
      4 * (2 * carry (nextColumns q N) (N-i) +
        carry (nextColumns q N) (N-(N-i))) =
    (2 * high (first (profileState q N hq hc i hi)) +
      low (first (profileState q N hq hc i hi))) +
      4 * (2 * high (second (profileState q N hq hc i hi)) +
        low (second (profileState q N hq hc i hi)))
  simp only [profileState, first_pack, second_pack, carryState,
    low_mkState, high_mkState]
  rw [show N-(N-i) = i by omega]

def middleCarry (p x : Nat) : Nat := (x + p/10)/10
def flankValue (p x : Nat) : Nat :=
  (x + p/10)%10 + (p + (x + middleCarry p x)/10)%10
def centerValue (p x : Nat) : Nat := 2 * ((x + middleCarry p x)%10)

def flankSymbol (p x : Nat) : Symbol :=
  ⟨flankValue p x, by
    have h0 := Nat.mod_lt (x + p/10) (by decide : 0 < 10)
    have h1 := Nat.mod_lt (p + (x + middleCarry p x)/10) (by decide : 0 < 10)
    unfold flankValue
    omega⟩
def centerSymbol (p x : Nat) : Symbol :=
  ⟨centerValue p x, by
    have h := Nat.mod_lt (x + middleCarry p x) (by decide : 0 < 10)
    unfold centerValue
    omega⟩

def CoreAlternative (p x : Nat) (r : ProductState) : Prop :=
  (OneClass p ∧ (x = 8 ∨ x = 17) ∧ r = 5 ∧
    flankValue p x = 9 ∧ centerValue p x = 16) ∨
  (EightClass p ∧ (x = 7 ∨ x = 16) ∧ r = 15 ∧
    flankValue p x = 15 ∧ centerValue p x = 14)

private theorem finite_one : ∀ x : Symbol, ∀ r : ProductState,
    edgeB (flankSymbol 1 x.val) 5 r = true →
    edgeB (centerSymbol 1 x.val) r (reflectState r) = true →
    (x.val = 8 ∨ x.val = 17) ∧ r = 5 := by decide
private theorem finite_ten : ∀ x : Symbol, ∀ r : ProductState,
    edgeB (flankSymbol 10 x.val) 5 r = true →
    edgeB (centerSymbol 10 x.val) r (reflectState r) = true →
    (x.val = 8 ∨ x.val = 17) ∧ r = 5 := by decide
private theorem finite_eight : ∀ x : Symbol, ∀ r : ProductState,
    edgeB (flankSymbol 8 x.val) 5 r = true →
    edgeB (centerSymbol 8 x.val) r (reflectState r) = true →
    (x.val = 7 ∨ x.val = 16) ∧ r = 15 := by decide
private theorem finite_seventeen : ∀ x : Symbol, ∀ r : ProductState,
    edgeB (flankSymbol 17 x.val) 5 r = true →
    edgeB (centerSymbol 17 x.val) r (reflectState r) = true →
    (x.val = 7 ∨ x.val = 16) ∧ r = 15 := by decide

/-- The original four-class predecessor restriction is retained inside the
finite two-edge check. A free arbitrary three-letter word is not asserted. -/
theorem core_three_finite (p x : Nat) (r : ProductState)
    (hp : OneClass p ∨ EightClass p) (hx : x < 19)
    (hf : edgeB (flankSymbol p x) 5 r = true)
    (hz : edgeB (centerSymbol p x) r (reflectState r) = true) :
    CoreAlternative p x r := by
  rcases hp with (rfl | rfl) | (rfl | rfl)
  · obtain ⟨h, hr⟩ := finite_one ⟨x, hx⟩ r hf hz
    subst r
    rcases h with rfl | rfl <;> exact Or.inl (by decide)
  · obtain ⟨h, hr⟩ := finite_ten ⟨x, hx⟩ r hf hz
    subst r
    rcases h with rfl | rfl <;> exact Or.inl (by decide)
  · obtain ⟨h, hr⟩ := finite_eight ⟨x, hx⟩ r hf hz
    subst r
    rcases h with rfl | rfl <;> exact Or.inr (by decide)
  · obtain ⟨h, hr⟩ := finite_seventeen ⟨x, hx⟩ r hf hz
    subst r
    rcases h with rfl | rfl <;> exact Or.inr (by decide)

/-- Exact literal labels at the left core column and the post-growth center.
The original central pair is x,x and its incoming carry is fixed by q(k). -/
theorem source_core_values (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+4) q) (hg : carry q (2*k+4) = 1)
    (hp : OneClass (q k) ∨ EightClass (q k)) :
    nextColumns q (2*k+4) (k+1) = flankValue (q k) (q (k+1)) ∧
    nextColumns q (2*k+4) (k+2) = centerValue (q k) (q (k+1)) := by
  have hlo : carry q (k+1) = q k/10 := by
    have hbit := carry_bounded q (2*k+4) ha.2.2.1 k (by omega)
    change (q k + carry q k)/10 = q k/10
    rcases hp with (h | h) | (h | h) <;> rw [h] <;> omega
  have hc : carry q (k+2) = middleCarry (q k) (q (k+1)) := by
    change (q (k+1) + carry q (k+1))/10 = _
    rw [hlo]
    rfl
  have hpair : q (k+2) = q (k+1) := by
    have h := ha.2.2.2.1 (k+2) (by omega)
    simpa only [show 2*k+4-1-(k+2) = k+1 by omega] using h
  constructor
  · have h := next_eq_emission q (2*k+4) (k+1) ha hg (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using hp)
    simpa only [Nat.add_sub_cancel,
      show 2*k+4-1-(k+1) = k+2 by omega, hc, emission, flankValue] using h
  · simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    rw [show 2*k+4+1-1-(k+2) = k+2 by omega]
    simp only [extended, show k+2 < 2*k+4 by omega, if_true, DecimalDigits.output]
    rw [hpair, hc]
    unfold centerValue
    omega

def CoreTriple (q : Nat → Nat) (k a b : Nat) : Prop :=
  q (k+1) = a ∧ q (k+2) = b ∧ q (k+3) = a

/-- Full actual original-source classification. Both finite edges use the
actual middle state and its physical reflection, in both carry layers. -/
theorem incoming1000_core_three (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+4) q) (hg : carry q (2*k+4) = 1)
    (h0 : carry (nextColumns q (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns q (2*k+4)) (2*k+5)) (2*k+5) = 0)
    (hsmall : ∀ i, i < 2*k+5 → nextColumns
      (nextColumns (nextColumns q (2*k+4)) (2*k+5)) (2*k+5) i ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → nextColumns q (2*k+4) (j+1) = 9) :
    (k%2 = 0 ∧ (q (k+1) = 8 ∨ q (k+1) = 17) ∧
      CoreTriple (nextColumns q (2*k+4)) k 9 16) ∨
    (k%2 = 1 ∧ (q (k+1) = 7 ∨ q (k+1) = 16) ∧
      CoreTriple (nextColumns q (2*k+4)) k 15 14) := by
  let s : Nat → Nat := nextColumns q (2*k+4)
  have hap : Admissible (2*k+5) s := by
    have h := NormalizationBridge.admissible_next q (2*k+4) ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hb : NineBoundary s (2*k+5) k :=
    (incoming1000_nine_boundary q (2*k+4) ha hg h0 h1 hsmall
      k hk (by omega) h9).2
  have hp : Alternates k (q k) := by
    apply original_prefix_alternates q (2*k+4) k ha hg (by omega) hb.1 ?_ k
      (Nat.le_refl k)
    intro i hi hik
    have h := h9 (i-1) (by omega)
    simpa only [show i-1+1 = i by omega] using h
  have hclasses : OneClass (q k) ∨ EightClass (q k) := by
    by_cases he : k%2 = 0
    · exact Or.inl (by simpa only [Alternates, he, if_true] using hp)
    · exact Or.inr (by simpa only [Alternates, he, if_false] using hp)
  have hvalues := source_core_values q k ha hg hclasses
  have hq : ∀ i, i < 2*k+5 → s i ≤ 18 := hap.2.2.1
  have hs : ∀ i, i < 2*k+5 → s i = s (2*k+5-1-i) := hap.2.2.2.1
  let r : ProductState := profileState s (2*k+5) hq h0 (k+2) (by omega)
  have hleft : profileState s (2*k+5) hq h0 (k+1) (by omega) = 5 :=
    (hb.2.2 hq h0 (k+1) (by omega) (by omega) (by omega)).1
  have hreflect : profileState s (2*k+5) hq h0 (k+3) (by omega) =
      reflectState r := by
    have h := profileState_reflected s (2*k+5) hq h0 (k+2) (by omega)
    simpa only [show 2*k+5-(k+2) = k+3 by omega] using h
  have hf0 := profile_edgeB s (2*k+5) hq hs h0 h1
    (k+1) (by omega) (hsmall (k+1) (by omega))
  have hflabel : (⟨s (k+1), by have := hq (k+1) (by omega); omega⟩ : Symbol) =
      flankSymbol (q k) (q (k+1)) := by
    apply Fin.ext
    exact hvalues.1
  have hf : edgeB (flankSymbol (q k) (q (k+1))) 5 r = true := by
    rw [hflabel, hleft] at hf0
    exact hf0
  have hz0 := profile_edgeB s (2*k+5) hq hs h0 h1
    (k+2) (by omega) (hsmall (k+2) (by omega))
  have hzlabel : (⟨s (k+2), by have := hq (k+2) (by omega); omega⟩ : Symbol) =
      centerSymbol (q k) (q (k+1)) := by
    apply Fin.ext
    exact hvalues.2
  have hz : edgeB (centerSymbol (q k) (q (k+1))) r (reflectState r) = true := by
    rw [hzlabel, hreflect] at hz0
    exact hz0
  have hmirror : s (k+3) = s (k+1) := by
    have h := hs (k+3) (by omega)
    simpa only [show 2*k+5-1-(k+3) = k+1 by omega] using h
  have hcore := core_three_finite (q k) (q (k+1)) r hclasses
    (by have := ha.2.2.1 (k+1) (by omega); omega) hf hz
  rcases hcore with ⟨hclass, hx, _, hflank, hcenter⟩ |
    ⟨hclass, hx, _, hflank, hcenter⟩
  · have heven : k%2 = 0 := by
      by_cases he : k%2 = 0
      · exact he
      · have hother : EightClass (q k) := by
          simpa only [Alternates, he, if_false] using hp
        rcases hclass with h | h <;> rcases hother with h' | h' <;> omega
    exact Or.inl ⟨heven, hx, hvalues.1.trans hflank,
      hvalues.2.trans hcenter, hmirror.trans (hvalues.1.trans hflank)⟩
  · have hodd : k%2 = 1 := by
      by_cases he : k%2 = 0
      · have hother : OneClass (q k) := by
          simpa only [Alternates, he, if_true] using hp
        rcases hclass with h | h <;> rcases hother with h' | h' <;> omega
      · omega
    exact Or.inr ⟨hodd, hx, hvalues.1.trans hflank,
      hvalues.2.trans hcenter, hmirror.trans (hvalues.1.trans hflank)⟩

/-- Ordinary canonical form of the exact same-history alternatives. -/
theorem canonical1000_core_three (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9) :
    (k%2 = 0 ∧ (columnSum d (2*k+4) (k+1) = 8 ∨
      columnSum d (2*k+4) (k+1) = 17) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 9 16) ∨
    (k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14) := by
  have he : Canonical (step n) (extended (columnSum d (2*k+4)) (2*k+4))
      (2*k+5) := canonical_next_overflow n d (2*k+4) hcan hg
  have hpost : nextColumns (columnSum d (2*k+4)) (2*k+4) =
      columnSum (extended (columnSum d (2*k+4)) (2*k+4)) (2*k+5) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d (2*k+4)) (2*k+4)) (2*k+5) he
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal
  apply incoming1000_core_three (columnSum d (2*k+4)) k
    (NormalizationBridge.canonical_admissible n d (2*k+4) hcan) hg h0 h1
    ?_ hk h9
  simpa only [hpost] using hsmall

/-- On actual196 the9,16,9 branch extends the original nine prefix by one,
so the existing single-center modulus exclusion removes it. -/
theorem actual1961000_core_three (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9) :
    k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14 := by
  have hp : Palindrome (step (step (step (step (orbit 196 t))))) := by
    simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal
  have hcore := canonical1000_core_three (orbit 196 t) d k hcan hg
    h0 h1 h2 hp hk h9
  rcases hcore with ⟨_, _, htriple⟩ | hgood
  · have hL : 2*(k+1)+2 = 2*k+4 := by omega
    have hN : 2*(k+1)+3 = 2*k+5 := by omega
    have hex : ¬ Palindrome (orbit 196 (t+4)) := by
      apply actual1961000_single_center_excludes_palindrome t d (k+1)
      · simpa only [hL] using hcan
      · simpa only [hL] using hg
      · simpa only [hL, hN] using h0
      · simpa only [hL, hN] using h1
      · simpa only [hL, hN] using h2
      · omega
      · intro j hj
        rw [hL]
        by_cases hjk : j < k
        · exact h9 j hjk
        · have hj' : j = k := by omega
          subst j
          exact htriple.1
    exact False.elim (hex hpal)
  · exact hgood

/-- A wrong three-column core excludes the same fourth-output palindrome. -/
theorem actual1961000_bad_core_three_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9)
    (hbad : ¬ (k%2 = 1 ∧ (columnSum d (2*k+4) (k+1) = 7 ∨
      columnSum d (2*k+4) (k+1) = 16) ∧
      CoreTriple (nextColumns (columnSum d (2*k+4)) (2*k+4)) k 15 14)) :
    ¬ Palindrome (orbit 196 (t+4)) := by
  intro hp
  exact hbad (actual1961000_core_three t d k hcan hg h0 h1 h2 hp hk h9)

#print axioms profileState_reflected
#print axioms core_three_finite
#print axioms source_core_values
#print axioms incoming1000_core_three
#print axioms canonical1000_core_three
#print axioms actual1961000_core_three
#print axioms actual1961000_bad_core_three_excludes_palindrome
end P196.Actual196NongrowthAdjacency.Incoming1000CoreThree



