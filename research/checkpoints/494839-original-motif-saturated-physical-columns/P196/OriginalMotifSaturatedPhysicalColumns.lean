import P196.OriginalMotifScalarBoundaryLift
import P196.OriginalMotifSaturatedSpatial

/-! Source-only actual packed-digit column adapter for an infinite legal scalar
path with alternating flat/growth labels. Every digit and carry is taken from
the qualified canonical packed value at its current true width. The two
generic private adapters below retain the exact bodies of
OriginalMotifScalarEightPhysicalPorts (source 91c28b62); no eight-clock graph
or finite enumeration is imported. Native Lean verification is pending. -/
namespace P196.OriginalMotifSaturatedPhysicalColumns
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifSaturatedInverseCells
open P196.OriginalMotifSaturatedSpatial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem packed_legal_edge_columns (S L x y d x' y' d' g : Nat)
    (hS : 0<S) (h : LegalScalarBoundary S x y d x' y' d' g) :
    let W := S+L+S
    let q := columnSum (scalarPackedDigits S L x y d) W
    let e' := scalarPackedDigits S (L+g) x' y' d'
    carry q W=g ∧ (∀ i, i<W → output q i=e' i) ∧
      (g=1 → e' W=1) := by
  let W := S+L+S
  let e := scalarPackedDigits S L x y d
  let e' := scalarPackedDigits S (L+g) x' y' d'
  let n := scalarPacked S L x y d
  let n' := scalarPacked S (L+g) x' y' d'
  let q := columnSum e W
  have hh := h
  obtain ⟨hx,hyl,hyu,hx',hyl',hyu',hd,hd',hg,_,_,_⟩ := hh
  have hc : Canonical n e W :=
    scalar_packed_canonical S L _ _ _ hS hx hyl hyu (by omega)
  have hcn : Canonical n' e' (W+g) := by
    have he : S+(L+g)+S=W+g := by dsimp [W]; omega
    rw [←he]
    exact scalar_packed_canonical S (L+g) _ _ _ hS hx' hyl' hyu' (by omega)
  have hs : Lychrel196.step n=n' :=
    scalar_packed_step S L _ _ _ _ _ _ _ hS h
  change carry q W=g ∧ (∀ i, i<W → output q i=e' i) ∧
      (g=1 → e' W=1)
  rcases actual_overflow_cases e W hc.2.1 with h0|h1
  · have hnext := canonical_next_no_overflow n e W hc h0
    rw [hs] at hnext
    have hlen := (decimalLength_of_canonical _ _ _ hnext).symm.trans
      (decimalLength_of_canonical _ _ _ hcn)
    have hg0 : g=0 := by omega
    have hcn0 : Canonical n' e' W := by
      simpa only [hg0,Nat.add_zero] using hcn
    refine ⟨h0.trans hg0.symm,?_,?_⟩
    · exact value_injective _ _ W hnext.2.1 hcn0.2.1
        (hnext.2.2.2.trans hcn0.2.2.2.symm)
    · intro hbad
      omega
  · have hnext := canonical_next_overflow n e W hc h1
    rw [hs] at hnext
    have hlen := (decimalLength_of_canonical _ _ _ hnext).symm.trans
      (decimalLength_of_canonical _ _ _ hcn)
    have hg1 : g=1 := by omega
    have hcn1 : Canonical n' e' (W+1) := by
      simpa only [hg1] using hcn
    have he := value_injective _ _ (W+1) hnext.2.1 hcn1.2.1
      (hnext.2.2.2.trans hcn1.2.2.2.symm)
    refine ⟨h1.trans hg1.symm,?_,?_⟩
    · intro i hi
      have ht := he i (by omega)
      simpa only [extended,if_pos hi] using ht
    · intro _
      have ht := he W (by omega)
      simpa only [extended,Nat.lt_irrefl,if_false,h1] using ht.symm

private theorem packed_middle_column (S L x y d i : Nat)
    (hl : S≤i) (hu : i<S+L) :
    columnSum (scalarPackedDigits S L x y d) (S+L+S) i=2*d := by
  have hrlo : S≤S+L+S-1-i := by omega
  have hrhi : S+L+S-1-i<S+L := by omega
  have hd (j : Nat) (hjl : S≤j) (hju : j<S+L) :
      scalarPackedDigits S L x y d j=d := by
    change (if j<S then x/10^j%10 else if j<S+L then d
      else y/10^(j-(S+L))%10)=d
    simp only [if_neg (show ¬ j<S by omega),if_pos hju]
  unfold columnSum reflected
  rw [hd i hl hu,hd _ hrlo hrhi]
  omega

private theorem output_carry_cell (q : Nat → Nat) (i : Nat) :
    output q i + 10 * carry q (i+1) = q i + carry q i := by
  exact Nat.mod_add_div _ _

/-- The arrays are actual current packed digits and carries. The inner cut
is S+1 and the initial homogeneous middle has length seven. Growth shifts
the high output to the next inner spatial cut. -/
theorem scalar_legal_alternating_columns
    (S : Nat) (x y d g : Nat → Nat) (hS : 0 < S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hflat : ∀ r, g (2*r) = 0)
    (hgrowth : ∀ r, g (2*r+1) = 1) :
    let M := grownMiddle g 7
    let W := fun t => S + M t + S
    let E := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let Q := fun t => columnSum (E t) (W t)
    let a := fun i t => E t i
    let b := fun i t => E t (W t - 1 - i)
    let lo := fun i t => carry (Q t) i
    let hi := fun i t => carry (Q t) (W t - i)
    ∃ k : Nat, k ≤ 1 ∧
      (∀ i, i < S+1 → ∀ t, a i t ≤ 9) ∧
      (∀ i, i < S+1 → ∀ t, b i t ≤ 9) ∧
      (∀ i, i ≤ S+1 → ∀ t, lo i t ≤ 1) ∧
      (∀ i, i ≤ S+1 → ∀ t, hi i t ≤ 1) ∧
      FlatGrowthColumns (S+1) a b lo hi ∧
      ShiftedFamily k (S+1) 0 lo hi b ∧
      (∀ t, lo 0 t = 0) ∧
      (∀ r, b 0 (2*r+2) = 1) := by
  let M := grownMiddle g 7
  let W := fun t => S + M t + S
  let E := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let Q := fun t => columnSum (E t) (W t)
  let a := fun i t => E t i
  let b := fun i t => E t (W t - 1 - i)
  let lo := fun i t => carry (Q t) i
  let hi := fun i t => carry (Q t) (W t - i)
  have hM : ∀ t, 7 ≤ M t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl 7
    | succ t ih =>
      change 7 ≤ M t + g t
      omega
  have hd : ∀ t, d t = 3 ∨ d t = 6 := by
    intro t
    obtain ⟨_,_,_,_,_,_,ht,_,_,_,_,_⟩ := h t
    exact ht
  have hflip : ∀ t, d (t+1) = 9 - d t := by
    intro t
    obtain ⟨_,_,_,_,_,_,_,ht,_,_,_,_⟩ := h t
    exact ht
  have hc : ∀ t,
      Canonical (scalarPacked S (M t) (x t) (y t) (d t))
        (E t) (W t) := by
    intro t
    obtain ⟨hx,hyl,hyu,_,_,_,hdt,_,_,_,_,_⟩ := h t
    exact scalar_packed_canonical S (M t) _ _ _ hS hx hyl hyu (by omega)
  have hcarry : ∀ t i, i ≤ W t → carry (Q t) i ≤ 1 := by
    intro t i hiw
    exact carry_bounded _ _ (columnSum_bounded _ _ (hc t).2.1) i hiw
  have hedge : ∀ t,
      carry (Q t) (W t) = g t ∧
      (∀ i, i < W t → output (Q t) i = E (t+1) i) ∧
      (g t = 1 → E (t+1) (W t) = 1) := by
    intro t
    exact packed_legal_edge_columns S (M t) _ _ _ _ _ _ _ hS (h t)
  have hwidth : ∀ t, W (t+1) = W t + g t := by
    intro t
    change S + (M t + g t) + S = (S + M t + S) + g t
    omega
  have hroom : ∀ t i, i ≤ S+1 → i < W t := by
    intro t i his
    have hm := hM t
    dsimp only [W]
    omega
  have ha : ∀ i, i < S+1 → ∀ t, a i t ≤ 9 := by
    intro i his t
    exact (hc t).2.1 i (hroom t i (by omega))
  have hb : ∀ i, i < S+1 → ∀ t, b i t ≤ 9 := by
    intro i his t
    have hw := (hc t).1
    exact (hc t).2.1 (W t - 1 - i) (by omega)
  have hlo : ∀ i, i ≤ S+1 → ∀ t, lo i t ≤ 1 := by
    intro i his t
    exact hcarry t i (by have hh := hroom t i his; omega)
  have hhi : ∀ i, i ≤ S+1 → ∀ t, hi i t ≤ 1 := by
    intro i _ t
    exact hcarry t (W t-i) (by omega)
  have hlow : ∀ t i, i < S+1 →
      a i (t+1) + 10*lo (i+1) t =
        a i t + b i t + lo i t := by
    intro t i his
    have he := (hedge t).2.1 i (hroom t i (by omega))
    change E (t+1) i + 10*carry (Q t) (i+1) =
      Q t i + carry (Q t) i
    rw [← he]
    exact output_carry_cell (Q t) i
  have hhighFlat : ∀ t i, i < S+1 → g t = 0 →
      b i (t+1) + 10*hi i t =
        a i t + b i t + hi (i+1) t := by
    intro t i his hg
    have hiw := hroom t i (by omega)
    have hnext : W (t+1) - 1 - i = W t - 1 - i := by
      rw [hwidth t, hg, Nat.add_zero]
    have hout : b i (t+1) = output (Q t) (W t-1-i) := by
      change E (t+1) (W (t+1)-1-i) = _
      rw [hnext]
      exact ((hedge t).2.1 _ (by omega)).symm
    have hsucc : W t-i = (W t-1-i)+1 := by omega
    have hinner : W t-(i+1) = W t-1-i := by omega
    have hsym : Q t (W t-1-i) = Q t i :=
      (columnSum_symmetric (E t) (W t) i hiw).symm
    change b i (t+1) + 10*carry (Q t) (W t-i) =
      Q t i + carry (Q t) (W t-(i+1))
    rw [hout, hsucc, hinner]
    rw [output_carry_cell, hsym]
  have hhighGrowth : ∀ t i, i < S+1 → g t = 1 →
      b (i+1) (t+1) + 10*hi i t =
        a i t + b i t + hi (i+1) t := by
    intro t i his hg
    have hiw := hroom t i (by omega)
    have hnext : W (t+1) - 1 - (i+1) = W t - 1 - i := by
      rw [hwidth t, hg]
      omega
    have hout : b (i+1) (t+1) = output (Q t) (W t-1-i) := by
      change E (t+1) (W (t+1)-1-(i+1)) = _
      rw [hnext]
      exact ((hedge t).2.1 _ (by omega)).symm
    have hsucc : W t-i = (W t-1-i)+1 := by omega
    have hinner : W t-(i+1) = W t-1-i := by omega
    have hsym : Q t (W t-1-i) = Q t i :=
      (columnSum_symmetric (E t) (W t) i hiw).symm
    change b (i+1) (t+1) + 10*carry (Q t) (W t-i) =
      Q t i + carry (Q t) (W t-(i+1))
    rw [hout, hsucc, hinner]
    rw [output_carry_cell, hsym]
  have hcolumns : FlatGrowthColumns (S+1) a b lo hi := by
    intro i his r
    refine ⟨hlow (2*r) i his, hhighFlat (2*r) i his (hflat r), ?_, ?_⟩
    · simpa only [show 2*r+1+1 = 2*r+2 by omega]
        using hlow (2*r+1) i his
    · simpa only [show 2*r+1+1 = 2*r+2 by omega]
        using hhighGrowth (2*r+1) i his (hgrowth r)
  have hmiddleDigit : ∀ t i, S ≤ i → i < S+M t → E t i = d t := by
    intro t i hli hui
    change (if i<S then x t/10^i%10 else if i<S+M t then d t
      else y t/10^(i-(S+M t))%10) = d t
    simp only [if_neg (show ¬ i<S by omega), if_pos hui]
  have hmiddleColumn : ∀ t i, S ≤ i → i < S+M t → Q t i = 2*d t := by
    intro t i hli hui
    exact packed_middle_column S (M t) (x t) (y t) (d t) i hli hui
  have hinnerDigit : ∀ t, b (S+1) t = d t := by
    intro t
    have hm := hM t
    apply hmiddleDigit
    · dsimp only [W]
      omega
    · dsimp only [W]
      omega
  have hinnerLow : ∀ t, lo (S+1) t = if d t=6 then 1 else 0 := by
    intro t
    have hm := hM t
    have hcb := hcarry t S (by dsimp only [W]; omega)
    have hq := hmiddleColumn t S (Nat.le_refl S) (by omega)
    change (Q t S + carry (Q t) S)/10 = if d t=6 then 1 else 0
    rw [hq]
    rcases hd t with h3 | h6
    · simp only [h3, if_neg (show ¬ (3:Nat)=6 by decide)] <;> omega
    · simp only [h6, if_pos rfl] <;> omega
  have hinnerHigh : ∀ t, hi (S+1) t = if d t=6 then 1 else 0 := by
    intro t
    have hm := hM t
    have hcb := hcarry t (W t-1-(S+1)) (by omega)
    have hindex : W t-(S+1) = (W t-1-(S+1))+1 := by
      dsimp only [W]
      omega
    have hq := hmiddleColumn t (W t-1-(S+1))
      (by dsimp only [W]; omega) (by dsimp only [W]; omega)
    change carry (Q t) (W t-(S+1)) = if d t=6 then 1 else 0
    rw [hindex, carry, hq]
    rcases hd t with h3 | h6
    · simp only [h3, if_neg (show ¬ (3:Nat)=6 by decide)] <;> omega
    · simp only [h6, if_pos rfl] <;> omega
  have hphase : ∀ r, d (2*r) = d 0 ∧ d (2*r+1) = 9-d 0 := by
    intro r
    induction r with
    | zero =>
      exact ⟨rfl, hflip 0⟩
    | succ r ih =>
      have htwo : d (2*(r+1)) = d 0 := by
        rw [show 2*(r+1) = (2*r+1)+1 by omega, hflip, ih.2]
        rcases hd 0 with h3 | h6 <;> omega
      exact ⟨htwo, by rw [hflip, htwo]⟩
  have hfamily : ∃ k : Nat, k ≤ 1 ∧ ShiftedFamily k (S+1) 0 lo hi b := by
    rcases hd 0 with h3 | h6
    · refine ⟨0, by decide, ?_⟩
      intro r
      have he : d (2*r) = 3 := (hphase r).1.trans h3
      have ho : d (2*r+1) = 6 := by rw [(hphase r).2, h3]
      have hn : d (2*r+2) = 3 := by
        have ht := (hphase (r+1)).1.trans h3
        simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using ht
      change lo (S+1) (2*r) = 0 ∧ hi (S+1) (2*r) = 0 ∧
        hi (S+1) (2*r+1) = 1-0 ∧
        b (S+1) (2*r+2) + lo (S+1) (2*r+1) = 4+2*0
      rw [hinnerLow, hinnerHigh, hinnerHigh, hinnerDigit, hinnerLow, he, ho, hn] <;> decide
    · refine ⟨1, by decide, ?_⟩
      intro r
      have he : d (2*r) = 6 := (hphase r).1.trans h6
      have ho : d (2*r+1) = 3 := by rw [(hphase r).2, h6]
      have hn : d (2*r+2) = 6 := by
        have ht := (hphase (r+1)).1.trans h6
        simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using ht
      change lo (S+1) (2*r) = 1 ∧ hi (S+1) (2*r) = 1 ∧
        hi (S+1) (2*r+1) = 1-1 ∧
        b (S+1) (2*r+2) + lo (S+1) (2*r+1) = 4+2*1
      rw [hinnerLow, hinnerHigh, hinnerHigh, hinnerDigit, hinnerLow, he, ho, hn] <;> decide
  have houterLow : ∀ t, lo 0 t = 0 := by
    intro t
    rfl
  have houterHigh : ∀ r, b 0 (2*r+2) = 1 := by
    intro r
    have ht := (hedge (2*r+1)).2.2 (hgrowth r)
    have hn : W (2*r+2)-1-0 = W (2*r+1) := by
      have hw := hwidth (2*r+1)
      rw [hgrowth r] at hw
      have hidx : (2*r+1)+1 = 2*r+2 := by omega
      rw [hidx] at hw
      omega
    change E (2*r+2) (W (2*r+2)-1-0) = 1
    rw [hn]
    simpa only [show 2*r+1+1 = 2*r+2 by omega] using ht
  obtain ⟨k,hk,hf⟩ := hfamily
  exact ⟨k,hk,ha,hb,hlo,hhi,hcolumns,hf,houterLow,houterHigh⟩

/-- An infinite legal scalar packed path cannot alternate flat/growth
forever. The contradiction is at the actual outer decimal boundary. -/
theorem scalar_legal_alternating_impossible
    (S : Nat) (x y d g : Nat → Nat) (hS : 0 < S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hflat : ∀ r, g (2*r) = 0)
    (hgrowth : ∀ r, g (2*r+1) = 1) :
    False := by
  obtain ⟨k,hk,ha,hb,hlo,_,he,hf,hl0,hb0⟩ :=
    scalar_legal_alternating_columns S x y d g hS h hflat hgrowth
  exact inverse_family_columns_impossible (S+1) k _ _ _ _
    hk ha hb hlo he hf hl0 hb0

#print axioms scalar_legal_alternating_columns
#print axioms scalar_legal_alternating_impossible
end P196.OriginalMotifSaturatedPhysicalColumns
