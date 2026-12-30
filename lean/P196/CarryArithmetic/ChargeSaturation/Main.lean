import P196.CarryArithmetic.ChargeSaturation.Words

/-! Every half-width at least three admits literal legal mirrored words
with all three source modular charges, for arbitrary legal exterior prefixes.
These are constraint witnesses, not states connected by an ordinary orbit. -/
namespace PaperChargeSaturation

open Agent2Exterior

theorem charges_for_any_exteriors (E F : List Nat) (padding : Nat) :
    ∃ u v r : Nat, u ≤ 18 ∧ v ≤ 18 ∧ r ≤ 2 ∧
      sourceMass E u v r % 3 = 0 ∧
      (targetMass F padding u v r - sourceMass E u v r) % 9 = 0 ∧
      alternatingSum (targetWord F padding u v r) % 11 = 0 := by
  let e := paritySign (F.length + padding)
  let Q := alternatingSum (targetWord F padding 0 0 0)
  obtain ⟨u,v,r,hu,hv,hr,h3,h9,h11⟩ :=
    legal_coefficients_for_all_charges (-(E.sum : Int)) ((E.sum : Int)-F.sum) (e*Q)
  refine ⟨u,v,r,hu,hv,hr,?_,?_,?_⟩
  · unfold sourceMass
    omega
  · unfold targetMass sourceMass
    omega
  · rw [target_word_charge F padding u v r hu hv hr]
    change (Q-e*(2*(u : Int)-2*v+2*r))%11=0
    dsimp only [e] at h11 ⊢
    rcases paritySign_cases (F.length+padding) with he | he <;>
      simp only [he,Int.one_mul,Int.neg_mul,Int.one_mul] at h11 ⊢ <;> omega

/-- Exact literal-word meaning of simultaneous modular feasibility. -/
structure ModularCenter (E F : List Nat) (w u v r : Nat) : Prop where
  uBound : u ≤ 18
  vBound : v ≤ 18
  rBound : r ≤ 2
  sourceLength : (sourceWord E (w-3) u v r).length = 2*(E.length+w)
  targetLength : (targetWord F (w-3) u v r).length =
    (sourceWord E (w-3) u v r).length + 9
  sourceMirrored : (sourceWord E (w-3) u v r).reverse = sourceWord E (w-3) u v r
  targetMirrored : (targetWord F (w-3) u v r).reverse = targetWord F (w-3) u v r
  sourceLegal : ∀ x ∈ sourceWord E (w-3) u v r, x ≤ 18
  targetLegal : ∀ x ∈ targetWord F (w-3) u v r, x ≤ 18
  targetMiddleEven : (18-2*r)%2=0
  sourceModThree : sourceMass E u v r % 3 = 0
  sameMassModNine : (targetMass F (w-3) u v r - sourceMass E u v r)%9=0
  targetModEleven : alternatingSum (targetWord F (w-3) u v r)%11=0

/-- The source theorem for every width, strengthened to arbitrary exterior
prefixes with the correct length difference; no finite width cap is used. -/
theorem every_half_width (E F : List Nat) (w : Nat) (hw : 3 ≤ w)
    (hE : ∀ x ∈ E, x ≤ 18) (hF : ∀ x ∈ F, x ≤ 18)
    (hlen : F.length = E.length + 5) :
    ∃ u v r : Nat, ModularCenter E F w u v r := by
  obtain ⟨u,v,r,hu,hv,hr,h3,h9,h11⟩ := charges_for_any_exteriors E F (w-3)
  have hlegal := legal_words E F (w-3) u v r hE hF hu hv hr
  have hmirror := mirrored_words E F (w-3) u v r
  refine ⟨u,v,r,{
    uBound := hu
    vBound := hv
    rBound := hr
    sourceLength := ?_
    targetLength := ?_
    sourceMirrored := hmirror.1
    targetMirrored := hmirror.2
    sourceLegal := hlegal.1
    targetLegal := hlegal.2.1
    targetMiddleEven := hlegal.2.2
    sourceModThree := h3
    sameMassModNine := h9
    targetModEleven := h11 }⟩
  · rw [source_word_length]
    omega
  · rw [target_word_length, source_word_length, hlen]
    omega

#print axioms constructive_surjectivity
#print axioms legal_coefficients_for_all_charges
#print axioms source_word_mass
#print axioms target_word_mass
#print axioms target_word_charge
#print axioms source_word_length
#print axioms target_word_length
#print axioms mirrored_words
#print axioms legal_words
#print axioms charges_for_any_exteriors
#print axioms every_half_width

end PaperChargeSaturation
