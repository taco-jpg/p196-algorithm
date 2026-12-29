import HC28AlternateTerminal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Original actual pair widths are unbounded and monotone.
    Therefore after ANY actual time there is a genuine growth step.
    This is not a bounded experiment or observation of a sample. -/
theorem actual_pair_growth_after (T : Nat) :
    ∃ t, T≤t ∧ (actualWord t).pairs.length<(actualWord (t+1)).pairs.length := by
  apply Classical.byContradiction
  intro hnone
  have hflat : ∀ k, (actualWord (T+k)).pairs.length=(actualWord T).pairs.length := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hn : ¬(actualWord (T+k)).pairs.length<(actualWord (T+k+1)).pairs.length :=
        fun h => hnone ⟨T+k,by omega,h⟩
      have hm := actual_pairs_width_mono (T+k) (T+k+1) (by omega)
      rw [show T+(k+1)=T+k+1 by omega]
      omega
  obtain ⟨u,hu⟩ := actual_long_pairs (actualWord T).pairs.length
  have htu : T≤u := by
    by_cases hh : T≤u
    · exact hh
    · have hm := actual_pairs_width_mono u T (by omega)
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le htu
  have hh := hflat k
  omega

/-- Original width delta is1 only when target literal center is
    absent. Each genuine pair-growth step implies target even. -/
theorem actual_growth_target_none (t : Nat)
    (h : (actualWord t).pairs.length<(actualWord (t+1)).pairs.length) :
    (actualWord (t+1)).center=none := by
  have hd := link_pairs_delta (actual_link t)
  have hp : 0<linkPairDelta (actualWord t).center (actualWord (t+1)).center := by omega
  cases he : (actualWord (t+1)).center with
  | none => rfl
  | some c =>
    unfold linkPairDelta at hp
    rw [he] at hp
    simp at hp

/-- Genuinely cofinally ACTUAL words of absent literal center,
    forced by original width growth. No conjectured suffix
    occurrence or special digit recurrence is used. -/
theorem actual_even_center_cofinal (B : Nat) :
    ∃ t, B≤(actualWord t).pairs.length ∧ (actualWord t).center=none := by
  obtain ⟨T,hT⟩ := actual_long_pairs B
  obtain ⟨t,ht,hgrow⟩ := actual_pair_growth_after T
  refine ⟨t+1,?_,actual_growth_target_none t hgrow⟩
  exact Nat.le_trans (Nat.le_of_lt hT) (actual_pairs_width_mono T (t+1) (by omega))

/-- Every actual even word's state is outside the whole original
    hypothetical M's t28 four-block orbit, because that orbit is
    terminally forbidden on even center by genuine literal links. -/
theorem gc28Actual_even_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) (t : Nat)
    (hcen : (actualWord t).center=none) :
    ¬gc28BlockOrbit M (M.run M.start (actualWord t).pairs) := by
  intro hmem
  have hr := gc28BlockOrbit_reject_even M hc hsafe hs hmem
  have ha := actual_accepts_every M hc hs t
  change M.final (M.run M.start (actualWord t).pairs) (actualWord t).center=true at ha
  rw [hcen,hr] at ha
  contradiction

/-- Genuine actual cofinal outside-orbit supply, not a virtual
    pumped word, and not a conjectured return of the t28 prefix. -/
theorem gc28Actual_even_outside_cofinal (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) (B : Nat) :
    ∃ t, B≤(actualWord t).pairs.length ∧ (actualWord t).center=none ∧
      ¬gc28BlockOrbit M (M.run M.start (actualWord t).pairs) := by
  obtain ⟨t,ht,hcen⟩ := actual_even_center_cofinal B
  exact ⟨t,ht,hcen,gc28Actual_even_outside M hc hsafe hs t hcen⟩

/-- Finite compactness forces ONE fixed state outside the whole
    block orbit that is attained by genuine even-center actual full
    words at arbitrarily large widths. Does not assume that state
    returns to the t28 block orbit root or that many distinct such
    states are forced. -/
theorem gc28_cofinal_actual_fixed_outside_state (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ s : Fin J, ¬gc28BlockOrbit M s ∧
      ∀ B, ∃ t, B≤(actualWord t).pairs.length ∧ (actualWord t).center=none ∧
        M.run M.start (actualWord t).pairs=s := by
  let P (s : Fin J) (B : Nat) : Prop :=
    ∃ t, B≤(actualWord t).pairs.length ∧ (actualWord t).center=none ∧
      M.run M.start (actualWord t).pairs=s
  have hm : ∀ s B C, B≤C → P s C → P s B := by
    intro s B C hBC h
    obtain ⟨t,ht,hc',hq⟩ := h
    exact ⟨t,Nat.le_trans hBC ht,hc',hq⟩
  have hH : ∀ B, ∃ s∈List.finRange J, P s B := by
    intro B
    obtain ⟨t,ht,hcen⟩ := actual_even_center_cofinal B
    exact ⟨M.run M.start (actualWord t).pairs,List.mem_ofFn.mpr ⟨_,rfl⟩,t,ht,hcen,rfl⟩
  obtain ⟨s,_,hP⟩ := finite_cofinal_fiber _ P hm hH
  refine ⟨s,?_,hP⟩
  obtain ⟨t,_,hcen,hq⟩ := hP 0
  rw [←hq]
  exact gc28Actual_even_outside M hc hsafe hs t hcen

#print axioms actual_pair_growth_after
#print axioms actual_growth_target_none
#print axioms actual_even_center_cofinal
#print axioms gc28Actual_even_outside
#print axioms gc28Actual_even_outside_cofinal
#print axioms gc28_cofinal_actual_fixed_outside_state
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
