import P196.Boundaries.Scalar240.ThirdColumn.ThirdFinite
import P196.Boundaries.Scalar240.ThirdColumn.ThirdPhysical
import P196.Boundaries.Scalar240.OuterColumns.ExceptionalHead

/-! Actual240 closed-walk consumer of the coupled third/penultimate
finite certificates. Every physical row and239-to0 edge remains independent.
The clock reduction does not impose a twelve-row cap period. -/
namespace W20ScalarT240
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

attribute [local irreducible] thirdStages thirdDomain thirdPrune

/-- Existing head and penultimate constraints exclude width2.
The earlier caps_width_two theorem supplies the width0/1 exclusions. -/
theorem caps_width_three (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) : 3≤width := by
  have hw := caps_width_two width rows h
  by_cases hthree : 3≤width
  · exact hthree
  have htwo : width=2 := by omega
  subst width
  have hh := caps_head_bulk_except45 2 rows h 1 (by decide) (by decide)
  have hbulk : (leftRow 1).getD (cut 1%20) 0=11 := by decide
  rw [hbulk] at hh
  have hx : penultDigit 2 (rows.getD 1 [])=11 := by
    simpa only [penultDigit,headDigit] using hh
  have hd := caps_penult_domains 2 rows (by decide) h 1 (by decide)
  change penultDigit 2 (rows.getD 1 [])∈[12,16] at hd
  rw [hx] at hd
  simp at hd

/-- Only the arithmetic coefficient clock is reduced modulo12. -/
theorem thirdStep_mod12 (t z x zz xx : Nat)
    (h : ThirdStep t z x zz xx) : ThirdStep (t%12) z x zz xx := by
  have h2 : t%12%2=t%2 := by omega
  have h4 : t%12%4=t%4 := by omega
  have h6 : t%12%6=t%6 := by omega
  have hn : ((t%12+1)%240)%6=((t+1)%240)%6 := by omega
  simpa only [ThirdStep,scalarCarry,scalar,h2,h4,h6,hn] using h

/-- Each actual240-edge closed walk survives all four certified
incoming/outgoing pruning rounds. No short temporal word period is assumed. -/
theorem third_closed_domains (X : Nat → Nat)
    (hb : ∀ t, t<240 → X t∈thirdDomain 0 (t%12))
    (he : ∀ t, t<240 →
      thirdPairB (t%12) (X t) (X ((t+1)%240))=true) :
    ∀ k, k≤4 → ∀ t, t<240 → X t∈thirdDomain k (t%12) := by
  intro k
  induction k with
  | zero =>
    intro hk t ht
    exact hb t ht
  | succ k ih =>
    intro hk t ht
    have hkm : k<4 := by omega
    have hp : (t+239)%240<240 := by omega
    have hn : (t+1)%240<240 := by omega
    have hpn : ((t+239)%240+1)%240=t := by omega
    have hpm : ((t+239)%240)%12=(t%12+11)%12 := by omega
    have hnm : ((t+1)%240)%12=(t%12+1)%12 := by omega
    rw [third_prune_checked ⟨k,hkm⟩ ⟨t%12,by omega⟩]
    unfold thirdPrune
    apply List.mem_filter.mpr
    refine ⟨ih (by omega) t ht,?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · apply List.any_eq_true.mpr
      refine ⟨X ((t+239)%240),?_,?_⟩
      · simpa only [hpm] using ih (by omega) ((t+239)%240) hp
      · simpa only [hpm,hpn] using he ((t+239)%240) hp
    · apply List.any_eq_true.mpr
      refine ⟨X ((t+1)%240),?_,he t ht⟩
      simpa only [hnm] using ih (by omega) ((t+1)%240) hn

/-- Every accepted cap has its actual coupled third/penultimate code in
the certified necessary phase domain. No separate width premise is needed. -/
theorem caps_third_domains (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    pairCode (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))∈thirdDomain 4 (t%12) := by
  have hw := caps_width_three width rows h
  apply third_closed_domains (fun s =>
    pairCode (thirdDigit width (rows.getD s []))
      (penultDigit width (rows.getD s []))) ?_ ?_ 4 (by decide) t ht
  · intro s hs
    rw [third_initial_checked ⟨s%12,by omega⟩]
    apply List.mem_flatMap.mpr
    refine ⟨penultDigit width (rows.getD s []),
      caps_penult_domains width rows (by omega) h s hs,?_⟩
    apply List.mem_map.mpr
    refine ⟨thirdDigit width (rows.getD s []),?_,rfl⟩
    apply List.mem_range.mpr
    have hz := (caps_third_step width rows hw h s hs).1
    omega
  · intro s hs
    have hstep := caps_third_step width rows hw h s hs
    have hz : thirdDigit width (rows.getD s [])<19 := by
      have hb := hstep.1
      omega
    have hnz : thirdDigit width (rows.getD ((s+1)%240) [])<19 := by
      have hb := hstep.2.2.1
      omega
    dsimp only [thirdPairB]
    rw [pairCode_mod _ _ hz,pairCode_div _ _ hz,
      pairCode_mod _ _ hnz,pairCode_div _ _ hnz]
    exact thirdB_of_step _ _ _ _ _ (thirdStep_mod12 _ _ _ _ _ hstep)

/-- The certified coupled domain makes the actual third coefficient
nonneutral at clock phases5,6,10; other phases remain unrestricted here. -/
theorem caps_third_ne_nine (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t : Nat) (ht : t<240)
    (hp : t%12=5 ∨ t%12=6 ∨ t%12=10) :
    thirdDigit width (rows.getD t [])≠9 := by
  have hs := caps_third_step width rows (caps_width_three width rows h) h t ht
  have hz := hs.1
  have hx := hs.2.1
  have hc : pairCode (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))<361 := by
    unfold pairCode
    omega
  have hd := caps_third_domains width rows h t ht
  have hn := third_reset_checked ⟨t%12,by omega⟩
    ⟨pairCode (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t [])),hc⟩ hp hd
  simpa only [pairCode_mod _ _ (by omega : thirdDigit width (rows.getD t [])<19)]
    using hn

/-- At the certified phases every binary inlet gives the same actual
third-column outgoing carry. No claim is made at the other phases. -/
theorem caps_third_carry_reset (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (t c : Nat) (ht : t<240) (hc : c≤1)
    (hp : t%12=5 ∨ t%12=6 ∨ t%12=10) :
    (thirdDigit width (rows.getD t [])+c)/10=
      thirdDigit width (rows.getD t []) / 10 := by
  have hb := (caps_third_step width rows (caps_width_three width rows h) h t ht).1
  have hn := caps_third_ne_nine width rows h t ht hp
  omega

#print axioms caps_width_three
#print axioms thirdStep_mod12
#print axioms third_closed_domains
#print axioms caps_third_domains
#print axioms caps_third_ne_nine
#print axioms caps_third_carry_reset
end W20ScalarT240
