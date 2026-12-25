import P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges

/-! Actual phase-nine last-sixteen pairs retain the exceptional low branch.
The phase-ten inlet and phase-eleven outlet remain correlated with it. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseNineSixteenPairs (b w c d e : Nat) : Prop :=
  (c=0 ∧ (w=2+10*b ∨ w=3+10*b) ∧ e=1) ∨
  (c=1 ∧ (w=6+10*b ∨ w=7+10*b) ∧ e=1) ∨
  (b=0 ∧ (w=4 ∨ w=9) ∧ c=0 ∧ d=1 ∧ e=0)

/-- The omitted four-case satisfies the scalar premises. This is not a
physical return witness; it refutes only the earlier scalar conclusion. -/
theorem phase9_sixteen_low_four_scalar_counterexample :
    let b : Nat := 0
    let w : Nat := 4
    let c : Nat := 0
    let d : Nat := 1
    let e : Nat := 0
    let f : Nat := 0
    let w10 := (w+c)%10+(w+1)%10
    let a10 := (w10+d)/10
    let z11 := (5+9*b+a10)%10+(w10+b)%10
    let z12 := (z11+e)%10+(z11+1)%10
    let x13 := (2+(z12+f)/10)%10+z12%10
    (w+c)/10=b ∧ (z11+e)/10=1 ∧ (x13=4 ∨ x13=8) ∧
      ¬ ((c=0 ∧ (w=2+10*b ∨ w=3+10*b) ∧ e=1) ∨
         (c=1 ∧ (w=6+10*b ∨ w=7+10*b) ∧ e=1) ∨
         (b=0 ∧ w=9 ∧ c=0 ∧ d=1 ∧ e=0)) := by
  decide +kernel

private theorem phase9_sixteen_pairs_finite :
    ∀ (b : Fin 2) (w : Fin 19) (c d e f : Fin 2),
      let w10 := (w.val+c.val)%10+(w.val+1)%10
      let a10 := (w10+d.val)/10
      let z11 := (5+9*b.val+a10)%10+(w10+b.val)%10
      let z12 := (z11+e.val)%10+(z11+1)%10
      let x13 := (2+(z12+f.val)/10)%10+z12%10
      (w.val+c.val)/10=b.val →
      (z11+e.val)/10=1 →
      (x13=4 ∨ x13=8) →
      PhaseNineSixteenPairs b.val w.val c.val d.val e.val := by
  intro b w c d e f
  have hbCases : b.val=0 ∨ b.val=1 := by
    have hb := b.isLt
    omega
  have hcCases : c.val=0 ∨ c.val=1 := by
    have hb := c.isLt
    omega
  have hdCases : d.val=0 ∨ d.val=1 := by
    have hb := d.isLt
    omega
  have heCases : e.val=0 ∨ e.val=1 := by
    have hb := e.isLt
    omega
  have hfCases : f.val=0 ∨ f.val=1 := by
    have hb := f.isLt
    omega
  have hwCases : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by
    have hw := w.isLt
    omega
  rcases hbCases with hb|hb <;>
  rcases hwCases with hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw <;>
  rcases hcCases with hc|hc <;>
  rcases hdCases with hd|hd <;>
  rcases heCases with he|he <;>
  rcases hfCases with hf|hf <;>
  simp_all [PhaseNineSixteenPairs]

private theorem phase9_sixteen_pairs_numeric
    (b w c d e f w10 z11 z12 x13 : Nat)
    (hb : b≤1) (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (he : e≤1) (hf : f≤1)
    (h9out : (w+c)/10=b)
    (hw10 : w10=(w+c)%10+(w+1)%10)
    (hz11 : z11=(5+9*b+(w10+d)/10)%10+(w10+b)%10)
    (h11out : (z11+e)/10=1)
    (hz12 : z12=(z11+e)%10+(z11+1)%10)
    (hx13 : x13=(2+(z12+f)/10)%10+z12%10)
    (hdom : x13=4 ∨ x13=8) :
    PhaseNineSixteenPairs b w c d e := by
  subst w10
  subst z11
  subst z12
  subst x13
  exact phase9_sixteen_pairs_finite ⟨b,by omega⟩ ⟨w,by omega⟩
    ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨f,by omega⟩ h9out h11out hdom

theorem returning_phase9_sixteen_pairs
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (b : Nat) (hb : b≤1)
    (hz9 : tail1 (Q 9)=12+4*b) (hx9 : tail0 (Q 9)=16)
    (ha9 : thirdOutlet Q 9=b) :
    PhaseNineSixteenPairs b (tail2 (Q 9)) (thirdInlet Q 9)
      (thirdInlet Q 10) (thirdOutlet Q 11) := by
  have hbvalues : b=0 ∨ b=1 := by omega
  have hw9width : 4≤(Q 9).length := by
    rw [returning_left_constant_width 0 Q h 9 (by decide)]
    omega
  have hprefix9 := prefix3_exit (Q 9) hw9width (tableFrame 9).lowIn
  change thirdInlet Q 9=(tail3 (Q 9)+fourthInlet Q 9)/10 at hprefix9
  have h9 := returning_three_tail 0 Q h hw 9 (by decide)
  change ThreeTailStep false false 16 (tail3 (Q 9)) (tail2 (Q 9))
    (tail1 (Q 9)) (tail0 (Q 9)) (fourthInlet Q 9)
    (tail2 (Q 10)) (tail1 (Q 10)) (tail0 (Q 10)) at h9
  rw [hx9] at h9
  dsimp only [ThreeTailStep] at h9
  rw [←hprefix9] at h9
  rcases h9 with ⟨_,_,_,hp9,hw10⟩
  have hhigh9 : (tail1 (Q 9)+1)/10=1 := by omega
  change tail2 (Q 10)=(tail2 (Q 9)+thirdInlet Q 9)%10+
    (tail2 (Q 9)+(tail1 (Q 9)+1)/10)%10 at hw10
  rw [hhigh9] at hw10
  dsimp only [TwoTailStep] at hp9
  rcases hp9 with ⟨_,_,_,hw9,hc9,_,_,_,hX10,hz10raw⟩
  have hlow9 : (tail1 (Q 9)+thirdOutlet Q 9)/10=1 := by
    rw [hz9,ha9]
    omega
  have hx10 := hX10 rfl
  change tail0 (Q 10)=(16+(tail1 (Q 9)+thirdOutlet Q 9)/10)%10+7 at hx10
  rw [hlow9] at hx10
  change tail0 (Q 10)=14 at hx10
  change tail1 (Q 10)=(tail1 (Q 9)+thirdOutlet Q 9)%10+
    (tail1 (Q 9)+1)%10 at hz10raw
  rw [hz9,ha9] at hz10raw
  have hz10 : tail1 (Q 10)=5+9*b := by omega
  have h10 := returning_left_two_tail 0 Q h (by omega) 10 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 10)) (tail0 (Q 10))
    (tail2 (Q 10)) (thirdInlet Q 10) (tail1 (Q 11)) (tail0 (Q 11)) at h10
  rw [hx10] at h10
  dsimp only [TwoTailStep] at h10
  rcases h10 with ⟨_,_,_,hw10bound,hc10,_,_,_,hX11,hz11⟩
  have ha10bound : thirdOutlet Q 10≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hz10carry : (tail1 (Q 10)+1)/10=b := by omega
  change tail1 (Q 11)=(tail1 (Q 10)+thirdOutlet Q 10)%10+
    (tail2 (Q 10)+(tail1 (Q 10)+1)/10)%10 at hz11
  rw [hz10carry,hz10] at hz11
  change tail1 (Q 11)=(5+9*b+(tail2 (Q 10)+thirdInlet Q 10)/10)%10+
    (tail2 (Q 10)+b)%10 at hz11
  have hx11 : tail0 (Q 11)=10 := by
    have he := hX11 rfl
    change tail0 (Q 11)=(14+(tail1 (Q 10)+thirdOutlet Q 10)/10)%10+
      (tail1 (Q 10)+1)%10 at he
    rw [hz10] at he
    rcases hbvalues with hzero|hone
    · rw [hzero] at he
      change tail0 (Q 11)=(14+(5+thirdOutlet Q 10)/10)%10+6 at he
      have hq : (5+thirdOutlet Q 10)/10=0 := by omega
      rw [hq] at he
      exact he
    · rw [hone] at he
      change tail0 (Q 11)=(14+(14+thirdOutlet Q 10)/10)%10+5 at he
      have hq : (14+thirdOutlet Q 10)/10=1 := by omega
      rw [hq] at he
      exact he
  have h11 := returning_left_two_tail 0 Q h (by omega) 11 (by decide)
  change TwoTailStep false false 10 (tail1 (Q 11)) (tail0 (Q 11))
    (tail2 (Q 11)) (thirdInlet Q 11) (tail1 (Q 12)) (tail0 (Q 12)) at h11
  rw [hx11] at h11
  dsimp only [TwoTailStep] at h11
  rcases h11 with ⟨_,hz11bound,_,hw11,hc11,_,_,_,hX12,hz12⟩
  have ha11bound : thirdOutlet Q 11≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hdom12 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨12,by decide⟩ : Fin 228)
  change tail0 (Q 12)∈UniformCapLeftTailDomains.admissibleLast 0 12 at hdom12
  have hD12 : UniformCapLeftTailDomains.admissibleLast 0 12=[2,11] := by
    decide +kernel
  rw [hD12] at hdom12
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdom12
  have hx12 := hX12 rfl
  change tail0 (Q 12)=(10+(tail1 (Q 11)+thirdOutlet Q 11)/10)%10+1 at hx12
  have h11out : (tail1 (Q 11)+thirdOutlet Q 11)/10=1 := by omega
  rw [h11out] at hx12
  change tail0 (Q 12)=2 at hx12
  change tail1 (Q 12)=(tail1 (Q 11)+thirdOutlet Q 11)%10+
    (tail1 (Q 11)+1)%10 at hz12
  have h12 := returning_left_two_tail 0 Q h (by omega) 12 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 12)) (tail0 (Q 12))
    (tail2 (Q 12)) (thirdInlet Q 12) (tail1 (Q 13)) (tail0 (Q 13)) at h12
  rw [hx12] at h12
  dsimp only [TwoTailStep] at h12
  rcases h12 with ⟨_,_,_,hw12,hc12,_,_,_,hX13,_⟩
  have ha12bound : thirdOutlet Q 12≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hx13 := hX13 rfl
  change tail0 (Q 13)=(2+(tail1 (Q 12)+thirdOutlet Q 12)/10)%10+
    tail1 (Q 12)%10 at hx13
  have hdom13 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨13,by decide⟩ : Fin 228)
  change tail0 (Q 13)∈UniformCapLeftTailDomains.admissibleLast 0 13 at hdom13
  have hD13 : UniformCapLeftTailDomains.admissibleLast 0 13=[4,8] := by
    decide +kernel
  rw [hD13] at hdom13
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdom13
  exact phase9_sixteen_pairs_numeric b (tail2 (Q 9)) (thirdInlet Q 9)
    (thirdInlet Q 10) (thirdOutlet Q 11) (thirdOutlet Q 12)
    (tail2 (Q 10)) (tail1 (Q 11)) (tail1 (Q 12)) (tail0 (Q 13))
    hb hw9 hc9 hc10 ha11bound ha12bound ha9 hw10 hz11 h11out hz12 hx13 hdom13

theorem checked_phase9_sixteen_pairs
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (hw : 5≤(rowFn rows 0).length) (b : Nat) (hb : b≤1)
    (hz9 : tail1 (rowFn rows 9)=12+4*b) (hx9 : tail0 (rowFn rows 9)=16)
    (ha9 : thirdOutlet (rowFn rows) 9=b) :
    PhaseNineSixteenPairs b (tail2 (rowFn rows 9)) (thirdInlet (rowFn rows) 9)
      (thirdInlet (rowFn rows) 10) (thirdOutlet (rowFn rows) 11) :=
  returning_phase9_sixteen_pairs (rowFn rows) (returning_left_of_checked 0 rows h)
    hw b hb hz9 hx9 ha9

#print axioms phase9_sixteen_low_four_scalar_counterexample
#print axioms returning_phase9_sixteen_pairs
#print axioms checked_phase9_sixteen_pairs
end UniformCapLeftTailDynamics
