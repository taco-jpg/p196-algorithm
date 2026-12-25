import P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges

/-! Correlated ports in the actual phase-six small-third, second-two family.
The only finite implication has 48 scalar controls; no words or returns are
enumerated. Every physical parameter comes from the original same Q. -/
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

private theorem small_two_ports_finite :
    ∀ (u : Fin 3) (a c b d : Fin 2),
      let w8 := 4+2*u.val+a.val
      let z9 := 8+(w8+c.val)/10+w8
      let z10 := (z9+b.val)%10+(z9+1)%10
      let x11 := (14+(z10+d.val)/10)%10+(z10+1)%10
      (x11=10 ∨ x11=15) →
      (u.val=0 ∧ a.val=0 ∧ b.val=0) ∨
      (u.val=2 ∧ a.val=0 ∧ b.val=1) := by
  decide +kernel

private theorem small_two_ports
    (u a c b d z9 z10 x11 : Nat)
    (hu : u≤2) (ha : a≤1) (hc : c≤1) (hb : b≤1) (hd : d≤1)
    (hz9 : z9=8+(4+2*u+a+c)/10+(4+2*u+a))
    (hz10 : z10=(z9+b)%10+(z9+1)%10)
    (hx11 : x11=(14+(z10+d)/10)%10+(z10+1)%10)
    (hdom : x11=10 ∨ x11=15) :
    (u=0 ∧ a=0 ∧ b=0) ∨ (u=2 ∧ a=0 ∧ b=1) := by
  subst z9
  subst z10
  subst x11
  exact small_two_ports_finite ⟨u,by omega⟩ ⟨a,by omega⟩
    ⟨c,by omega⟩ ⟨b,by omega⟩ ⟨d,by omega⟩ hdom

theorem returning_phase6_small_two_phase9_sixteen_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hu : tail2 (Q 6)≤2)
    (hz6 : tail1 (Q 6)=2) (hx6 : tail0 (Q 6)=2) :
    ((tail2 (Q 6)=0 ∧ thirdOutlet Q 9=0 ∧
        tail1 (Q 9)=12 ∧ tail1 (Q 10)=5) ∨
      (tail2 (Q 6)=2 ∧ thirdOutlet Q 9=1 ∧
        tail1 (Q 9)=16 ∧ tail1 (Q 10)=14)) ∧
    thirdOutlet Q 7=0 ∧ thirdOutlet Q 8=0 ∧
    tail2 (Q 8)=4+2*tail2 (Q 6) ∧ tail1 (Q 8)=8 ∧
    tail0 (Q 9)=16 ∧ tail0 (Q 10)=14 ∧ tail0 (Q 11)=10 := by
  have h6 := returning_left_two_tail 0 Q h (by omega) 6 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 6)) (tail0 (Q 6))
    (tail2 (Q 6)) (thirdInlet Q 6) (tail1 (Q 7)) (tail0 (Q 7)) at h6
  rw [hz6,hx6] at h6
  dsimp only [TwoTailStep] at h6
  rcases h6 with ⟨_,_,_,_,hc6,_,_,_,hX7,hz7raw⟩
  have hout6 : (tail2 (Q 6)+thirdInlet Q 6)/10=0 := by omega
  have hx7 := hX7 rfl
  rw [hout6] at hx7 hz7raw
  change tail0 (Q 7)=4 at hx7
  change tail1 (Q 7)=2+tail2 (Q 6)%10 at hz7raw
  have humod : tail2 (Q 6)%10=tail2 (Q 6) :=
    Nat.mod_eq_of_lt (by omega)
  rw [humod] at hz7raw
  have h7 := phase7_values Q h hw (by omega)
  have hb7 : secondOutlet Q 7=0 := by
    change (tail1 (Q 7)+thirdOutlet Q 7)/10=0
    rw [hz7raw]
    have ha := h7.outlet_bound
    omega
  have hw8 : tail2 (Q 8)=4+2*tail2 (Q 6)+thirdOutlet Q 7 := by
    have he := h7.next_third
    rw [hz7raw] at he
    have ha := h7.outlet_bound
    omega
  have hz8 := h7.next_second
  rw [hx7,hb7] at hz8
  change tail1 (Q 8)=8 at hz8
  have hx8 := h7.next_last
  have h8 := phase8_values Q h hw hx8
  have hb8 : secondOutlet Q 8=0 := by
    change (tail1 (Q 8)+thirdOutlet Q 8)/10=0
    rw [hz8]
    have ha := h8.outlet_bound
    omega
  have hx9 := h8.next_last
  rw [hb8,hz8] at hx9
  change tail0 (Q 9)=16 at hx9
  have ha8eq : thirdOutlet Q 8=
      (4+2*tail2 (Q 6)+thirdOutlet Q 7+thirdInlet Q 8)/10 := by
    change (tail2 (Q 8)+thirdInlet Q 8)/10=_
    rw [hw8]
  have hz9 : tail1 (Q 9)=
      8+thirdOutlet Q 8+(4+2*tail2 (Q 6)+thirdOutlet Q 7) := by
    have he := h8.next_second
    rw [hz8,hw8] at he
    have ha7 := h7.outlet_bound
    have ha8 := h8.outlet_bound
    omega
  have hz9lower : 12≤tail1 (Q 9) := by omega
  have h9 := returning_left_two_tail 0 Q h (by omega) 9 (by decide)
  change TwoTailStep false false 16 (tail1 (Q 9)) (tail0 (Q 9))
    (tail2 (Q 9)) (thirdInlet Q 9) (tail1 (Q 10)) (tail0 (Q 10)) at h9
  rw [hx9] at h9
  dsimp only [TwoTailStep] at h9
  rcases h9 with ⟨_,hz9bound,_,hw9,hc9,_,_,_,hX10,hz10⟩
  have ha9 : thirdOutlet Q 9≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hb9 : (tail1 (Q 9)+thirdOutlet Q 9)/10=1 := by omega
  have hx10 := hX10 rfl
  change tail0 (Q 10)=(16+(tail1 (Q 9)+thirdOutlet Q 9)/10)%10+7 at hx10
  rw [hb9] at hx10
  change tail0 (Q 10)=14 at hx10
  change tail1 (Q 10)=(tail1 (Q 9)+thirdOutlet Q 9)%10+
    (tail1 (Q 9)+1)%10 at hz10
  have h10 := returning_left_two_tail 0 Q h (by omega) 10 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 10)) (tail0 (Q 10))
    (tail2 (Q 10)) (thirdInlet Q 10) (tail1 (Q 11)) (tail0 (Q 11)) at h10
  rw [hx10] at h10
  dsimp only [TwoTailStep] at h10
  rcases h10 with ⟨_,_,_,hw10,hc10,_,_,_,hX11,_⟩
  have ha10 : thirdOutlet Q 10≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hx11 := hX11 rfl
  change tail0 (Q 11)=(14+(tail1 (Q 10)+thirdOutlet Q 10)/10)%10+
    (tail1 (Q 10)+1)%10 at hx11
  have hdom := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨11,by decide⟩ : Fin 228)
  change tail0 (Q 11)∈UniformCapLeftTailDomains.admissibleLast 0 11 at hdom
  have hD : UniformCapLeftTailDomains.admissibleLast 0 11=[10,15] := by
    decide +kernel
  rw [hD] at hdom
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdom
  have hz9formula : tail1 (Q 9)=
      8+(4+2*tail2 (Q 6)+thirdOutlet Q 7+thirdInlet Q 8)/10+
      (4+2*tail2 (Q 6)+thirdOutlet Q 7) := by
    rwa [ha8eq] at hz9
  have hports := small_two_ports (tail2 (Q 6)) (thirdOutlet Q 7)
    (thirdInlet Q 8) (thirdOutlet Q 9) (thirdOutlet Q 10)
    (tail1 (Q 9)) (tail1 (Q 10)) (tail0 (Q 11))
    hu h7.outlet_bound h8.inlet_bound ha9 ha10 hz9formula hz10 hx11 hdom
  rcases hports with hzero|htwo
  · obtain ⟨hu0,ha7,ha90⟩ := hzero
    have ha80 : thirdOutlet Q 8=0 := by
      rw [hu0,ha7] at ha8eq
      have hc8 := h8.inlet_bound
      omega
    have hz912 : tail1 (Q 9)=12 := by omega
    have hz105 : tail1 (Q 10)=5 := by
      rw [hz912,ha90] at hz10
      exact hz10
    have hx1110 : tail0 (Q 11)=10 := by
      rw [hz105] at hx11
      have hq : (5+thirdOutlet Q 10)/10=0 := by omega
      rw [hq] at hx11
      exact hx11
    refine ⟨Or.inl ⟨hu0,ha90,hz912,hz105⟩,ha7,ha80,?_,hz8,hx9,hx10,hx1110⟩
    omega
  · obtain ⟨hu2,ha7,ha91⟩ := htwo
    have ha80 : thirdOutlet Q 8=0 := by
      rw [hu2,ha7] at ha8eq
      have hc8 := h8.inlet_bound
      omega
    have hz916 : tail1 (Q 9)=16 := by omega
    have hz1014 : tail1 (Q 10)=14 := by
      rw [hz916,ha91] at hz10
      exact hz10
    have hx1110 : tail0 (Q 11)=10 := by
      rw [hz1014] at hx11
      have hq : (14+thirdOutlet Q 10)/10=1 := by omega
      rw [hq] at hx11
      exact hx11
    refine ⟨Or.inr ⟨hu2,ha91,hz916,hz1014⟩,ha7,ha80,?_,hz8,hx9,hx10,hx1110⟩
    omega

theorem checked_phase6_small_two_phase9_sixteen_ports
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (hw : 5≤(rowFn rows 0).length) (hu : tail2 (rowFn rows 6)≤2)
    (hz6 : tail1 (rowFn rows 6)=2) (hx6 : tail0 (rowFn rows 6)=2) :
    ((tail2 (rowFn rows 6)=0 ∧ thirdOutlet (rowFn rows) 9=0 ∧
        tail1 (rowFn rows 9)=12 ∧ tail1 (rowFn rows 10)=5) ∨
      (tail2 (rowFn rows 6)=2 ∧ thirdOutlet (rowFn rows) 9=1 ∧
        tail1 (rowFn rows 9)=16 ∧ tail1 (rowFn rows 10)=14)) ∧
    thirdOutlet (rowFn rows) 7=0 ∧ thirdOutlet (rowFn rows) 8=0 ∧
    tail2 (rowFn rows 8)=4+2*tail2 (rowFn rows 6) ∧ tail1 (rowFn rows 8)=8 ∧
    tail0 (rowFn rows 9)=16 ∧ tail0 (rowFn rows 10)=14 ∧ tail0 (rowFn rows 11)=10 :=
  returning_phase6_small_two_phase9_sixteen_ports (rowFn rows)
    (returning_left_of_checked 0 rows h) hw hu hz6 hx6

#print axioms returning_phase6_small_two_phase9_sixteen_ports
#print axioms checked_phase6_small_two_phase9_sixteen_ports
end UniformCapLeftTailDynamics
