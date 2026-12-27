
theorem growing_two_zero_middle_exclusions
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hTwo : a v=2) (hZero : a (v+2)=0) :
    a (v+1)≠8 ∧ a (v+1)≠17 := by
  have hZeroNext : nextColumns f F (v+2)=0 :=
    (hfa (v+2) hRoom).trans hZero
  have hRoomF : v+2<F+1 := by omega
  have hZeroDigits := next_zero_overflow f F (v+2) hf.1 hfg hRoomF hZeroNext
  have hv : v<F := by omega
  have hp : v+1<F := by omega
  have hvA : v<A := by omega
  have hpA : v+1<A := by omega
  have hBackZero := hZeroDigits.2.2.2
  change backOutput f F (v+1)=0 at hBackZero

  have hEmitV := folded_emission_overflow f F v hv hfg
  change nextColumns f F v=output f v+extended f F (F-v) at hEmitV
  rw [hfa v hvA,hTwo] at hEmitV
  have hOutputSmall : output f v≤2 := by omega
  have hLowV := column_equation f v
  have hBackV := back_column_equation f F v hf.2.2.2.1 hv
  have hNearBalance :
      backOutput f F v+10*backCarry f F v+carry f v=
        output f v+10*carry f (v+1)+backCarry f F (v+1) := by
    omega
  have hNear := backward_output_near_small
    (output f v) (backOutput f F v) (carry f v) (carry f (v+1))
    (backCarry f F v) (backCarry f F (v+1)) hOutputSmall
    (output_bounded f (F-1-v))
    (carry_bounded f F hf.2.2.1 v (Nat.le_of_lt hv))
    (backCarry_bounded f F (v+1) hf.2.2.1) hNearBalance

  have hLowP := column_equation f (v+1)
  have hBackP := back_column_equation f F (v+1) hf.2.2.2.1 hp
  rw [hBackZero] at hBackP
  have hZeroBalance :
      output f (v+1)+10*carry f ((v+1)+1)+backCarry f F ((v+1)+1)=
        10*backCarry f F (v+1)+carry f (v+1) := by
    omega
  have hFirst := zero_backward_output_cases
    (output f (v+1)) (carry f (v+1)) (carry f ((v+1)+1))
    (backCarry f F (v+1)) (backCarry f F ((v+1)+1))
    (output_bounded f (v+1))
    (carry_bounded f F hf.2.2.1 (v+1) (Nat.le_of_lt hp))
    (backCarry_bounded f F ((v+1)+1) hf.2.2.1) hZeroBalance

  have hMirror : F-(v+1)<F := by omega
  have hIndex : F-(v+1)=F-1-v := by omega
  have hDelayed : extended f F (F-(v+1))=backOutput f F v := by
    rw [extended,if_pos hMirror]
    change output f (F-(v+1))=output f (F-1-v)
    rw [hIndex]
  have hEmitP := folded_emission_overflow f F (v+1) hp hfg
  change nextColumns f F (v+1)=
    output f (v+1)+extended f F (F-(v+1)) at hEmitP
  rw [hfa (v+1) hpA,hDelayed] at hEmitP
  exact middle_output_exclusions
    (output f (v+1)) (backOutput f F v) (a (v+1)) hFirst hNear hEmitP

theorem growing_base_two_zero_requires_back_one
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A)
    (hCurrent : a v=2+9*carry a (A-v))
    (hMiddle : a (v+1)=8+9*carry a (A-(v+1)))
    (hZero : a (v+2)=0) :
    carry a (A-v)=1 ∧ a v=11 := by
  have hBackBound : carry a (A-v)≤1 :=
    carry_bounded a A ha.2.2.1 (A-v) (Nat.sub_le A v)
  have hMiddleBound : carry a (A-(v+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(v+1)) (Nat.sub_le A (v+1))
  by_cases hBackZero : carry a (A-v)=0
  · have hTwo : a v=2 := by omega
    have hForbidden := growing_two_zero_middle_exclusions
      f a F A v hf hAF hfg hfa hRoom hTwo hZero
    have hMiddleCases : a (v+1)=8 ∨ a (v+1)=17 := by omega
    rcases hMiddleCases with hEight | hSeventeen
    · exact False.elim (hForbidden.1 hEight)
    · exact False.elim (hForbidden.2 hSeventeen)
  · have hBackOne : carry a (A-v)=1 := by omega
    refine ⟨hBackOne,?_⟩
    rw [hBackOne] at hCurrent
    exact hCurrent
