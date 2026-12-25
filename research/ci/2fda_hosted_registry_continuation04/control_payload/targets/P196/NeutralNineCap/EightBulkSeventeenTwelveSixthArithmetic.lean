import P196.NeutralNineCap.EightBulkClosingPairArithmetic

/-! Source-only scalar consequences for the original sixth coefficient
before [10,17,12,1,4]. Every carry and image equation is supplied by the
separate physical adapter; no independent carry stream is asserted. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveSixthArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem closing_ten_middle (D n : Nat) (hn : n≤1)
    (hreset : (D+n)/10=0)
    (hten : 10=(D+n)%10+D%10) : D=5 ∧ n=0 := by
  have hsmall : D+n<10 := by omega
  have hm : (D+n)%10=D+n := Nat.mod_eq_of_lt hsmall
  have hD : D%10=D := Nat.mod_eq_of_lt (by omega)
  omega

theorem closing_fifth_options (a z l : Nat)
    (ha : a=2 ∨ a=11) (hz : z≤18) (hl : l≤1)
    (he : 5=(a+(z+l)/10)%10+(z+a/10)%10) : z=3 ∨ z=12 := by
  have hq : (z+l)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hm : (2+(z+l)/10)%10=2+(z+l)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hm] at he
    by_cases hsmall : z<10
    · have hzm : z%10=z := Nat.mod_eq_of_lt hsmall
      have hz3 : z≤3 := by omega
      have hq0 : (z+l)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hq1 : (z+l)/10=1 := by omega
      have hzm : z%10=z-10 := by omega
      exact Or.inr (by omega)
  · have hm : (11+(z+l)/10)%10=1+(z+l)/10 := by omega
    simp only [Nat.reduceDiv,hm] at he
    by_cases hz9 : z=9
    · have hzm : (z+1)%10=0 := by omega
      omega
    · by_cases hsmall : z<9
      · have hq0 : (z+l)/10=0 := Nat.div_eq_of_lt (by omega)
        have hzm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
        exact Or.inl (by omega)
      · have hq1 : (z+l)/10=1 := by omega
        have hzm : (z+1)%10=z-9 := by omega
        exact Or.inr (by omega)

theorem closing_sixth_lower (z x l T m v : Nat)
    (hz : z=3 ∨ z=12) (hx : x≤18) (hl : l≤1)
    (hT : T=(z+(x+l)/10)%10+(x+z/10)%10)
    (hreset : (T+m)/10=0)
    (hv : v=(T+m)%10+T%10) : 2≤T ∧ 4≤v := by
  have hq : (x+l)/10≤1 := by omega
  have hT2 : 2≤T := by
    rcases hz with hz|hz
    · have hm : (3+(x+l)/10)%10=3+(x+l)/10 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hz,hm] at hT
      omega
    · have hm : (12+(x+l)/10)%10=2+(x+l)/10 := by omega
      rw [hz,hm] at hT
      omega
  have hsmall : T+m<10 := by omega
  have hm : (T+m)%10=T+m := Nat.mod_eq_of_lt hsmall
  have htm : T%10=T := Nat.mod_eq_of_lt (by omega)
  exact ⟨hT2,by omega⟩

private theorem opening_first_options (v c0 c1 c2 D E : Nat)
    (hv : v≤18) (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hD : D=(v+c0)/10+(v+1)%10)
    (hE : E=(D+c1)%10+(D+1)%10)
    (hreset : (D+c1)/10=0) (hcarry : (E+c2)/10=1) :
    (3≤v ∧ v≤8) ∨ (12≤v ∧ v≤17) := by
  have hDsmall : D+c1<10 := by omega
  have hD9 : D≤9 := by omega
  have hD4 : 4≤D := by
    apply Classical.byContradiction
    intro hn
    have hD3 : D≤3 := by omega
    have hm : (D+c1)%10=D+c1 := Nat.mod_eq_of_lt (by omega)
    have hm' : (D+1)%10=D+1 := Nat.mod_eq_of_lt (by omega)
    have hE8 : E≤8 := by omega
    have hz : (E+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  by_cases hlow : v<9
  · have hq0 : (v+c0)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · by_cases hv9 : v=9
    · have hq : (v+c0)/10≤1 := by omega
      have hm : (v+1)%10=0 := by omega
      omega
    · have hq1 : (v+c0)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      exact Or.inr (by omega)

private theorem middle_reset_and_bounds (F c3 c4 c5 G b H : Nat)
    (hF : F≤9) (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1) (hG18 : G≤18)
    (hb : b=(F+c3)/10)
    (hG : G=(F+c3)%10+(F+1)%10)
    (hH : H=5+b+(G+c4)/10+G%10)
    (hcarry : (H+c5)/10=1) : b=0 ∧ 9≤H ∧ H≤15 := by
  have hb1 : b≤1 := by omega
  have hb0 : b=0 := by
    apply Classical.byContradiction
    intro hn
    have hbhigh : b=1 := by omega
    have hF9 : F=9 := by omega
    have hc31 : c3=1 := by omega
    have hG0 : G=0 := by
      simpa only [hF9,hc31,Nat.reduceAdd,Nat.reduceMod] using hG
    have hq0 : (G+c4)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : G%10=0 := by simp only [hG0,Nat.zero_mod]
    have hH6 : H=6 := by omega
    have hz : (H+c5)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  have hq : (G+c4)/10≤1 := by omega
  have hm : G%10<10 := Nat.mod_lt G (by decide)
  exact ⟨hb0,by omega,by omega⟩

/-- Selection using the same original opening prefixes. The reset before
the first phase3 coefficient12 is forced; its phase5 predecessor stays
between9 and15 with the supplied actual outgoing carry1. -/
theorem opening_sixth_selection
    (v c0 c1 c2 c3 c4 c5 D E F G b H : Nat)
    (hv : v≤18)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1) (hG18 : G≤18)
    (hD : D=(v+c0)/10+(v+1)%10)
    (hE : E=(D+c1)%10+(D+1)%10)
    (hF : F=E%10)
    (hb : b=(F+c3)/10)
    (hG : G=(F+c3)%10+(F+1)%10)
    (hH : H=5+b+(G+c4)/10+G%10)
    (hreset : (D+c1)/10=0)
    (hcarry2 : (E+c2)/10=1)
    (hcarry5 : (H+c5)/10=1) :
    ((3≤v ∧ v≤8) ∨ (12≤v ∧ v≤17)) ∧ b=0 ∧ 9≤H ∧ H≤15 := by
  have hvo := opening_first_options v c0 c1 c2 D E hv hc0 hc1 hc2
    hD hE hreset hcarry2
  have hF9 : F≤9 := by
    have hm := Nat.mod_lt E (by decide : 0<10)
    omega
  have hm := middle_reset_and_bounds F c3 c4 c5 G b H
    hF9 hc3 hc4 hc5 hG18 hb hG hH hcarry5
  exact ⟨hvo,hm⟩

#print axioms closing_ten_middle
#print axioms closing_fifth_options
#print axioms closing_sixth_lower
#print axioms opening_sixth_selection
end NeutralNineCap.EightBulkSeventeenTwelveSixthArithmetic
