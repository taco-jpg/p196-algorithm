import P196.NeutralNineCap.EightBulkClosingPairArithmetic

/-! Scalar consequences of the same seven opening windows for the
original [s,17,12,1,4] branch. Every carry is supplied by the physical
adapter; this file constructs no independent carry stream. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveOpeningArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem first_options (s c0 c1 F : Nat)
    (hs : 2≤s ∧ s≤18) (hc0 : c0≤1)
    (hF : F=7+(s+c0)/10+(s+1)%10)
    (hq : (F+c1)/10=0) : s=9 ∨ s=10 := by omega

private theorem nine_first (c0 F : Nat) (hc0 : c0≤1)
    (hF : F=7+(9+c0)/10+(9+1)%10) : F=7+c0 := by omega

private theorem nine_second (c0 c1 F G : Nat) (hc0 : c0≤1) (hc1 : c1≤1)
    (hF : F=7+c0) (hG : G=(F+c1)%10+(F+1)%10) : 15≤G ∧ G≤18 := by
  have hm : (F+c1)%10=F+c1 := Nat.mod_eq_of_lt (by omega)
  have hm' : (F+1)%10=F+1 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem nine_third (G c2 J : Nat) (hG : 15≤G ∧ G≤18) (hc2 : c2≤1)
    (hJ : J=2+(G+c2)/10+G%10) : 8≤J ∧ J≤11 := by
  have hq : (G+c2)/10=1 := by omega
  have hm : G%10=G-10 := by omega
  omega

private theorem third_prefix_lower (J c3 : Nat) (hc3 : c3≤1)
    (hq : (J+c3)/10=1) : 9≤J := by omega

private theorem middle_at_most_four (J c3 K : Nat)
    (hJ : 9≤J ∧ J≤11) (hc3 : c3≤1)
    (hq : (J+c3)/10=1)
    (hK : K=(J+c3)%10+(J+1)%10) : K≤4 := by omega

private theorem small_middle_impossible (K c4 c5 c6 W T g : Nat)
    (hK : K≤4) (hc4 : c4≤1) (hc5 : c5≤1) (hc6 : c6≤1)
    (hW : W=5+(K+c4)/10+K%10) (hq5 : (W+c5)/10=1)
    (hT : T=(W+c5)%10+W%10)
    (hg : g=3+(T+c6)/10+(T+1)%10)
    (hgopts : g=0 ∨ g=2 ∨ g=5 ∨ g=7) : False := by
  have hq4 : (K+c4)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm4 : K%10=K := Nat.mod_eq_of_lt (by omega)
  have hW' : W=5+K := by omega
  have hforced : W=9 ∧ c5=1 := by omega
  have hT9 : T=9 := by
    simpa only [hforced.1,hforced.2,Nat.reduceAdd,Nat.reduceMod] using hT
  have hq6 : (T+c6)/10=c6 := by omega
  have hm6 : (T+1)%10=0 := by omega
  have hg' : g=3+c6 := by omega
  rcases hgopts with hg0|hg2|hg5|hg7 <;> omega

private theorem ten_second (c0 c1 F G : Nat) (hc0 : c0≤1)
    (hF : F=7+(10+c0)/10+(10+1)%10)
    (hq1 : (F+c1)/10=0)
    (hG : G=(F+c1)%10+(F+1)%10) : G=9 := by
  have hq0 : (10+c0)/10=1 := by omega
  have hF9 : F=9 := by omega
  have hc10 : c1=0 := by omega
  simpa only [hF9,hc10,Nat.reduceAdd,Nat.reduceMod] using hG

private theorem ten_final_carry (c3 c4 c5 c6 K W T g : Nat)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1) (hc6 : c6≤1)
    (hK : K=(12+c3)%10+(12+1)%10)
    (hW : W=5+(K+c4)/10+K%10)
    (hT : T=(W+c5)%10+W%10)
    (hg : g=3+(T+c6)/10+(T+1)%10)
    (hgopts : g=0 ∨ g=2 ∨ g=5 ∨ g=7) : c5=1 := by
  have hm3 : (12+c3)%10=2+c3 := by omega
  have hK' : K=5+c3 := by omega
  have hq4 : (K+c4)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm4 : K%10=K := Nat.mod_eq_of_lt (by omega)
  have hW' : W=10+c3 := by omega
  have hm5 : (W+c5)%10=c3+c5 := by omega
  have hm5' : W%10=c3 := by omega
  have hT' : T=2*c3+c5 := by omega
  have hq6 : (T+c6)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm6 : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
  have hg' : g=4+2*c3+c5 := by omega
  rcases hgopts with hg0|hg2|hg5|hg7 <;> omega

private theorem binary_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

theorem opening_selection
    (s c0 c1 c2 c3 c4 c5 c6 F G J K W T g : Nat)
    (hs : 2≤s ∧ s≤18)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (hc4 : c4≤1) (hc5 : c5≤1) (hc6 : c6≤1)
    (hF : F=7+(s+c0)/10+(s+1)%10)
    (hG : G=(F+c1)%10+(F+1)%10)
    (hJ : J=2+(G+c2)/10+G%10)
    (hK : K=(J+c3)%10+(J+1)%10)
    (hW : W=5+(K+c4)/10+K%10)
    (hT : T=(W+c5)%10+W%10)
    (hg : g=3+(T+c6)/10+(T+1)%10)
    (hq1 : (F+c1)/10=0) (hq3 : (J+c3)/10=1)
    (hq5 : (W+c5)/10=1)
    (hgopts : g=0 ∨ g=2 ∨ g=5 ∨ g=7) :
    s=10 ∧ c2=1 ∧ c5=1 := by
  rcases first_options s c0 c1 F hs hc0 hF hq1 with hs9|hs10
  · have hF9 := nine_first c0 F hc0 (by simpa only [hs9] using hF)
    have hGb := nine_second c0 c1 F G hc0 hc1 hF9 hG
    have hJb := nine_third G c2 J hGb hc2 hJ
    have hJlo := third_prefix_lower J c3 hc3 hq3
    have hK4 := middle_at_most_four J c3 K ⟨hJlo,hJb.2⟩ hc3 hq3 hK
    exact False.elim (small_middle_impossible K c4 c5 c6 W T g
      hK4 hc4 hc5 hc6 hW hq5 hT hg hgopts)
  · have hG9 := ten_second c0 c1 F G hc0
      (by simpa only [hs10] using hF) hq1 hG
    rcases binary_options c2 hc2 with hc20|hc21
    · have hJ11 : J=11 := by
        simpa only [hG9,hc20,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hJ
      have hK4 := middle_at_most_four 11 c3 K (by decide) hc3
        (by simpa only [hJ11] using hq3) (by simpa only [hJ11] using hK)
      exact False.elim (small_middle_impossible K c4 c5 c6 W T g
        hK4 hc4 hc5 hc6 hW hq5 hT hg hgopts)
    · have hJ12 : J=12 := by
        simpa only [hG9,hc21,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hJ
      have hc51 := ten_final_carry c3 c4 c5 c6 K W T g hc3 hc4 hc5 hc6
        (by simpa only [hJ12] using hK) hW hT hg hgopts
      exact ⟨hs10,hc21,hc51⟩

#print axioms opening_selection
end NeutralNineCap.EightBulkSeventeenTwelveOpeningArithmetic
