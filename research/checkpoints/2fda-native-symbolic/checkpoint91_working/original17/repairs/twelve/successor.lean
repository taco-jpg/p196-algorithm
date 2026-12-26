import P196.NeutralNineCap.EightBulkTwelveOneArithmetic

/-! A stronger original-third12 opening certificate. The scalar profile
keeps the terminal alternatives from the actual phase6 row correlated. -/
namespace NeutralNineCap.EightBulkTwelveOneTerminalProfile
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Profile (x L U V A c1 c3 c5 : Nat) : Prop :=
  (x=16 ∧ L=10 ∧ U=10 ∧ V=0 ∧ A=2 ∧ c1=0 ∧ c3=1 ∧ c5=0) ∨
  (x=17 ∧ L=11 ∧ U=12 ∧ V=0 ∧ A=6 ∧ c1=0 ∧ c3=1 ∧ c5=1) ∨
  (x=18 ∧ L=12 ∧ U=15 ∧ V=0 ∧ A=2 ∧ c1=1 ∧ c3=0 ∧ c5=0)

private theorem binary (c : Nat) (h : c≤1) : c=0 ∨ c=1 := by omega
private theorem high_div (a c : Nat) (ha : 10≤a) (hb : a≤18) (hc : c≤1) :
    (a+c)/10=1 := by omega
private theorem high_mod (a c : Nat) (ha : 10≤a) (hb : a≤18) (hc : c≤1) :
    (a+c)%10=a+c-10 := by omega
private theorem low_div (a c : Nat) (ha : a≤8) (hc : c≤1) :
    (a+c)/10=0 := by omega

private theorem terminal_source_options (A c : Nat) (hc : c≤1)
    (hb : (A+c)/10=0)
    (ht : (A+c)%10+A%10=4 ∨ (A+c)%10+A%10=13) :
    (A=2 ∧ c=0) ∨ (A=6 ∧ c=1) := by omega

private theorem carry_for_two (A c : Nat)
    (h : (A=2 ∧ c=0) ∨ (A=6 ∧ c=1)) (hA : A=2) : c=0 := by omega
private theorem carry_for_six (A c : Nat)
    (h : (A=2 ∧ c=0) ∨ (A=6 ∧ c=1)) (hA : A=6) : c=1 := by omega

private theorem high_double (u c K : Nat)
    (hu : 10≤u) (hv : u≤15) (hc : c≤1)
    (hK : K=(u+c)%10+u%10) : K=2*(u-10)+c := by omega

private theorem core_0 (c3 c4 A : Nat) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=(1+((0+c3)+c4)/10)%10+(0+c3)%10)
    (hopt : A=2 ∨ A=6) : c3=1 ∧ A=2 := by omega

private theorem core_2 (c3 c4 A : Nat) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=(1+((2+c3)+c4)/10)%10+(2+c3)%10)
    (hopt : A=2 ∨ A=6) : False := by
  rcases binary c3 hc3 with rfl|rfl <;>
    rcases binary c4 hc4 with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hA <;> omega

private theorem core_4 (c3 c4 A : Nat) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=(1+((4+c3)+c4)/10)%10+(4+c3)%10)
    (hopt : A=2 ∨ A=6) : c3=1 ∧ A=6 := by
  rcases binary c3 hc3 with rfl|rfl <;>
    rcases binary c4 hc4 with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hA <;> omega

private theorem core_6 (c3 c4 A : Nat) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=(1+((6+c3)+c4)/10)%10+(6+c3)%10)
    (hopt : A=2 ∨ A=6) : False := by
  rcases binary c3 hc3 with rfl|rfl <;>
    rcases binary c4 hc4 with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hA <;> omega

private theorem core_8 (c3 c4 A : Nat) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=(1+((8+c3)+c4)/10)%10+(8+c3)%10)
    (hopt : A=2 ∨ A=6) : False := by
  rcases binary c3 hc3 with rfl|rfl <;>
    rcases binary c4 hc4 with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hA <;> omega

private theorem core_10 (c3 c4 A : Nat) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=(1+((10+c3)+c4)/10)%10+(10+c3)%10)
    (hopt : A=2 ∨ A=6) : c3=0 ∧ A=2 := by
  rcases binary c3 hc3 with rfl|rfl <;>
    rcases binary c4 hc4 with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hA <;> omega

/-- The actual phase6 terminal alternatives sharpen all three surviving
third12 branches to specific correlated prefix-carry profiles. -/
theorem terminal_profile
    (x c0 L c1 z c2 U V c3 K H c4 A c5 : Nat)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1)
    (hx : x=16 ∨ x=17 ∨ x=18)
    (hL : L=2+(x+c0)/10+(x+1)%10)
    (hz : z=(L+c1)%10+L%10)
    (hU : U=(8+(L+c1)/10+(z+c2)/10)%10+
      (z+(9+(L+c1)/10)/10)%10)
    (hV : V=(10+(8+(L+c1)/10+(z+c2)/10)/10)%10+
      (9+(L+c1)/10)%10)
    (hK : K=(U+c3)%10+(U+V/10)%10)
    (hH : H=(V+(U+c3)/10)%10+V%10)
    (hA : A=(H+(K+c4)/10)%10+(K+H/10)%10)
    (hb5 : (A+c5)/10=0)
    (ht : (A+c5)%10+A%10=4 ∨ (A+c5)%10+A%10=13) :
    Profile x L U V A c1 c3 c5 := by
  have hAo := terminal_source_options A c5 hc5 hb5 ht
  have hAp : A=2 ∨ A=6 :=
    hAo.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  rcases hx with h16|h17|h18
  · subst x
    have hd0 : (16+c0)/10=1 := high_div 16 c0 (by decide) (by decide) hc0
    have hLv : L=10 := by
      simpa only [hd0,Nat.reduceAdd,Nat.reduceMod] using hL
    clear hL
    subst L
    rcases binary c1 hc1 with hc10|hc11
    · subst c1
      have hzv : z=0 := by
        exact hz
      clear hz
      subst z
      have hd2 : (0+c2)/10=0 := low_div 0 c2 (by decide) hc2
      have hUv : U=10 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hU
      have hVv : V=0 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hV
      clear hU
      subst U
      clear hV
      subst V
      have hd3 : (10+c3)/10=1 := high_div 10 c3 (by decide) (by decide) hc3
      have hH1 : H=1 := by
        simpa only [hd3,Nat.zero_add,Nat.zero_mod,Nat.reduceMod,Nat.add_zero] using hH
      have hKd : K=0+c3 := by
        have hh := high_double 10 c3 K (by decide) (by decide) hc3
          hK
        exact hh
      have hAe : A=(1+((0+c3)+c4)/10)%10+(0+c3)%10 := by
        simpa only [hH1,hKd,Nat.reduceDiv,Nat.add_zero] using hA
      obtain ⟨hc3v,hAv⟩ := core_0 c3 c4 A hc3 hc4 hAe hAp
      have hc5v : c5=0 := carry_for_two A c5 hAo hAv
      simp [Profile,hc3v,hAv,hc5v]
    · subst c1
      have hzv : z=1 := by
        exact hz
      clear hz
      subst z
      have hd2 : (1+c2)/10=0 := low_div 1 c2 (by decide) hc2
      have hUv : U=11 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hU
      have hVv : V=0 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hV
      clear hU
      subst U
      clear hV
      subst V
      have hd3 : (11+c3)/10=1 := high_div 11 c3 (by decide) (by decide) hc3
      have hH1 : H=1 := by
        simpa only [hd3,Nat.zero_add,Nat.zero_mod,Nat.reduceMod,Nat.add_zero] using hH
      have hKd : K=2+c3 := by
        have hh := high_double 11 c3 K (by decide) (by decide) hc3
          hK
        exact hh
      have hAe : A=(1+((2+c3)+c4)/10)%10+(2+c3)%10 := by
        simpa only [hH1,hKd,Nat.reduceDiv,Nat.add_zero] using hA
      exact False.elim (core_2 c3 c4 A hc3 hc4 hAe hAp)
  · subst x
    have hd0 : (17+c0)/10=1 := high_div 17 c0 (by decide) (by decide) hc0
    have hLv : L=11 := by
      simpa only [hd0,Nat.reduceAdd,Nat.reduceMod] using hL
    clear hL
    subst L
    rcases binary c1 hc1 with hc10|hc11
    · subst c1
      have hzv : z=2 := by
        exact hz
      clear hz
      subst z
      have hd2 : (2+c2)/10=0 := low_div 2 c2 (by decide) hc2
      have hUv : U=12 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hU
      have hVv : V=0 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hV
      clear hU
      subst U
      clear hV
      subst V
      have hd3 : (12+c3)/10=1 := high_div 12 c3 (by decide) (by decide) hc3
      have hH1 : H=1 := by
        simpa only [hd3,Nat.zero_add,Nat.zero_mod,Nat.reduceMod,Nat.add_zero] using hH
      have hKd : K=4+c3 := by
        have hh := high_double 12 c3 K (by decide) (by decide) hc3
          hK
        exact hh
      have hAe : A=(1+((4+c3)+c4)/10)%10+(4+c3)%10 := by
        simpa only [hH1,hKd,Nat.reduceDiv,Nat.add_zero] using hA
      obtain ⟨hc3v,hAv⟩ := core_4 c3 c4 A hc3 hc4 hAe hAp
      have hc5v : c5=1 := carry_for_six A c5 hAo hAv
      simp [Profile,hc3v,hAv,hc5v]
    · subst c1
      have hzv : z=3 := by
        exact hz
      clear hz
      subst z
      have hd2 : (3+c2)/10=0 := low_div 3 c2 (by decide) hc2
      have hUv : U=13 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hU
      have hVv : V=0 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hV
      clear hU
      subst U
      clear hV
      subst V
      have hd3 : (13+c3)/10=1 := high_div 13 c3 (by decide) (by decide) hc3
      have hH1 : H=1 := by
        simpa only [hd3,Nat.zero_add,Nat.zero_mod,Nat.reduceMod,Nat.add_zero] using hH
      have hKd : K=6+c3 := by
        have hh := high_double 13 c3 K (by decide) (by decide) hc3
          hK
        exact hh
      have hAe : A=(1+((6+c3)+c4)/10)%10+(6+c3)%10 := by
        simpa only [hH1,hKd,Nat.reduceDiv,Nat.add_zero] using hA
      exact False.elim (core_6 c3 c4 A hc3 hc4 hAe hAp)
  · subst x
    have hd0 : (18+c0)/10=1 := high_div 18 c0 (by decide) (by decide) hc0
    have hLv : L=12 := by
      simpa only [hd0,Nat.reduceAdd,Nat.reduceMod] using hL
    clear hL
    subst L
    rcases binary c1 hc1 with hc10|hc11
    · subst c1
      have hzv : z=4 := by
        exact hz
      clear hz
      subst z
      have hd2 : (4+c2)/10=0 := low_div 4 c2 (by decide) hc2
      have hUv : U=14 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hU
      have hVv : V=0 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hV
      clear hU
      subst U
      clear hV
      subst V
      have hd3 : (14+c3)/10=1 := high_div 14 c3 (by decide) (by decide) hc3
      have hH1 : H=1 := by
        simpa only [hd3,Nat.zero_add,Nat.zero_mod,Nat.reduceMod,Nat.add_zero] using hH
      have hKd : K=8+c3 := by
        have hh := high_double 14 c3 K (by decide) (by decide) hc3
          hK
        exact hh
      have hAe : A=(1+((8+c3)+c4)/10)%10+(8+c3)%10 := by
        simpa only [hH1,hKd,Nat.reduceDiv,Nat.add_zero] using hA
      exact False.elim (core_8 c3 c4 A hc3 hc4 hAe hAp)
    · subst c1
      have hzv : z=5 := by
        exact hz
      clear hz
      subst z
      have hd2 : (5+c2)/10=0 := low_div 5 c2 (by decide) hc2
      have hUv : U=15 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hU
      have hVv : V=0 := by
        simpa only [hd2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hV
      clear hU
      subst U
      clear hV
      subst V
      have hd3 : (15+c3)/10=1 := high_div 15 c3 (by decide) (by decide) hc3
      have hH1 : H=1 := by
        simpa only [hd3,Nat.zero_add,Nat.zero_mod,Nat.reduceMod,Nat.add_zero] using hH
      have hKd : K=10+c3 := by
        have hh := high_double 15 c3 K (by decide) (by decide) hc3
          hK
        exact hh
      have hAe : A=(1+((10+c3)+c4)/10)%10+(10+c3)%10 := by
        simpa only [hH1,hKd,Nat.reduceDiv,Nat.add_zero] using hA
      obtain ⟨hc3v,hAv⟩ := core_10 c3 c4 A hc3 hc4 hAe hAp
      have hc5v : c5=0 := carry_for_two A c5 hAo hAv
      simp [Profile,hc3v,hAv,hc5v]

#print axioms terminal_profile
end NeutralNineCap.EightBulkTwelveOneTerminalProfile
