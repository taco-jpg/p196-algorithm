import P196.Agent104P620Witness.PrefixInverse

/-!
The selected ninth value five, with its upper reverse port, has three
correlated downstream ninth/tenth alternatives. The small arithmetic
implications are separated before the full SAME-map application.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem digit_low (a p : Nat) (ha : a≤8) (hp : p<2) :
    lowDigit a p=a+p := by
  unfold lowDigit
  exact Nat.mod_eq_of_lt (by omega)

private theorem digit_high (a p : Nat)
    (ha : 10≤a) (hb : a≤18) (hp : p<2) :
    lowDigit a p=a+p-10 := by
  unfold lowDigit
  omega

private theorem carry_low (a p : Nat) (ha : a≤8) (hp : p<2) :
    carry a p=0 := by
  unfold carry
  omega

private theorem carry_high (a p : Nat)
    (ha : 10≤a) (hb : a≤18) (hp : p<2) :
    carry a p=1 := by
  unfold carry
  omega

private theorem nine_carry (p : Nat) (hp : p<2) : carry 9 p=p := by
  unfold carry
  omega

theorem five_upper_reverse_ninth_values
    (f e gr fr : Nat) (hgr : gr<2) (hfr : fr<2)
    (hGF : f=lowDigit 3 1+lowDigit 3 gr)
    (hFE : e=lowDigit f 1+lowDigit f fr) :
    f=7+gr ∧ e=15+2*gr+fr ∧ f≤8 ∧ 15≤e ∧ e≤18 := by
  have hf : f=7+gr := by
    rw [digit_low 3 1 (by decide) (by decide),
      digit_low 3 gr (by decide) hgr] at hGF
    omega
  have hf8 : f≤8 := by omega
  rw [digit_low f 1 hf8 (by decide),digit_low f fr hf8 hfr] at hFE
  exact ⟨hf,by omega,hf8,by omega,by omega⟩

def FiveUpperDownstreamCases (c9 c10 p9 p10 pr : Nat) : Prop :=
  (c9=6 ∧ (c10=11 ∨ c10=12)) ∨
  (c9=8 ∧ c10=16) ∨
  (c9=9 ∧ c10=9 ∧ p9=9 ∧ p10=9 ∧ pr=1)

private theorem low_g_tenth
    (e a p c fn er en ar an pr pn : Nat)
    (hfn : fn<2) (hen : en<2) (han : an<2) (hpn : pn<2)
    (he : e=16+fn) (hEr : carry e en=er)
    (hEA : a=lowDigit e 1+lowDigit 16 er)
    (hAr : carry a an=ar)
    (hAP : p=lowDigit a 0+lowDigit 8 ar)
    (hPr : carry p pn=pr)
    (hPC : c=lowDigit p 1+lowDigit 16 pr) :
    c=11+fn := by
  have helo : 10≤e := by omega
  have hehi : e≤18 := by omega
  have her : er=1 := hEr.symm.trans (carry_high e en helo hehi hen)
  have ha : a=14+fn := by
    rw [her,digit_high e 1 helo hehi (by decide),
      digit_high 16 1 (by decide) (by decide) (by decide)] at hEA
    omega
  have halo : 10≤a := by omega
  have hahi : a≤18 := by omega
  have har : ar=1 := hAr.symm.trans (carry_high a an halo hahi han)
  have hp : p=13+fn := by
    rw [har,digit_high a 0 halo hahi (by decide),
      digit_low 8 1 (by decide) (by decide)] at hAP
    omega
  have hplo : 10≤p := by omega
  have hphi : p≤18 := by omega
  have hpr : pr=1 := hPr.symm.trans (carry_high p pn hplo hphi hpn)
  rw [hpr,digit_high p 1 hplo hphi (by decide),
    digit_high 16 1 (by decide) (by decide) (by decide)] at hPC
  omega

private theorem middle_g_tenth
    (a9 p9 c9 a10 p10 c10 ar9 ar an pr pn : Nat)
    (han : an<2) (hpn : pn<2)
    (ha9 : a9=9) (hAr9 : carry a9 ar=ar9)
    (hP9 : p9=lowDigit a9 0+lowDigit 8 ar9)
    (hC9 : c9=lowDigit p9 0)
    (hA10 : a10=17) (hAr : carry a10 an=ar)
    (hP10 : p10=lowDigit a10 (carry a9 0)+lowDigit a9 ar)
    (hPr : carry p10 pn=pr)
    (hC10 : c10=lowDigit p10 (carry p9 0)+lowDigit p9 pr) :
    c9=8 ∧ c10=16 := by
  have har : ar=1 := by
    rw [hA10] at hAr
    exact hAr.symm.trans (carry_high 17 an (by decide) (by decide) han)
  have har9 : ar9=1 := by
    simpa only [ha9,har,carry,Nat.reduceAdd,Nat.reduceDiv] using hAr9.symm
  have hp9 : p9=18 := by
    simpa only [ha9,har9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP9
  have hc9 : c9=8 := by
    simpa only [hp9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC9
  have hp10 : p10=7 := by
    simpa only [hA10,ha9,har,carry,lowDigit,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hP10
  have hpr : pr=0 := by
    rw [hp10] at hPr
    exact hPr.symm.trans (carry_low 7 pn (by decide) hpn)
  have hc10 : c10=16 := by
    simpa only [hp10,hp9,hpr,carry,lowDigit,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hC10
  exact ⟨hc9,hc10⟩

private theorem high_g_tenth
    (a9 p9 c9 a10 p10 c10 ar9 er en ar an pr pn : Nat)
    (hen : en<2) (harbit : ar<2) (han : an<2) (hprbit : pr<2) (hpn : pn<2)
    (ha9 : a9=10) (hAr9 : carry a9 ar=ar9)
    (hP9 : p9=lowDigit a9 0+lowDigit 8 ar9)
    (hC9 : c9=lowDigit p9 0)
    (hEr : carry 9 en=er)
    (hA10 : a10=lowDigit 9 1+lowDigit 18 er)
    (hAr : carry a10 an=ar)
    (hP10 : p10=lowDigit a10 (carry a9 0)+lowDigit a9 ar)
    (hPr : carry p10 pn=pr) (hPr9 : carry p9 pr=1)
    (hC10 : c10=lowDigit p10 (carry p9 0)+lowDigit p9 pr) :
    c9=9 ∧ c10=9 ∧ p9=9 ∧ p10=9 ∧ pr=1 := by
  have har9 : ar9=1 := by
    rw [ha9] at hAr9
    exact hAr9.symm.trans (carry_high 10 ar (by decide) (by decide) harbit)
  have hp9 : p9=9 := by
    simpa only [ha9,har9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP9
  have hc9 : c9=9 := by
    simpa only [hp9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC9
  have hpr : pr=1 := by
    rw [hp9,nine_carry pr hprbit] at hPr9
    exact hPr9
  have her : er=en := hEr.symm.trans (nine_carry en hen)
  have hercases : er=0 ∨ er=1 := by omega
  have her0 : er=0 := by
    rcases hercases with hzero | hone
    · exact hzero
    · have ha10 : a10=9 := by
        simpa only [hone,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA10
      have hten : lowDigit 10 ar=ar := by
        have h := digit_high 10 ar (by decide) (by decide) harbit
        omega
      have hp10 : p10=ar := by
        rw [ha10,ha9,hten] at hP10
        simpa only [carry,lowDigit,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          Nat.zero_add] using hP10
      have hsmall : p10≤1 := by omega
      have hprzero : pr=0 :=
        hPr.symm.trans (carry_low p10 pn (Nat.le_trans hsmall (by decide)) hpn)
      omega
  have ha10 : a10=8 := by
    simpa only [her0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA10
  have har0 : ar=0 := by
    rw [ha10] at hAr
    exact hAr.symm.trans (carry_low 8 an (by decide) han)
  have hp10 : p10=9 := by
    simpa only [ha10,ha9,har0,carry,lowDigit,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hP10
  have hc10 : c10=9 := by
    simpa only [hp10,hp9,hpr,carry,lowDigit,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hC10
  exact ⟨hc9,hc10,hp9,hp10,hpr⟩

private theorem bit_cases (p : Nat) (hp : p<2) : p=0 ∨ p=1 := by
  omega

private theorem eighteen_low_pair (p : Nat) (hp : p<2) :
    lowDigit 18 0+lowDigit 18 p=16+p := by
  rw [digit_high 18 0 (by decide) (by decide) (by decide),
    digit_high 18 p (by decide) (by decide) hp]
  omega

private theorem eleven_plus_bit (c p : Nat) (hp : p<2) (hc : c=11+p) :
    c=11 ∨ c=12 := by
  omega

theorem five_upper_reverse_downstream_cases
    (e9 a9 p9 c9 f10 e10 a10 p10 c10 gr fr fn er en ar9 ar an pr pn : Nat)
    (hgr : gr<2) (hfr : fr<2) (hfn : fn<2)
    (hen : en<2) (har : ar<2) (han : an<2)
    (hpr : pr<2) (hpn : pn<2)
    (he9 : e9=15+2*gr+fr)
    (hA9 : a9=lowDigit e9 0+lowDigit 1 1)
    (hAr9 : carry a9 ar=ar9)
    (hP9 : p9=lowDigit a9 0+lowDigit 8 ar9)
    (hC9 : c9=lowDigit p9 0)
    (hF10 : f10=lowDigit 9 0+lowDigit 9 gr)
    (hFr : carry f10 fn=fr)
    (hE10 : e10=lowDigit f10 0+lowDigit f10 fn)
    (hEr : carry e10 en=er)
    (hA10 : a10=lowDigit e10 1+lowDigit e9 er)
    (hAr : carry a10 an=ar)
    (hP10 : p10=lowDigit a10 (carry a9 0)+lowDigit a9 ar)
    (hPr : carry p10 pn=pr) (hPr9 : carry p9 pr=1)
    (hC10 : c10=lowDigit p10 (carry p9 0)+lowDigit p9 pr) :
    FiveUpperDownstreamCases c9 c10 p9 p10 pr := by
  have hgrcases := bit_cases gr hgr
  rcases hgrcases with hgr0 | hgr1
  · have hf10 : f10=18 := by
      simpa only [hgr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hF10
    have hfr1 : fr=1 := by
      rw [hf10] at hFr
      exact hFr.symm.trans (carry_high 18 fn (by decide) (by decide) hfn)
    have he9v : e9=16 := by
      simpa only [hgr0,hfr1,Nat.reduceMul,Nat.reduceAdd] using he9
    have ha9 : a9=8 := by
      simpa only [he9v,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA9
    have har9 : ar9=0 := by
      rw [ha9] at hAr9
      exact hAr9.symm.trans (carry_low 8 ar (by decide) har)
    have hp9 : p9=16 := by
      simpa only [ha9,har9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP9
    have hc9 : c9=6 := by
      simpa only [hp9,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC9
    have he10 : e10=16+fn := by
      rw [hf10] at hE10
      exact hE10.trans (eighteen_low_pair fn hfn)
    have haeq : a10=lowDigit e10 1+lowDigit 16 er := by
      simpa only [he9v] using hA10
    have hpeq : p10=lowDigit a10 0+lowDigit 8 ar := by
      simpa only [ha9,carry,Nat.reduceAdd,Nat.reduceDiv] using hP10
    have hceq : c10=lowDigit p10 1+lowDigit 16 pr := by
      simpa only [hp9,carry,Nat.reduceAdd,Nat.reduceDiv] using hC10
    have hc10 := low_g_tenth e10 a10 p10 c10 fn er en ar an pr pn
      hfn hen han hpn he10 hEr haeq hAr hpeq hPr hceq
    exact Or.inl ⟨hc9,eleven_plus_bit c10 fn hfn hc10⟩
  · have hf10 : f10=9 := by
      simpa only [hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hF10
    have hfnfr : fn=fr := by
      rw [hf10,nine_carry fn hfn] at hFr
      exact hFr
    have hfrcases := bit_cases fr hfr
    rcases hfrcases with hfr0 | hfr1
    · have hfn0 : fn=0 := hfnfr.trans hfr0
      have he9v : e9=17 := by
        simpa only [hgr1,hfr0,Nat.reduceMul,Nat.reduceAdd] using he9
      have ha9 : a9=9 := by
        simpa only [he9v,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA9
      have he10 : e10=18 := by
        simpa only [hf10,hfn0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE10
      have her1 : er=1 := by
        rw [he10] at hEr
        exact hEr.symm.trans (carry_high 18 en (by decide) (by decide) hen)
      have ha10 : a10=17 := by
        simpa only [he10,he9v,her1,lowDigit,Nat.reduceAdd,Nat.reduceMod]
          using hA10
      exact Or.inr (Or.inl (middle_g_tenth a9 p9 c9 a10 p10 c10 ar9 ar an pr pn
        han hpn ha9 hAr9 hP9 hC9 ha10 hAr hP10 hPr hC10))
    · have hfn1 : fn=1 := hfnfr.trans hfr1
      have he9v : e9=18 := by
        simpa only [hgr1,hfr1,Nat.reduceMul,Nat.reduceAdd] using he9
      have ha9 : a9=10 := by
        simpa only [he9v,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA9
      have he10 : e10=9 := by
        simpa only [hf10,hfn1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE10
      have hereq : carry 9 en=er := by simpa only [he10] using hEr
      have haeq : a10=lowDigit 9 1+lowDigit 18 er := by
        simpa only [he10,he9v] using hA10
      exact Or.inr (Or.inr (high_g_tenth a9 p9 c9 a10 p10 c10 ar9 er en ar an pr pn
        hen har han hpr hpn ha9 hAr9 hP9 hC9 hereq haeq hAr hP10 hPr hPr9 hC10))

#print axioms five_upper_reverse_ninth_values
#print axioms five_upper_reverse_downstream_cases
end Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
