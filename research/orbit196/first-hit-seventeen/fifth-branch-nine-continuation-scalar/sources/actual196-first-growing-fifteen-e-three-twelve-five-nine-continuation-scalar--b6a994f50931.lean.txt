import P196.Agent104P620Witness.PrefixInverse

/-!
Conditional propagation through the retained consecutive-nine terminal state.
All lower and reverse carries in the displayed scalar maps remain explicit.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem digit_bound (a p : Nat) : lowDigit a p<10 := by
  exact Nat.mod_lt (a+p) (by decide)

private theorem digit_balance (a p : Nat) :
    lowDigit a p+10*carry a p=a+p := by
  exact Nat.mod_add_div (a+p) 10

private theorem high_zero_lower_balance (a r v : Nat)
    (hr : r<2) (hc : carry a r=1)
    (hv : v=lowDigit a 0+lowDigit a r) :
    (a=9 ∧ r=1 ∧ v=9) ∨
    (10≤a ∧ a≤19 ∧ v+20=2*a+r) := by
  have hshift := digit_balance a r
  have hshiftBound := digit_bound a r
  rw [hc] at hshift
  by_cases ha : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    exact Or.inl ⟨ha9,hr1,by
      simpa only [ha9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hv⟩
  · have ha19 : a≤19 := by omega
    have hzero : carry a 0=1 := by
      unfold carry
      omega
    have hbase := digit_balance a 0
    rw [hzero] at hbase
    exact Or.inr ⟨by omega,ha19,by omega⟩

private theorem low_one_lower_balance (a r v : Nat)
    (hr : r<2) (hc : carry a r=0)
    (hv : v=lowDigit a 1+lowDigit a r) :
    (a=9 ∧ r=0 ∧ v=9) ∨
    (a≤8 ∧ v=2*a+1+r) := by
  have _hr_preserved := hr
  have hshift := digit_balance a r
  have hshiftBound := digit_bound a r
  rw [hc] at hshift
  have ha9 : a≤9 := by omega
  by_cases ha : a=9
  · have hr0 : r=0 := by omega
    exact Or.inl ⟨ha,hr0,by
      simpa only [ha,hr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hv⟩
  · have ha8 : a≤8 := by omega
    have hone : carry a 1=0 := by
      unfold carry
      omega
    have hbase := digit_balance a 1
    rw [hone] at hbase
    exact Or.inr ⟨ha8,by omega⟩

private theorem last_nine_forces_ten (a p ar an pn : Nat)
    (ha9 : 9≤a) (ha18 : a≤18)
    (har : ar<2) (han : an<2) (hpn : pn<2)
    (hAr : carry a an=ar) (hPr : carry p pn=1)
    (hAP : p=lowDigit a 0+lowDigit 8 ar)
    (hC : lowDigit p 0=9) :
    a=10 ∧ p=9 ∧ ar=1 ∧ pn=1 := by
  have _han_preserved := han
  have height : lowDigit 8 ar=8+ar := by
    unfold lowDigit
    exact Nat.mod_eq_of_lt (by omega)
  have haDigit := digit_bound a 0
  have hp18 : p≤18 := by omega
  have hp9 : p=9 := by
    simp only [lowDigit,Nat.add_zero] at hC
    omega
  have hpn1 : pn=1 := by
    rw [hp9] at hPr
    unfold carry at hPr
    omega
  have ha10 : 10≤a := by
    by_cases ha : a<10
    · have hz : lowDigit a 0=a := by
        simp only [lowDigit,Nat.add_zero]
        exact Nat.mod_eq_of_lt ha
      omega
    · omega
  have har1 : ar=1 := by
    unfold carry at hAr
    omega
  have hlow : lowDigit a 0=0 := by omega
  have haeq : a=10 := by
    simp only [lowDigit,Nat.add_zero] at hlow
    omega
  exact ⟨haeq,hp9,har1,hpn1⟩

private theorem low_one_residue_zero (e er : Nat)
    (her : er<2) (hEr : carry e er=0)
    (he : lowDigit e 1=1) : e=0 := by
  have _her_preserved := her
  unfold carry at hEr
  unfold lowDigit at he
  omega

private theorem high_zero_output (a r : Nat)
    (hr : r<2) (hc : carry a r=1)
    (hv : 0=lowDigit a 0+lowDigit a r) :
    a=10 ∧ r=0 := by
  have h := high_zero_lower_balance a r 0 hr hc hv
  rcases h with h | h <;> omega

private theorem high_ten_output (a r : Nat)
    (hr : r<2) (hc : carry a r=1)
    (hv : 10=lowDigit a 0+lowDigit a r) :
    a=15 ∧ r=0 := by
  have h := high_zero_lower_balance a r 10 hr hc hv
  rcases h with h | h <;> omega

private theorem low_fifteen_output (a r : Nat)
    (hr : r<2) (hc : carry a r=0)
    (hv : 15=lowDigit a 1+lowDigit a r) :
    a=7 ∧ r=0 := by
  have h := low_one_lower_balance a r 15 hr hc hv
  rcases h with h | h <;> omega

private theorem high_seven_output (a r : Nat)
    (hr : r<2) (hc : carry a r=1)
    (hv : 7=lowDigit a 0+lowDigit a r) :
    a=13 ∧ r=1 := by
  have h := high_zero_lower_balance a r 7 hr hc hv
  rcases h with h | h <;> omega

private theorem delayed_nine_bounds (e a : Nat)
    (hEA : a=lowDigit e 1+9) : 9≤a ∧ a≤18 := by
  have heBound := digit_bound e 1
  omega

private theorem delayed_nine_at_ten (e a : Nat)
    (hEA : a=lowDigit e 1+9) (ha : a=10) : lowDigit e 1=1 := by
  omega


private theorem consecutive_nine_ninth_base
    (e a gr fr ar : Nat)
    (hgr : gr<2) (hfr : fr<2) (har : ar<2)
    (he : e=15+2*gr+fr)
    (hEA : a=lowDigit e 0+2)
    (hAP : 9=lowDigit a 0+lowDigit 8 ar) :
    gr=1 ∧ fr=1 ∧ e=18 ∧ a=10 ∧ ar=1 := by
  have helo : 15≤e := by omega
  have hehi : e≤18 := by omega
  have hemod : lowDigit e 0=e-10 := by
    unfold lowDigit
    omega
  have ha : a=e-8 := by omega
  have harDigit : lowDigit 8 ar=8+ar := by
    unfold lowDigit
    exact Nat.mod_eq_of_lt (by omega)
  have haDigit : lowDigit a 0≤1 := by omega
  have ha10 : a=10 := by
    unfold lowDigit at haDigit
    omega
  have haZero : lowDigit a 0=0 := by
    simp only [ha10,lowDigit,Nat.reduceAdd,Nat.reduceMod]
  have har1 : ar=1 := by omega
  exact ⟨by omega,by omega,by omega,ha10,har1⟩

private theorem nine_reverse_one (r : Nat)
    (hr : r<2) (hc : carry 9 r=1) : r=1 := by
  unfold carry at hc
  omega

private theorem consecutive_nine_next_base
    (a er en ar : Nat) (hen : en<2) (har : ar<2)
    (hEr : carry 9 en=er)
    (hEA : a=lowDigit 9 1+lowDigit 18 er)
    (hAP : 9=lowDigit a 1+lowDigit 10 ar) :
    a=8 ∧ er=0 ∧ en=0 ∧ ar=0 := by
  have her : er=en := by
    unfold carry at hEr
    omega
  have hEA' : a=8+er := by
    unfold lowDigit at hEA
    omega
  have hAP' : 9=(a+1)%10+ar := by
    unfold lowDigit at hAP
    omega
  have ha8 : a=8 := by omega
  exact ⟨ha8,by omega,by omega,by omega⟩

theorem five_consecutive_nine_base_values
    (e9 a9 f10 e10 a10 gr fr fn er en ar9 ar : Nat)
    (hgr : gr<2) (hfr : fr<2) (hfn : fn<2)
    (hen : en<2) (har9 : ar9<2) (har : ar<2)
    (he9 : e9=15+2*gr+fr)
    (hA9 : a9=lowDigit e9 0+2)
    (hP9 : 9=lowDigit a9 0+lowDigit 8 ar9)
    (hF10 : f10=lowDigit 9 0+lowDigit 9 gr)
    (hFr : carry f10 fn=fr)
    (hE10 : e10=lowDigit f10 0+lowDigit f10 fn)
    (hEr : carry e10 en=er)
    (hA10 : a10=lowDigit e10 1+lowDigit e9 er)
    (hP10 : 9=lowDigit a10 (carry a9 0)+lowDigit a9 ar) :
    gr=1 ∧ fr=1 ∧ fn=1 ∧ e9=18 ∧ a9=10 ∧ f10=9 ∧ e10=9 ∧
    a10=8 ∧ er=0 ∧ en=0 ∧ ar9=1 ∧ ar=0 := by
  obtain ⟨hgr1,hfr1,he18,ha10,har91⟩ :=
    consecutive_nine_ninth_base e9 a9 gr fr ar9 hgr hfr har9 he9 hA9 hP9
  have hf9 : f10=9 := by
    simpa only [hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hF10
  have hFr' : carry 9 fn=1 := by
    simpa only [hf9,hfr1] using hFr
  have hfn1 := nine_reverse_one fn hfn hFr'
  have he10nine : e10=9 := by
    simpa only [hf9,hfn1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE10
  have hEr' : carry 9 en=er := by simpa only [he10nine] using hEr
  have hA10' : a10=lowDigit 9 1+lowDigit 18 er := by
    simpa only [he10nine,he18] using hA10
  have hP10' : 9=lowDigit a10 1+lowDigit 10 ar := by
    simpa only [ha10,carry,Nat.reduceAdd,Nat.reduceDiv] using hP10
  obtain ⟨ha8,her0,hen0,har0⟩ :=
    consecutive_nine_next_base a10 er en ar hen har hEr' hA10' hP10'
  exact ⟨hgr1,hfr1,hfn1,he18,ha10,hf9,he10nine,ha8,her0,hen0,har91,har0⟩

theorem five_consecutive_nine_eleventh_values
    (i h g f e a p ir hr gr fr er ar an pn : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (han : an<2) (hpn : pn<2)
    (hIr : carry i ir=1) (hHr : carry h hr=0)
    (hGr : carry g gr=1) (hFr : carry f fr=1)
    (hEr : carry e er=0) (hAr : carry a an=ar)
    (hPr : carry p pn=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+9)
    (hAP : p=lowDigit a 0+lowDigit 8 ar)
    (hPC : lowDigit p 0=9) :
    i=13 ∧ h=7 ∧ g=15 ∧ f=10 ∧ e=0 ∧ a=10 ∧ p=9 ∧
    ir=1 ∧ hr=0 ∧ gr=0 ∧ fr=0 ∧ ar=1 ∧ pn=1 := by
  obtain ⟨ha9,ha18⟩ := delayed_nine_bounds e a hEA
  obtain ⟨ha10,hp9,har1,hpn1⟩ :=
    last_nine_forces_ten a p ar an pn ha9 ha18 har han hpn hAr hPr hAP hPC
  have heDigit := delayed_nine_at_ten e a hEA ha10
  have he0 := low_one_residue_zero e er her hEr heDigit
  have hFE0 : 0=lowDigit f 0+lowDigit f fr := by
    simpa only [he0] using hFE
  obtain ⟨hf10,hfr0⟩ := high_zero_output f fr hfr hFr hFE0
  have hGF10 : 10=lowDigit g 0+lowDigit g gr := by
    simpa only [hf10] using hGF
  obtain ⟨hg15,hgr0⟩ := high_ten_output g gr hgr hGr hGF10
  have hHG15 : 15=lowDigit h 1+lowDigit h hr := by
    simpa only [hg15] using hHG
  obtain ⟨hh7,hhr0⟩ := low_fifteen_output h hr hhr hHr hHG15
  have hIH7 : 7=lowDigit i 0+lowDigit i ir := by
    simpa only [hh7] using hIH
  obtain ⟨hi13,hir1⟩ := high_seven_output i ir hir hIr hIH7
  exact ⟨hi13,hh7,hg15,hf10,he0,ha10,hp9,hir1,hhr0,hgr0,hfr0,har1,hpn1⟩


/- The elementary bit_cases declaration below is an exact private text reuse
from accepted Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar.
It receives no independent arithmetic credit. -/
private theorem bit_cases (p : Nat) (hp : p<2) : p=0 ∨ p=1 := by
  omega

private theorem low_zero_lower_balance (a r v : Nat)
    (hc : carry a r=0)
    (hv : v=lowDigit a 0+lowDigit a r) :
    v=2*a+r := by
  have hshift := digit_balance a r
  have hshiftBound := digit_bound a r
  rw [hc] at hshift
  have ha : a<10 := by omega
  have hbase : lowDigit a 0=a := by
    simp only [lowDigit,Nat.add_zero]
    exact Nat.mod_eq_of_lt ha
  omega

private theorem high_one_lower_balance (a r v : Nat)
    (hr : r<2) (ha18 : a≤18) (hc : carry a r=1)
    (hv : v=lowDigit a 1+lowDigit a r) :
    (a=9 ∧ r=1 ∧ v=0) ∨
    (10≤a ∧ v+19=2*a+r) := by
  have hshift := digit_balance a r
  rw [hc] at hshift
  by_cases ha : a<10
  · have ha9 : a=9 := by omega
    have hr1 : r=1 := by omega
    exact Or.inl ⟨ha9,hr1,by
      simpa only [ha9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hv⟩
  · have hone : carry a 1=1 := by
      unfold carry
      omega
    have hbase := digit_balance a 1
    rw [hone] at hbase
    exact Or.inr ⟨by omega,by omega⟩

private theorem low_eight_output (a r : Nat)
    (hr : r<2) (hc : carry a r=0)
    (hv : 8=lowDigit a 1+lowDigit a r) :
    a=3 ∧ r=1 := by
  have h := low_one_lower_balance a r 8 hr hc hv
  rcases h with h | h <;> omega

private theorem low_seventeen_output (a r : Nat)
    (hr : r<2) (hc : carry a r=0)
    (hv : 17=lowDigit a 1+lowDigit a r) :
    a=8 ∧ r=0 := by
  have h := low_one_lower_balance a r 17 hr hc hv
  rcases h with h | h <;> omega

private theorem low_three_output (a r : Nat)
    (hr : r<2) (hc : carry a r=0)
    (hv : 3=lowDigit a 1+lowDigit a r) :
    a=1 ∧ r=0 := by
  have h := low_one_lower_balance a r 3 hr hc hv
  rcases h with h | h <;> omega

private theorem low_one_zero_lower_output (a r : Nat)
    (hc : carry a r=0)
    (hv : 1=lowDigit a 0+lowDigit a r) :
    a=0 ∧ r=1 := by
  have h := low_zero_lower_balance a r 1 hc hv
  omega

private theorem low_three_zero_lower_output (a r : Nat)
    (hr : r<2) (hc : carry a r=0)
    (hv : 3=lowDigit a 0+lowDigit a r) :
    a=1 ∧ r=1 := by
  have h := low_zero_lower_balance a r 3 hc hv
  omega

private theorem high_zero_one_lower_output (a r : Nat)
    (hr : r<2) (ha15 : a≤15) (hc : carry a r=1)
    (hv : 0=lowDigit a 1+lowDigit a r) :
    a=9 ∧ r=1 := by
  have h := high_one_lower_balance a r 0 hr
    (Nat.le_trans ha15 (by decide)) hc hv
  rcases h with h | h <;> omega

private theorem high_one_one_lower_output (a r : Nat)
    (hr : r<2) (ha15 : a≤15) (hc : carry a r=1)
    (hv : 1=lowDigit a 1+lowDigit a r) :
    a=10 ∧ r=0 := by
  have h := high_one_lower_balance a r 1 hr
    (Nat.le_trans ha15 (by decide)) hc hv
  rcases h with h | h <;> omega

theorem five_consecutive_nine_twelfth_values
    (i h g f e ir hr gr fr eb : Nat)
    (hi15 : i≤15)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2) (heb : eb<2)
    (hIr : carry i ir=1) (hHr : carry h hr=0)
    (hGr : carry g gr=0) (hFr : carry f fr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hE : e=8+9*eb) :
    (i=9 ∧ ir=1 ∧ h=0 ∧ hr=1 ∧ g=1 ∧ gr=0 ∧ f=3 ∧ fr=1 ∧ e=8 ∧ eb=0) ∨
    (i=10 ∧ ir=0 ∧ h=1 ∧ hr=1 ∧ g=3 ∧ gr=1 ∧ f=8 ∧ fr=0 ∧ e=17 ∧ eb=1) := by
  rcases bit_cases eb heb with heb0 | heb1
  · have he8 : e=8 := by
      simpa only [heb0,Nat.mul_zero,Nat.add_zero] using hE
    have hFE8 : 8=lowDigit f 1+lowDigit f fr := by
      simpa only [he8] using hFE
    obtain ⟨hf3,hfr1⟩ := low_eight_output f fr hfr hFr hFE8
    have hGF3 : 3=lowDigit g 1+lowDigit g gr := by
      simpa only [hf3] using hGF
    obtain ⟨hg1,hgr0⟩ := low_three_output g gr hgr hGr hGF3
    have hHG1 : 1=lowDigit h 0+lowDigit h hr := by
      simpa only [hg1] using hHG
    obtain ⟨hh0,hhr1⟩ := low_one_zero_lower_output h hr hHr hHG1
    have hIH0 : 0=lowDigit i 1+lowDigit i ir := by
      simpa only [hh0] using hIH
    obtain ⟨hi9,hir1⟩ := high_zero_one_lower_output i ir hir hi15 hIr hIH0
    exact Or.inl ⟨hi9,hir1,hh0,hhr1,hg1,hgr0,hf3,hfr1,he8,heb0⟩
  · have he17 : e=17 := by
      simpa only [heb1,Nat.mul_one,Nat.reduceAdd] using hE
    have hFE17 : 17=lowDigit f 1+lowDigit f fr := by
      simpa only [he17] using hFE
    obtain ⟨hf8,hfr0⟩ := low_seventeen_output f fr hfr hFr hFE17
    have hGF8 : 8=lowDigit g 1+lowDigit g gr := by
      simpa only [hf8] using hGF
    obtain ⟨hg3,hgr1⟩ := low_eight_output g gr hgr hGr hGF8
    have hHG3 : 3=lowDigit h 0+lowDigit h hr := by
      simpa only [hg3] using hHG
    obtain ⟨hh1,hhr1⟩ := low_three_zero_lower_output h hr hhr hHr hHG3
    have hIH1 : 1=lowDigit i 1+lowDigit i ir := by
      simpa only [hh1] using hIH
    obtain ⟨hi10,hir0⟩ := high_one_one_lower_output i ir hir hi15 hIr hIH1
    exact Or.inr ⟨hi10,hir0,hh1,hhr1,hg3,hgr1,hf8,hfr0,he17,heb1⟩


private theorem next_terminal_after_ten
    (a p ar an pn : Nat)
    (ha10 : a≤10) (har : ar<2) (han : an<2) (hpn : pn<2)
    (hAr : carry a an=ar) (hPr : carry p pn=1)
    (hAP : p=lowDigit a 1+lowDigit 10 ar) :
    a=8 ∧ p=9 ∧ ar=0 ∧ pn=1 := by
  have hten : lowDigit 10 ar=ar := by
    unfold lowDigit
    omega
  have hAr' : (a+an)/10=ar := hAr
  have hPr' : (p+pn)/10=1 := hPr
  have hp9 : 9≤p := by omega
  by_cases ha8 : a≤8
  · have har0 : ar=0 := by omega
    have haDigit : lowDigit a 1=a+1 := by
      unfold lowDigit
      exact Nat.mod_eq_of_lt (by omega)
    have hp : p=a+1 := by
      simpa only [hten,har0,haDigit,Nat.add_zero] using hAP
    have haEq : a=8 := by omega
    have hpEq : p=9 := by omega
    have hpn1 : pn=1 := by omega
    exact ⟨haEq,hpEq,har0,hpn1⟩
  · have hacases : a=9 ∨ a=10 := by omega
    rcases hacases with ha9 | haTen
    · have hp : p=ar := by
        have hAP' : p=lowDigit a 1+ar := by
          simpa only [hten] using hAP
        simpa only [ha9,lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
          using hAP'
      omega
    · have hp : p=1+ar := by
        have hAP' : p=lowDigit a 1+ar := by
          simpa only [hten] using hAP
        simpa only [haTen,lowDigit,Nat.reduceAdd,Nat.reduceMod]
          using hAP'
      omega

theorem five_consecutive_nine_next_terminal_values
    (a p ar an pn : Nat)
    (ha10 : a≤10) (har : ar<2) (han : an<2) (hpn : pn<2)
    (hAr : carry a an=ar) (hPr : carry p pn=1)
    (hAP : p=lowDigit a 1+lowDigit 10 ar) :
    a=8 ∧ p=9 ∧ ar=0 ∧ pn=1 := by
  exact next_terminal_after_ten a p ar an pn ha10 har han hpn hAr hPr hAP

#print axioms five_consecutive_nine_base_values
#print axioms five_consecutive_nine_eleventh_values
#print axioms five_consecutive_nine_twelfth_values
#print axioms five_consecutive_nine_next_terminal_values
end Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar
