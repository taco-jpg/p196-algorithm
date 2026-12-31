import P196.Agent104P620Witness.PrefixInverse

/-!
The I8=8 survivor retains all SAME eighth-column equations.
The source-nine alternative is kept until the actual reverse-port
equation removes it. No claim of actual occurrence or global exclusion.
-/
namespace Actual196FirstGrowingOneSixteenTwelveEightScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem small_source_two_reverse_ones
    (c b cr br : Nat) (hc : c≤12) (hcr : cr<2) (hbr : br<2)
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    c=9 ∧ b=9 ∧ cr=1 ∧ br=1 := by
  have hcback := hCback
  have hbback := hBback
  unfold carry at hcback hbback
  have hc9 : 9≤c := by omega
  by_cases hcnine : c=9
  · have hcr1 : cr=1 := by omega
    have hb9 : b=9 := by
      simpa only [hcnine,hcr1,lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hCB
    exact ⟨hcnine,hb9,hcr1,by omega⟩
  · have hc10 : 10≤c := by omega
    have hb5 : b≤5 := by
      unfold lowDigit at hCB
      omega
    omega

theorem second_eighth_values
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2) (heBound : e≤18)
    (hIH : h=lowDigit 8 1+lowDigit 8 ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFback : carry f fr=1)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 13 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 4 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 12 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    h=18 ∧ g=16 ∧ f=13 ∧ e=7 ∧ a=11 ∧ p=6 ∧ c=9 ∧ b=9 ∧
    ir=1 ∧ hr=0 ∧ gr=0 ∧ fr=1 ∧ cr=1 ∧ br=1 := by
  have hecarry : carry e er≤1 := by
    unfold carry
    omega
  have ha3 : 3≤a := by
    unfold lowDigit at hEA
    omega
  have ha13 : a≤13 := by
    unfold lowDigit at hEA
    omega
  have hacarry : carry a ar≤1 := by
    unfold carry
    omega
  have hp14 : p≤14 := by
    unfold lowDigit at hAP
    omega
  have hpcarry : carry p pr≤1 := by
    unfold carry
    omega
  have hc12 : c≤12 := by
    unfold lowDigit at hPC
    omega
  obtain ⟨hc9,hb9,hcr1,hbr1⟩ :=
    small_source_two_reverse_ones c b cr br hc12 hcr hbr hCback hCB hBback
  have hp6 : p=6 := by
    have hpcases : carry p pr=0 ∨ carry p pr=1 := by omega
    rcases hpcases with hpzero | hpone
    · rw [hc9,hpzero] at hPC
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hPC
      omega
    · rw [hc9,hpone] at hPC
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hPC
      unfold carry at hpone
      omega
  have ha11 : a=11 := by
    have hacases : carry a ar=0 ∨ carry a ar=1 := by omega
    rcases hacases with hazero | haone
    · rw [hp6,hazero] at hAP
      simp only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hAP
      unfold carry at hazero
      omega
    · rw [hp6,haone] at hAP
      simp only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hAP
      omega
  have heCases : e=7 ∨ e=16 := by
    have hecases : carry e er=0 ∨ carry e er=1 := by omega
    rcases hecases with hezero | heone
    · rw [ha11,hezero] at hEA
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hEA
      unfold carry at hezero
      omega
    · rw [ha11,heone] at hEA
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hEA
      unfold carry at heone
      omega
  have hh : h=17+ir := by
    unfold lowDigit at hIH
    omega
  have hg : g=14+2*ir+hr := by
    unfold lowDigit at hHG
    omega
  have hf : f=2*g-19+gr := by
    unfold lowDigit at hGF
    omega
  have hf9 : 9≤f := by omega
  have hf16 : f≤16 := by omega
  have he13 : e≤13 := by
    by_cases hfnine : f=9
    · have hfr1 : fr=1 := by
        rw [hfnine] at hFback
        unfold carry at hFback
        omega
      have he9 : e=9 := by
        simpa only [hfnine,hfr1,lowDigit,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod] using hFE
      omega
    · have hf10 : 10≤f := by omega
      unfold lowDigit at hFE
      omega
  have he7 : e=7 := by omega
  have hfne : f≠9 := by
    intro hf9eq
    have hfr1 : fr=1 := by
      rw [hf9eq] at hFback
      unfold carry at hFback
      omega
    have he9 : e=9 := by
      simpa only [hf9eq,hfr1,lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hFE
    omega
  have hf10 : 10≤f := by omega
  have hf13 : f=13 := by
    rw [he7] at hFE
    unfold lowDigit at hFE
    omega
  have hfr1 : fr=1 := by
    rw [he7,hf13] at hFE
    unfold lowDigit at hFE
    omega
  have hg16 : g=16 := by omega
  have hgr0 : gr=0 := by omega
  have hir1 : ir=1 := by omega
  have hhr0 : hr=0 := by omega
  exact ⟨by omega,hg16,hf13,he7,ha11,hp6,hc9,hb9,
    hir1,hhr0,hgr0,hfr1,hcr1,hbr1⟩

end Actual196FirstGrowingOneSixteenTwelveEightScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveEightScalar.second_eighth_values
