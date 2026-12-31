import P196.Agent104P620Witness.PrefixInverse

/-!
Scalar restrictions for the SAME seventh column in the v=1, I6=16,
I7=12 branch. All three seventh-column alternatives, including the
source-nine alternatives, remain explicit. No actual occurrence follows.
-/
namespace Actual196FirstGrowingOneSixteenTwelveScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def TwelveSeventhCases
    (h g f e a p c b ir hr gr fr er ar cr br : Nat) : Prop :=
  (h=5 ∧ g=11 ∧ f=4 ∧ e=9 ∧ a=9 ∧ p=17+ar ∧ c=14+ar ∧
    ir=0 ∧ hr=0 ∧ gr=1 ∧ fr=1 ∧ er=0 ∧
    (ar=0 → b=9 ∧ cr=1 ∧ br=1)) ∨
  (h=5 ∧ g=12 ∧ f=6 ∧ e=13 ∧ a=4 ∧ p=12 ∧ c=9 ∧ b=9 ∧
    ir=0 ∧ hr=1 ∧ gr=1 ∧ fr=1 ∧ cr=1 ∧ br=1) ∨
  (h=6 ∧ g=14 ∧ f=9 ∧ e=18 ∧ a=9 ∧ p=17+ar ∧ c=14+ar ∧
    ir=1 ∧ hr=1 ∧ gr=0 ∧ fr=0 ∧
    (ar=0 → b=9 ∧ cr=1 ∧ br=1))

private theorem downstream_seventh_source_cases
    (a p c b ar pr cr br : Nat)
    (ha : a≤10) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 15 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    a=0 ∨ a=4 ∨ a=9 := by
  have hc9 : 9≤c := by
    unfold carry at hCback
    omega
  by_cases ha8 : a≤8
  · have hac : carry a ar=0 := by
      unfold carry
      omega
    have hp : p=a+8 := by
      rw [hac] at hAP
      unfold lowDigit at hAP
      omega
    by_cases ha0 : a=0
    · exact Or.inl ha0
    · by_cases ha1 : a=1
      · have hp9 : p=9 := by omega
        have hpc : carry p pr=pr := by
          rw [hp9]
          unfold carry
          omega
        have hc : c=5+pr := by
          rw [hpc,hp9] at hPC
          unfold lowDigit at hPC
          omega
        omega
      · have hap : 2≤a := by omega
        have hp10 : 10≤p := by omega
        have hp16 : p≤16 := by omega
        have hpc : carry p pr=1 := by
          unfold carry
          omega
        have hc : c=a+5 := by
          rw [hpc] at hPC
          unfold lowDigit at hPC
          omega
        by_cases hc9eq : c=9
        · exact Or.inr (Or.inl (by omega))
        · have hc10 : 10≤c := by omega
          have hc13 : c≤13 := by omega
          have hb : b=2*c-20+cr := by
            unfold lowDigit at hCB
            omega
          have hbback := hBback
          unfold carry at hbback
          omega
  · by_cases ha9 : a=9
    · exact Or.inr (Or.inr ha9)
    · have ha10 : a=10 := by omega
      have hac : carry a ar=1 := by
        rw [ha10]
        unfold carry
        omega
      have hp9 : p=9 := by
        rw [hac,ha10] at hAP
        simpa only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hAP
      have hpc : carry p pr=pr := by
        rw [hp9]
        unfold carry
        omega
      have hc : c=5+pr := by
        rw [hpc,hp9] at hPC
        unfold lowDigit at hPC
        omega
      omega

private theorem nine_source_tail
    (p c b ar pr cr br : Nat)
    (har : ar<2) (hpr : pr<2) (hcr : cr<2) (hbr : br<2)
    (hAP : p=lowDigit 9 0+lowDigit 8 (carry 9 ar))
    (hPC : c=lowDigit p 1+lowDigit 15 (carry p pr))
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    p=17+ar ∧ c=14+ar ∧ (ar=0 → b=9 ∧ cr=1 ∧ br=1) := by
  have hac : carry 9 ar=ar := by
    unfold carry
    omega
  have hp : p=17+ar := by
    rw [hac] at hAP
    unfold lowDigit at hAP
    omega
  have hpc : carry p pr=1 := by
    unfold carry
    omega
  have hc : c=14+ar := by
    rw [hpc] at hPC
    unfold lowDigit at hPC
    omega
  refine ⟨hp,hc,?_⟩
  intro har0
  have hc14 : c=14 := by omega
  have hb : b=8+cr := by
    rw [hc14] at hCB
    unfold lowDigit at hCB
    omega
  have hbback := hBback
  unfold carry at hbback
  exact ⟨by omega,by omega,by omega⟩

theorem twelve_seventh_values
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2) (heBound : e≤18)
    (hIH : h=lowDigit 12 1+lowDigit 12 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFback : carry f fr=0)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 0 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 15 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    TwelveSeventhCases h g f e a p c b ir hr gr fr er ar cr br := by
  have hh : h=5+ir := by
    unfold lowDigit at hIH
    omega
  have hg : g=11+2*ir+hr := by
    unfold lowDigit at hHG
    omega
  have hf : f=3+4*ir+2*hr+gr := by
    unfold lowDigit at hGF
    omega
  have hfback := hFback
  unfold carry at hfback
  have he : e=2*f+fr := by
    unfold lowDigit at hFE
    omega
  have he6 : 6≤e := by omega
  have hec : carry e er≤1 := by
    unfold carry
    omega
  have ha : a=e%10+carry e er := by
    unfold lowDigit at hEA
    omega
  have harem : e%10<10 := Nat.mod_lt e (by decide)
  have ha10 : a≤10 := by omega
  have haPos : 1≤a := by
    by_cases heten : e<10
    · omega
    · have hc : carry e er=1 := by
        unfold carry
        omega
      omega
  have has := downstream_seventh_source_cases a p c b ar pr cr br
    ha10 har hpr hcr hbr hAP hPC hCback hCB hBback
  rcases has with ha0 | ha4 | ha9
  · omega
  · have he13 : e=13 := by
      by_cases heten : e<10
      · omega
      · have hc : carry e er=1 := by
          unfold carry
          omega
        omega
    have hf6 : f=6 := by omega
    have hfr1 : fr=1 := by omega
    have hir0 : ir=0 := by omega
    have hhr1 : hr=1 := by omega
    have hgr1 : gr=1 := by omega
    have hac : carry a ar=0 := by
      rw [ha4]
      unfold carry
      omega
    have hp12 : p=12 := by
      rw [hac,ha4] at hAP
      simpa only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hAP
    have hpc : carry p pr=1 := by
      rw [hp12]
      unfold carry
      omega
    have hc9 : c=9 := by
      rw [hpc,hp12] at hPC
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
    have hcr1 : cr=1 := by
      rw [hc9] at hCback
      unfold carry at hCback
      omega
    have hb9 : b=9 := by
      rw [hc9,hcr1] at hCB
      simpa only [lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hCB
    have hbr1 : br=1 := by
      rw [hb9] at hBback
      unfold carry at hBback
      omega
    exact Or.inr (Or.inl ⟨by omega,by omega,hf6,he13,ha4,hp12,hc9,hb9,
      hir0,hhr1,hgr1,hfr1,hcr1,hbr1⟩)
  · have hecases : e=9 ∨ e=18 := by
      by_cases heten : e<10
      · have hc : carry e er≤1 := hec
        have helo : 8≤e := by omega
        by_cases he8 : e=8
        · have hec0 : carry e er=0 := by
            rw [he8]
            unfold carry
            omega
          omega
        · exact Or.inl (by omega)
      · have hc : carry e er=1 := by
          unfold carry
          omega
        exact Or.inr (by omega)
    have hAPnine : p=lowDigit 9 0+lowDigit 8 (carry 9 ar) := by
      simpa only [ha9] using hAP
    obtain ⟨hp,hc,hlast⟩ := nine_source_tail p c b ar pr cr br
      har hpr hcr hbr hAPnine hPC hCB hBback
    rcases hecases with he9 | he18
    · have hf4 : f=4 := by omega
      have hfr1 : fr=1 := by omega
      have hir0 : ir=0 := by omega
      have hhr0 : hr=0 := by omega
      have hgr1 : gr=1 := by omega
      have her0 : er=0 := by
        have hecEq : carry e er=0 := by omega
        rw [he9] at hecEq
        unfold carry at hecEq
        omega
      exact Or.inl ⟨by omega,by omega,hf4,he9,ha9,hp,hc,
        hir0,hhr0,hgr1,hfr1,her0,hlast⟩
    · have hf9 : f=9 := by omega
      have hfr0 : fr=0 := by omega
      have hir1 : ir=1 := by omega
      have hhr1 : hr=1 := by omega
      have hgr0 : gr=0 := by omega
      exact Or.inr (Or.inr ⟨by omega,by omega,hf9,he18,ha9,hp,hc,
        hir1,hhr1,hgr0,hfr0,hlast⟩)


theorem bounded_next_two_reverse_ones_impossible
    (i h ir hr : Nat) (hi : i≤12) (hir : ir<2) (hhr : hr<2)
    (hIback : carry i ir=1) (hHback : carry h hr=1)
    (hIH : h=lowDigit i 1+lowDigit i ir) : False := by
  have hib := hIback
  have hhb := hHback
  unfold carry at hib hhb
  have hi9 : 9≤i := by omega
  by_cases hinine : i=9
  · have hir1 : ir=1 := by omega
    have hh0 : h=0 := by
      simpa only [hinine,hir1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
    omega
  · have hi10 : 10≤i := by omega
    have hh6 : h≤6 := by
      unfold lowDigit at hIH
      omega
    omega

theorem first_seventh_case_eighth_three
    (i h g f e ir hr gr fr er : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2) (her : er<2)
    (hIback : carry i ir=0) (hHback : carry h hr=0)
    (hGback : carry g gr=1) (hFback : carry f fr=1)
    (hEback : carry e er=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr) :
    i=3 := by
  have _her_preserved := her
  have hib := hIback
  have hhb := hHback
  have hgb := hGback
  have hfb := hFback
  have heb := hEback
  unfold carry at hib hhb hgb hfb heb
  have hi9 : i≤9 := by omega
  have hh9 : h≤9 := by omega
  have hg : g=2*h+hr := by
    unfold lowDigit at hHG
    omega
  have hg18 : g≤18 := by omega
  have hg9 : 9≤g := by omega
  have hf9 : 9≤f := by omega
  have hgten : 10≤g := by
    by_cases hgeq : g=9
    · have hgr1 : gr=1 := by omega
      have hf0 : f=0 := by
        simpa only [hgeq,hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
      omega
    · omega
  have hf : f+19=2*g+gr := by
    unfold lowDigit at hGF
    omega
  have hf18 : f≤18 := by omega
  have hf14 : f≤14 := by
    by_cases hfEq : f=9
    · omega
    · have hften : 10≤f := by omega
      have he : e+20=2*f+fr := by
        unfold lowDigit at hFE
        omega
      omega
  have hhlo : 7≤h := by omega
  have hhhi : h≤8 := by omega
  have hinine : i≠9 := by
    intro hieq
    have hir0 : ir=0 := by omega
    have hh : h=9 := by
      simpa only [hieq,hir0,lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hIH
    omega
  have hi8 : i≤8 := by omega
  have hh : h=2*i+1+ir := by
    unfold lowDigit at hIH
    omega
  omega

theorem second_seventh_case_eighth_eight
    (i h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIback : carry i ir=0) (hHback : carry h hr=1)
    (hGback : carry g gr=1) (hFback : carry f fr=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr) :
    i=8 := by
  have hib := hIback
  have hhb := hHback
  have hgb := hGback
  have hfb := hFback
  unfold carry at hib hhb hgb hfb
  have hi9 : i≤9 := by omega
  have hh9 : 9≤h := by omega
  have hg9 : 9≤g := by omega
  have hf9 : 9≤f := by omega
  have hhnot : h≠9 := by
    intro hhEq
    have hhr1 : hr=1 := by omega
    have hgEq : g=9 := by
      simpa only [hhEq,hhr1,lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hHG
    have hgr1 : gr=1 := by omega
    have hfEq : f=0 := by
      simpa only [hgEq,hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
    omega
  have hh10 : 10≤h := by omega
  have hinine : i≠9 := by
    intro hieq
    have hir0 : ir=0 := by omega
    have hh : h=9 := by
      simpa only [hieq,hir0,lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hIH
    omega
  have hi8 : i≤8 := by omega
  have hh : h=2*i+1+ir := by
    unfold lowDigit at hIH
    omega
  have hh18 : h≤18 := by omega
  have hg : g+20=2*h+hr := by
    unfold lowDigit at hHG
    omega
  have hg17 : g≤17 := by omega
  have hgten : 10≤g := by
    by_cases hgeq : g=9
    · have hgr1 : gr=1 := by omega
      have hf0 : f=0 := by
        simpa only [hgeq,hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
      omega
    · omega
  have hf : f+19=2*g+gr := by
    unfold lowDigit at hGF
    omega
  omega

end Actual196FirstGrowingOneSixteenTwelveScalar

#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.twelve_seventh_values

#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.bounded_next_two_reverse_ones_impossible

#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.first_seventh_case_eighth_three

#print axioms Actual196FirstGrowingOneSixteenTwelveScalar.second_seventh_case_eighth_eight
