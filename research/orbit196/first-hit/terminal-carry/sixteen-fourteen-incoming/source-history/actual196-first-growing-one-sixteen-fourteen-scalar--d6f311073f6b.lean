import Lean
import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar

/-!
SAME-column consequences for the v=1, I6=16, I7=14 branch.
These are scalar implications only. Actual time, width, full maps and the
original S boundary are supplied by separate consumers.
Accepted eighth-scalar helper proofs are referenced, not copied.
-/
namespace Actual196FirstGrowingOneSixteenFourteenScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "oneSixteenAccepted%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
    (`Actual196C2BOneJZeroFirstGrowingEighthScalar ++ n.getId)
  pure (Lean.mkIdent name)

theorem one_original_fifth_reverse_one
    (D R S b d n : Nat)
    (hb : b<2) (hd : d<2) (hn : n<2)
    (hD : D=lowDigit 17 1+lowDigit 17 b)
    (hR : R=lowDigit D 0+lowDigit D d)
    (hS : S=lowDigit R 0+lowDigit 4 (carry R n))
    (hterminal : S=7 ∨ S=8) :
    b=1 ∧ D=16 ∧ R=12+d ∧ S=7+d := by
  have hD' : D=15+b := by
    unfold lowDigit at hD
    omega
  have hDlo : 15≤D := by omega
  have hDhi : D≤16 := by omega
  have hR' : R=10+2*b+d := by
    unfold lowDigit at hR
    omega
  have hRlo : 10≤R := by omega
  have hRhi : R≤13 := by omega
  have hr : carry R n=1 := by
    unfold carry
    omega
  have hS' : S=5+2*b+d := by
    rw [hr] at hS
    unfold lowDigit at hS
    omega
  have hb1 : b=1 := by omega
  exact ⟨hb1,by omega,by omega,by omega⟩

private theorem ten_eleven_zero_lower_impossible
    (c b cr br : Nat) (hclo : 10≤c) (hchi : c≤11)
    (hcr : cr<2) (hbr : br<2)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) : False := by
  have hb : b≤3 := by
    unfold lowDigit at hCB
    omega
  unfold carry at hBback
  omega

theorem one_sixteen_sixth_values
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hp : p≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hIH : h=lowDigit 16 1+lowDigit 16 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 17 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 7 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 12 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    h=14 ∧ g=9 ∧ f=0 ∧ e=0 ∧ a=8 ∧ p=15 ∧ c=9 ∧ b=9 ∧
      ir=1 ∧ hr=0 ∧ gr=1 ∧ fr=0 ∧ cr=1 ∧ br=1 := by
  have hh : h=13+ir := by
    unfold lowDigit at hIH
    omega
  have hg : g=7+2*ir+hr := by
    unfold lowDigit at hHG
    omega
  have hir1 : ir=1 := by
    have hgback := hGback
    unfold carry at hgback
    omega
  have hh14 : h=14 := by omega
  have hg' : g=9+hr := by omega
  have hgcases : g=9 ∨ g=10 := by omega
  have hf : f≤2 := by
    rcases hgcases with hg9 | hg10
    · have hgr1 : gr=1 := by
        rw [hg9] at hGback
        unfold carry at hGback
        omega
      have hGF' := hGF
      simp only [hg9,hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] at hGF'
      omega
    · have hGF' := hGF
      rw [hg10] at hGF'
      unfold lowDigit at hGF'
      omega
  have he : e=2*f+fr := by
    unfold lowDigit at hFE
    omega
  have he5 : e≤5 := by omega
  have hcases := (oneSixteenAccepted% tail_e_cases)
    e a p c 1 er ar pr cr (by omega) hp (by decide)
    her har hpr hcr hEA hAP hPC hCback
  have he2 : e≤2 := by omega
  have her0 : carry e er=0 := by
    unfold carry
    omega
  have ha : a=e+8 := by
    rw [her0] at hEA
    unfold lowDigit at hEA
    omega
  have he0 : e=0 := by
    by_cases hezero : e=0
    · exact hezero
    · have hecases : e=1 ∨ e=2 := by omega
      rcases hecases with he1 | he2'
      · have ha9 : a=9 := by omega
        have har9 : carry a ar=ar := by
          rw [ha9]
          unfold carry
          omega
        have hp' : p=16+ar := by
          rw [har9,ha9] at hAP
          unfold lowDigit at hAP
          omega
        have hpr1 : carry p pr=1 := by
          unfold carry
          omega
        have hc : c=10+ar := by
          rw [hpr1] at hPC
          unfold lowDigit at hPC
          omega
        exact False.elim (ten_eleven_zero_lower_impossible
          c b cr br (by omega) (by omega) hcr hbr hCB hBback)
      · have ha10 : a=10 := by omega
        have har1 : carry a ar=1 := by
          rw [ha10]
          unfold carry
          omega
        have hp8 : p=8 := by
          rw [har1,ha10] at hAP
          simpa only [lowDigit,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod] using hAP
        have hpr0 : carry p pr=0 := by
          rw [hp8]
          unfold carry
          omega
        have hc11 : c=11 := by
          rw [hpr0,hp8] at hPC
          simpa only [lowDigit,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod] using hPC
        exact False.elim (ten_eleven_zero_lower_impossible
          c b cr br (by omega) (by omega) hcr hbr hCB hBback)
  have hf0 : f=0 := by omega
  have hfr0 : fr=0 := by omega
  have hg9 : g=9 := by
    rcases hgcases with hg9 | hg10
    · exact hg9
    · have hGF' := hGF
      rw [hg10,hf0] at hGF'
      unfold lowDigit at hGF'
      omega
  have hhr0 : hr=0 := by omega
  have hgr1 : gr=1 := by
    rw [hg9] at hGback
    unfold carry at hGback
    omega
  have ha8 : a=8 := by omega
  have har0 : carry a ar=0 := by
    rw [ha8]
    unfold carry
    omega
  have hp15 : p=15 := by
    rw [har0,ha8] at hAP
    simpa only [lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hAP
  have hpr1 : carry p pr=1 := by
    rw [hp15]
    unfold carry
    omega
  have hc9 : c=9 := by
    rw [hpr1,hp15] at hPC
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
  have hcr1 : cr=1 := by
    rw [hc9] at hCback
    unfold carry at hCback
    omega
  have hb9 : b=9 := by
    simpa only [hc9,hcr1,lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hCB
  have hbr1 : br=1 := by
    rw [hb9] at hBback
    unfold carry at hBback
    omega
  exact ⟨hh14,hg9,hf0,he0,ha8,hp15,hc9,hb9,
    hir1,hhr0,hgr1,hfr0,hcr1,hbr1⟩

theorem one_fourteen_seventh_values
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hIH : h=lowDigit 14 1+lowDigit 14 ir)
    (hHback : carry h hr=0)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 0 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 15 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    h=9 ∧ g=9 ∧ f=0 ∧ e=0 ∧ a=0 ∧ p=8 ∧ c=14 ∧ b=9 ∧
      ir=0 ∧ hr=0 ∧ gr=1 ∧ fr=0 ∧ cr=1 ∧ br=1 := by

  have _hhr_preserved := hhr
  have hh : h=9+ir := by
    unfold lowDigit at hIH
    omega
  have hback := hHback
  unfold carry at hback
  have hir0 : ir=0 := by omega
  have hh9 : h=9 := by omega
  have hhr0 : hr=0 := by omega
  have hg9 : g=9 := by
    simpa only [hh9,hhr0,lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hHG
  have hgr1 : gr=1 := by
    rw [hg9] at hGback
    unfold carry at hGback
    omega
  have hf0 : f=0 := by
    simpa only [hg9,hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  have he : e=fr := by
    rw [hf0] at hFE
    unfold lowDigit at hFE
    omega
  have he1 : e≤1 := by omega
  have her0 : carry e er=0 := by
    unfold carry
    omega
  have ha : a=e := by
    rw [her0] at hEA
    unfold lowDigit at hEA
    omega
  have har0 : carry a ar=0 := by
    unfold carry
    omega
  have hp' : p=e+8 := by
    rw [har0] at hAP
    unfold lowDigit at hAP
    omega
  have he0 : e=0 := by
    by_cases hezero : e=0
    · exact hezero
    · have heone : e=1 := by omega
      have hp9 : p=9 := by omega
      have hpr' : carry p pr=pr := by
        rw [hp9]
        unfold carry
        omega
      have hc : c=5+pr := by
        rw [hpr',hp9] at hPC
        unfold lowDigit at hPC
        omega
      have hcback := hCback
      unfold carry at hcback
      omega
  have hfr0 : fr=0 := by omega
  have ha0 : a=0 := by omega
  have hp8 : p=8 := by omega
  have hpr0 : carry p pr=0 := by
    rw [hp8]
    unfold carry
    omega
  have hc14 : c=14 := by
    rw [hpr0,hp8] at hPC
    simpa only [lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hPC
  have hb : b=8+cr := by
    rw [hc14] at hCB
    unfold lowDigit at hCB
    omega
  have hbback := hBback
  unfold carry at hbback
  have hcr1 : cr=1 := by omega
  have hb9 : b=9 := by omega
  have hbr1 : br=1 := by omega
  exact ⟨hh9,hg9,hf0,he0,ha0,hp8,hc14,hb9,
    hir0,hhr0,hgr1,hfr0,hcr1,hbr1⟩

theorem one_fourteen_eighth_impossible
    (i h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hi : 5≤i)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hIback : carry i ir=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHback : carry h hr=0)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 0 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 0 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 8 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 1+lowDigit c cr)
    (hBback : carry b br=1) : False := by

  have _hhr_preserved := hhr
  have hiCases := (oneSixteenAccepted% eighth_zero_zero_bounds)
    i h ir hr hir hIH hIback hHback
  have hi9 : i=9 := by omega
  have hir0 : ir=0 := by
    rw [hi9] at hIback
    unfold carry at hIback
    omega
  have hh9 : h=9 := by
    simpa only [hi9,hir0,lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hIH
  have hhr0 : hr=0 := by
    rw [hh9] at hHback
    unfold carry at hHback
    omega
  have hg9 : g=9 := by
    simpa only [hh9,hhr0,lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hHG
  have hgr1 : gr=1 := by
    rw [hg9] at hGback
    unfold carry at hGback
    omega
  have hf0 : f=0 := by
    simpa only [hg9,hgr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  have he : e=fr := by
    rw [hf0] at hFE
    unfold lowDigit at hFE
    omega
  have he1 : e≤1 := by omega
  have her0 : carry e er=0 := by
    unfold carry
    omega
  have ha : a=e := by
    rw [her0] at hEA
    unfold lowDigit at hEA
    omega
  have har0 : carry a ar=0 := by
    unfold carry
    omega
  have hp : p=e := by
    rw [har0] at hAP
    unfold lowDigit at hAP
    omega
  have hpr0 : carry p pr=0 := by
    unfold carry
    omega
  have hc : c=e+8 := by
    rw [hpr0] at hPC
    unfold lowDigit at hPC
    omega
  have hcback := hCback
  unfold carry at hcback
  have heone : e=1 := by omega
  have hc9 : c=9 := by omega
  have hcr1 : cr=1 := by omega
  have hb0 : b=0 := by
    simpa only [hc9,hcr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hCB
  rw [hb0] at hBback
  unfold carry at hBback
  omega

end Actual196FirstGrowingOneSixteenFourteenScalar

#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_original_fifth_reverse_one
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_sixteen_sixth_values
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_seventh_values
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_eighth_impossible
