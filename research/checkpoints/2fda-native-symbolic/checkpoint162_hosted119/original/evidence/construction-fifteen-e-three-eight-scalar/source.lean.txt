import Lean
import P196.Actual196FirstGrowingFifteenEThreeSevenScalar

/-!
Selected E3 eighth-coefficient support. The original I7=11 alternative is
retained throughout. The final successor calculation uses the SAME C/B/D/R/S
ports and does not assert an actual-orbit entrance.
-/
namespace Actual196FirstGrowingFifteenEThreeEightScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeSevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeEightAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
    (`Actual196C2BOneJZeroFirstGrowingEighthScalar ++ n.getId)))

theorem e_three_eight_first_port
    (i h r u : Nat) (hi : i<2) (hr : r<2)
    (hIH : h=lowDigit 8 1+lowDigit 8 i)
    (hHr : carry h r=u) : h=17+i ∧ u=1 := by
  have hd := (eThreeEightAccepted% small_column_digit) 8 i (by omega)
  rw [hd] at hIH
  have hh : h=17+i := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hIH
    omega
  have hc := (eThreeEightAccepted% high_column_carry) h r
    (by omega) (by omega) hr
  exact ⟨hh,hHr.symm.trans hc⟩

theorem e_three_eight_first_ports
    (i h r g s f u v : Nat)
    (hi : i<2) (hr : r<2) (hs : s<2)
    (hIH : h=lowDigit 8 1+lowDigit 8 i)
    (hHr : carry h r=u)
    (hHG : g=lowDigit h 0+lowDigit h r)
    (hGr : carry g s=v)
    (hGF : f=lowDigit g 0+lowDigit g s) :
    h=17+i ∧ u=1 ∧ g=14+2*i+r ∧ v=1 ∧
      f=8+4*i+2*r+s ∧ f≤15 := by
  obtain ⟨hh,hu⟩ := e_three_eight_first_port i h r u hi hr hIH hHr
  have hlo : 10≤h := by omega
  have hhi : h≤18 := by omega
  have hd0 := (eThreeEightAccepted% high_column_digit) h 0 hlo hhi (by decide)
  have hdr := (eThreeEightAccepted% high_column_digit) h r hlo hhi hr
  rw [hd0,hdr] at hHG
  have hg : g=14+2*i+r := by omega
  have glo : 10≤g := by omega
  have ghi : g≤18 := by omega
  have gc := (eThreeEightAccepted% high_column_carry) g s glo ghi hs
  have gd0 := (eThreeEightAccepted% high_column_digit) g 0 glo ghi (by decide)
  have gds := (eThreeEightAccepted% high_column_digit) g s glo ghi hs
  rw [gd0,gds] at hGF
  have hf : f=8+4*i+2*r+s := by omega
  exact ⟨hh,hu,hg,hGr.symm.trans gc,hf,by omega⟩

theorem e_three_eight_terminal_seventh
    (f e a p c fb er ar pr cr : Nat)
    (hfb : fb<2) (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hF : f=lowDigit 8 0+lowDigit 8 1)
    (hE : e=lowDigit f 1+lowDigit f fb)
    (hA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hC : c=lowDigit p 0+lowDigit 7 (carry p pr))
    (hCr : carry c cr=1) :
    fb=1 ∧ e=16 ∧ a=10 ∧ p=2 ∧ c=9 ∧ cr=1 := by
  by_cases hfb0 : fb=0
  · exact False.elim (e_three_seven_terminal_impossible f e a p c er ar pr cr
      her har hpr hcr hF (by simpa only [hfb0] using hE) hA hP hC hCr)
  · have hfb1 : fb=1 := by omega
    have hf : f=17 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hF
    have he : e=16 := by
      simpa only [hf,hfb1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE
    have hec := (eThreeEightAccepted% high_column_carry) e er
      (by omega) (by omega) her
    rw [hec,he] at hA
    have ha : a=10 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA
    have hac := (eThreeEightAccepted% high_column_carry) a ar
      (by omega) (by omega) har
    rw [hac,ha] at hP
    have hp : p=2 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP
    have hpc := (eThreeEightAccepted% small_column_carry) p pr (by omega) hpr
    rw [hpc,hp] at hC
    have hc : c=9 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC
    have hcr9 := (eThreeEightAccepted% nine_column_carry) cr hcr
    rw [hc,hcr9] at hCr
    exact ⟨hfb1,he,ha,hp,hc,hCr⟩

private theorem reverse_one_output_upper
    (f r e : Nat) (hf : f≤15) (hr : r<2)
    (hrev : carry f r=1)
    (hem : e=lowDigit f 1+lowDigit f r) : e≤12 := by
  have hlo := (eThreeEightAccepted% reverse_one_lower) f r hr hrev
  by_cases h9 : f=9
  · have hrc := (eThreeEightAccepted% nine_column_carry) r hr
    have hr1 : r=1 := by
      rw [h9,hrc] at hrev
      exact hrev
    have he0 : e=0 := by
      simpa only [h9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    omega
  · have hf10 : 10≤f := by omega
    have hf18 : f≤18 := by omega
    have hd1 := (eThreeEightAccepted% high_column_digit) f 1 hf10 hf18 (by decide)
    have hdr := (eThreeEightAccepted% high_column_digit) f r hf10 hf18 hr
    rw [hd1,hdr] at hem
    omega

private theorem sixteen_delay_output_bounds
    (e r a : Nat) (he : e≤12) (hr : r<2)
    (hem : a=lowDigit e 1+lowDigit 16 (carry e r)) :
    6≤a ∧ a≤15 := by
  by_cases he8 : e≤8
  · have hc := (eThreeEightAccepted% small_column_carry) e r he8 hr
    have hd := (eThreeEightAccepted% small_column_digit) e 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  · by_cases he9 : e=9
    · have hc : carry e r=r := by
        simpa only [he9] using (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 16 r
        (by decide) (by decide) hr
      rw [hc,he9,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    · have he10 : 10≤e := by omega
      have he18 : e≤18 := by omega
      have hc := (eThreeEightAccepted% high_column_carry) e r he10 he18 hr
      have hd := (eThreeEightAccepted% high_column_digit) e 1 he10 he18 (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega

private theorem ten_delay_output_upper
    (a r p : Nat) (ha : a≤15) (hr : r<2)
    (hem : p=lowDigit a 1+lowDigit 10 (carry a r)) : p≤9 := by
  by_cases ha8 : a≤8
  · have hc := (eThreeEightAccepted% small_column_carry) a r ha8 hr
    have hd := (eThreeEightAccepted% small_column_digit) a 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  · by_cases ha9 : a=9
    · have hc : carry a r=r := by
        simpa only [ha9] using (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 10 r
        (by decide) (by decide) hr
      rw [hc,ha9,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    · have ha10 : 10≤a := by omega
      have ha18 : a≤18 := by omega
      have hc := (eThreeEightAccepted% high_column_carry) a r ha10 ha18 hr
      have hd := (eThreeEightAccepted% high_column_digit) a 1 ha10 ha18 (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega

private theorem two_delay_output_upper
    (p r c : Nat) (hp : p≤9) (hr : r<2)
    (hem : c=lowDigit p 0+lowDigit 2 (carry p r)) : c≤12 := by
  by_cases hp8 : p≤8
  · have hc := (eThreeEightAccepted% small_column_carry) p r hp8 hr
    have hd := (eThreeEightAccepted% small_column_digit) p 0 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  · have hp9 : p=9 := by omega
    have hc : carry p r=r := by
      simpa only [hp9] using (eThreeEightAccepted% nine_column_carry) r hr
    have hd := (eThreeEightAccepted% small_column_digit) 2 r (by omega)
    rw [hc,hp9,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega

theorem e_three_eight_terminal_eighth_bound
    (f e a p c fr er ar pr cr : Nat)
    (hf : f≤15) (hfr : fr<2) (her : er<2) (har : ar<2)
    (hpr : pr<2) (hcr : cr<2)
    (hFr : carry f fr=1)
    (hE : e=lowDigit f 1+lowDigit f fr)
    (hA : a=lowDigit e 1+lowDigit 16 (carry e er))
    (hP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hC : c=lowDigit p 0+lowDigit 2 (carry p pr))
    (hCr : carry c cr=1) : e≤12 ∧ 6≤a ∧ a≤15 ∧ p≤9 ∧ 9≤c ∧ c≤12 := by
  have he := reverse_one_output_upper f fr e hf hfr hFr hE
  obtain ⟨ha6,ha15⟩ := sixteen_delay_output_bounds e er a he her hA
  have hp := ten_delay_output_upper a ar p ha15 har hP
  have hc := two_delay_output_upper p pr c hp hpr hC
  have hc9 := (eThreeEightAccepted% reverse_one_lower) c cr hcr hCr
  exact ⟨he,ha6,ha15,hp,hc9,hc⟩

theorem middle_two_nongrowing_reverse_zero
    (x b d cr br dr rb rd : Nat)
    (hx : x=10 ∨ x=11) (hcr : cr<2) (hbr : br<2) (hdr : dr<2)
    (hB : b=lowDigit x 0+lowDigit x cr) (hBr : carry b br=rb)
    (hD : d=lowDigit b 1+lowDigit b br) (hDr : carry d dr=rd) :
    rb=0 ∧ rd=0 := by
  have hxlo : 10≤x := by rcases hx with hx | hx <;> omega
  have hxhi : x≤11 := by rcases hx with hx | hx <;> omega
  have hd0 := (eThreeEightAccepted% high_column_digit) x 0 hxlo (by omega) (by decide)
  have hdr' := (eThreeEightAccepted% high_column_digit) x cr hxlo (by omega) hcr
  rw [hd0,hdr'] at hB
  have hb : b≤3 := by omega
  have hbc := (eThreeEightAccepted% small_column_carry) b br (by omega) hbr
  have hbd1 := (eThreeEightAccepted% small_column_digit) b 1 (by omega)
  have hbdr := (eThreeEightAccepted% small_column_digit) b br (by omega)
  rw [hbd1,hbdr] at hD
  have hd : d≤8 := by omega
  have hdc := (eThreeEightAccepted% small_column_carry) d dr hd hdr
  exact ⟨hBr.symm.trans hbc,hDr.symm.trans hdc⟩

theorem ten_twelve_nongrowing_reverse_zero
    (x b cr br rb : Nat) (hx : 10≤x) (hx12 : x≤12)
    (hcr : cr<2) (hbr : br<2)
    (hB : b=lowDigit x 0+lowDigit x cr) (hBr : carry b br=rb) : rb=0 := by
  have hd0 := (eThreeEightAccepted% high_column_digit) x 0 hx (by omega) (by decide)
  have hdr := (eThreeEightAccepted% high_column_digit) x cr hx (by omega) hcr
  rw [hd0,hdr] at hB
  have hb : b≤5 := by omega
  have hbc := (eThreeEightAccepted% small_column_carry) b br (by omega) hbr
  exact hBr.symm.trans hbc

#print axioms e_three_eight_first_port
#print axioms e_three_eight_first_ports
#print axioms e_three_eight_terminal_seventh
#print axioms e_three_eight_terminal_eighth_bound
#print axioms middle_two_nongrowing_reverse_zero
#print axioms ten_twelve_nongrowing_reverse_zero
end Actual196FirstGrowingFifteenEThreeEightScalar
