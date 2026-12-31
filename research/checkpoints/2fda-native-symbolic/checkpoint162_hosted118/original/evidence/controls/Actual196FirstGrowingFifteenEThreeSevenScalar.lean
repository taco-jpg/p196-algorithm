import Lean
import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar

/-!
Scalar support for excluding the selected I7=11, I8=7 alternative.
The accepted digit and carry utilities are referenced by exact private names.
No actual-orbit entrance or independent predecessor enumeration is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeSevenScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeSevenAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
    (`Actual196C2BOneJZeroFirstGrowingEighthScalar ++ n.getId)))

theorem e_three_seven_first_port
    (i h r v : Nat) (hi : i<2) (hr : r<2)
    (hem : h=lowDigit 7 1+lowDigit 7 i)
    (hrev : carry h r=v) : h=15+i ∧ v=1 := by
  have hd := (eThreeSevenAccepted% small_column_digit) 7 i (by omega)
  rw [hd] at hem
  have hh : h=15+i := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  have hc := (eThreeSevenAccepted% high_column_carry) h r
    (by omega) (by omega) hr
  exact ⟨hh,hrev.symm.trans hc⟩

theorem e_three_seven_later_ports
    (h g f i r s t v w : Nat)
    (hi : i<2) (hr : r<2) (hs : s<2) (ht : t<2)
    (hh : h=15+i)
    (hHG : g=lowDigit h 0+lowDigit h r)
    (hGr : carry g s=v)
    (hGF : f=lowDigit g 0+lowDigit g s)
    (hFr : carry f t=w) :
    v=1 ∧ w=0 ∧ g=10+2*i+r ∧ f=4*i+2*r+s := by
  have hhlo : 10≤h := by omega
  have hhhi : h≤18 := by omega
  have hd0 := (eThreeSevenAccepted% high_column_digit) h 0
    hhlo hhhi (by decide)
  have hdr := (eThreeSevenAccepted% high_column_digit) h r hhlo hhhi hr
  rw [hd0,hdr] at hHG
  have hg : g=10+2*i+r := by omega
  have hglo : 10≤g := by omega
  have hghi : g≤18 := by omega
  have hgc := (eThreeSevenAccepted% high_column_carry) g s hglo hghi hs
  have hgd0 := (eThreeSevenAccepted% high_column_digit) g 0
    hglo hghi (by decide)
  have hgds := (eThreeSevenAccepted% high_column_digit) g s hglo hghi hs
  rw [hgd0,hgds] at hGF
  have hf : f=4*i+2*r+s := by omega
  have hf8 : f≤8 := by omega
  have hfc := (eThreeSevenAccepted% small_column_carry) f t hf8 ht
  exact ⟨hGr.symm.trans hgc,hFr.symm.trans hfc,hg,hf⟩

theorem e_three_seven_terminal_impossible
    (f e a p c er ar pr cr : Nat)
    (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hF : f=lowDigit 8 0+lowDigit 8 1)
    (hE : e=lowDigit f 1+lowDigit f 0)
    (hA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hC : c=lowDigit p 0+lowDigit 7 (carry p pr))
    (hCr : carry c cr=1) : False := by
  have hf : f=17 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hF
  have he : e=15 := by
    simpa only [hf,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE
  have hec := (eThreeSevenAccepted% high_column_carry) e er
    (by omega) (by omega) her
  have hed := (eThreeSevenAccepted% high_column_digit) e 0
    (by omega) (by omega) (by decide)
  rw [hec,hed] at hA
  have ha : a=9 := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hA
    omega
  have hac : carry a ar=ar := by
    simpa only [ha] using (eThreeSevenAccepted% nine_column_carry) ar har
  have hd10 := (eThreeSevenAccepted% high_column_digit) 10 ar
    (by decide) (by decide) har
  rw [hac,ha,hd10] at hP
  have hp : p=ar := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hP
    omega
  have hpc := (eThreeSevenAccepted% small_column_carry) p pr (by omega) hpr
  have hpd := (eThreeSevenAccepted% small_column_digit) p 0 (by omega)
  rw [hpc,hpd] at hC
  have hc8 : c≤8 := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hC
    omega
  have hcz := (eThreeSevenAccepted% small_column_carry) c cr hc8 hcr
  exact Nat.one_ne_zero (hCr.symm.trans hcz)

#print axioms e_three_seven_first_port
#print axioms e_three_seven_later_ports
#print axioms e_three_seven_terminal_impossible
end Actual196FirstGrowingFifteenEThreeSevenScalar
