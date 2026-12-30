import P196.DigitCarry.RunDynamics.BandBudgets.Cores

/-! REPORT210 section5.2. The extra saved boundary cells are obtained from
the actual first successor's reset carries. The exterior may contain nines. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open PaperBandBudgets OverflowCarryNormalization CarryHistory
open NormalizationBridge

def Eligible (s : Nat) : Prop := s≠4 ∧ s≠9 ∧ s≠14
instance (s : Nat) : Decidable (Eligible s) := by unfold Eligible; infer_instance

theorem endpoint_reset (s u e : Nat) (hs : s≤18) (he : Eligible s)
    (hu : u≤1) (hb : e≤1) :
    (F s+u-kap s+e)/10=kap (F s) := by
  have h : ∀ s : Fin 19, ∀ u e : Fin 2, Eligible s.val →
      (F s.val+u.val-kap s.val+e.val)/10=kap (F s.val) := by decide
  exact h ⟨s,by omega⟩ ⟨u,by omega⟩ ⟨e,by omega⟩ he

theorem first_endpoint (q : Nat→Nat) (L a b s : Nat)
    (ha : Admissible L q) (hab : a+1<b) (hb : b≤L)
    (hr : Band q a b s) (hn : s≠9) (hg : carry q L=0) :
    nextColumns q L a=F s+carry q a-kap s := by
  have hs : s≤18 := by simpa only [hr a (by omega) (by omega)] using ha.2.2.1 a (by omega)
  have hx:=carry_bounded q L ha.2.2.1 a (by omega)
  have hy:=carry_bounded q L ha.2.2.1 (L-b) (by omega)
  have hh:=reflected_run_no_overflow q L a b s ha (by omega) hb hr hg a (by omega) (by omega)
  rw [runDigit_regular s _ hs hn hx,runDigit_regular s _ hs hn hy] at hh
  simp only [if_true,if_neg (by omega : a+1≠b),Int.add_zero,runDefect] at hh
  rw [kappa_regular s _ hs hn hx] at hh
  have hf : F s=2*base s := rfl
  omega

/-- Every cut after the first boundary of the original run has already
reset in the first successor, including the cuts needed at both protected ends. -/
theorem first_successor_carry (q : Nat→Nat) (L a b s i : Nat)
    (ha : Admissible L q) (hab : a+2<b) (hb : b≤L)
    (hr : Band q a b s) (he : Eligible s) (hg : carry q L=0)
    (hi : a<i) (hj : i<b) :
    carry (nextColumns q L) i=kap (F s) := by
  have hs : s≤18 := by simpa only [hr a (by omega) (by omega)] using ha.2.2.1 a (by omega)
  have hq : Admissible L (nextColumns q L) := by
    have hh:=admissible_next q L ha
    simpa only [nextWidth,hg,if_true] using hh
  have hx:=carry_bounded q L ha.2.2.1 a (by omega)
  rw [carry_pred _ i (by omega)]
  by_cases hia : i-1=a
  · rw [hia,first_endpoint q L a b s ha (by omega) hb hr he.2.1 hg]
    exact endpoint_reset s _ _ hs he hx
      (carry_bounded _ L hq.2.2.1 a (by omega))
  · have hc:=protected_step q L a b s ha (by omega) hb hr he.2.1
    rw [hg,Nat.add_zero] at hc
    rw [hc (i-1) (by omega) (by omega)]
    exact reset_arithmetic (F s) _ (F_regular s hs he.2.1).1
      (F_regular s hs he.2.1).2.1
      (carry_bounded _ L hq.2.2.1 (i-1) (by omega))

/-- Two actual nonoverflow steps retain `[a+1,b-1)`, rather than the
generic `[a+2,b-2)`. No hypothesis on exterior reset symbols is used. -/
theorem paired_step (q : Nat→Nat) (L a b s : Nat)
    (ha : Admissible L q) (hab : a+2<b) (hb : b≤L)
    (hr : Band q a b s) (he : Eligible s)
    (h0 : carry q L=0) (h1 : carry (nextColumns q L) L=0) :
    Band (nextColumns (nextColumns q L) L) (a+1) (b-1) (F (F s)) := by
  have hs : s≤18 := by simpa only [hr a (by omega) (by omega)] using ha.2.2.1 a (by omega)
  have hq : Admissible L (nextColumns q L) := by
    have hh:=admissible_next q L ha
    simpa only [nextWidth,h0,if_true] using hh
  have hm:=band_mirror q L a b s ha hb hr
  have hc:=protected_step q L a b s ha (by omega) hb hr he.2.1
  rw [h0,Nat.add_zero] at hc
  intro i hi hj
  have hl:=first_successor_carry q L a b s i ha hab hb hr he h0 (by omega) (by omega)
  have hh:=first_successor_carry q L (L-b) (L-a) s (L-1-i)
    ha (by omega) (by omega) hm he h0 (by omega) (by omega)
  rw [next_no_overflow _ L i hq h1 (by omega),hc i hi hj,hl,hh]
  have hx:=(F_regular s hs he.2.1)
  have heq:=(reset_pair_iff (F s) (kap (F s)) (kap (F s)) hx.1 hx.2.1
    (kap_bit _) (kap_bit _)).mpr ⟨rfl,rfl⟩
  exact heq

end PaperSharpReserves
