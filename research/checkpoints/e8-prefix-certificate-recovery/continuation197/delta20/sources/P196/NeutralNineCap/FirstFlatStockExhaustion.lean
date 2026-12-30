import P196.NeutralNineCap.FlatStockExhaustionCenter
import P196.NeutralNineCap.UnboundedTrimActualRows
import P196.Drafts.ResidualFive.BoundaryRawTrimBridges.TrimBridge
import Lean.PrivateName

/-! A flat loss of the original two-reset-cell stock cannot recover
the6/12 center at the immediately following growing step. The boundary
mismatch is derived from the exact original cap trim and reserve loss.
No claim is made about a later regenerated stock or actual196 entry. -/
namespace NeutralNineCap.FirstFlatStockExhaustion
open DecimalDigits FoldedDecimal
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.UnboundedTrimActualRows
open NeutralNineCap.FlatStockExhaustionCenter
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "originalLossMirrorMiddle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_middle))
macro "originalLossMirrorPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_prefix))
macro "originalLossPrefixTrim" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.prefix_of_trim))
macro "originalLossSliceGetD" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.slice_getD))
macro "originalLossResetCarry" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.one_stock_reset_carry))

macro "originalLossNormalizeReverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.ActualLocalResetCap
    `NeutralNineCap.ActualLocalResetCap.normalize_reverse))

/-- At a flat loss of two reset cells, the computed successor cap clock
still equals the actual original successor carry, including stock0. -/
theorem first_flat_stock_exhaustion_clock
    (B : List Nat) (c m : Nat) (hc : c=6 ∨ c=12) (hm : 2≤m)
    (hAd : Admissible (2*B.length+m) (mirrorRow B c m))
    (hflat : carry (mirrorRow B c m) (2*B.length+m)=0)
    (hlose : 2*B.length+m-2*(Charge.step c B).2.length<2) :
    let W:=2*B.length+m
    let q:=mirrorRow B c m
    let Q:=nextColumns q W
    let C:=(Charge.step c B).2
    let d:=(Charge.step c B).1
    C.length=B.length+1 ∧ (m=2 ∨ m=3) ∧
    carry q B.length≠c/10 ∧
    (Charge.normalize C.reverse (if d<9 then 0 else 1)).2=carry Q W := by
  let W:=2*B.length+m
  let q:=mirrorRow B c m
  let Q:=nextColumns q W
  let C:=(Charge.step c B).2
  let d:=(Charge.step c B).1
  change C.length=B.length+1 ∧ (m=2 ∨ m=3) ∧
    carry q B.length≠c/10 ∧
    (Charge.normalize C.reverse (if d<9 then 0 else 1)).2=carry Q W
  change W-2*C.length<2 at hlose
  have ht:=one_stock_transfer B c m hc hm hAd
  simp only [hflat,Nat.add_zero] at ht
  obtain ⟨_,hphase,_,hlen,hbalance,_,hAQ0,_,hread0⟩:=ht
  have hlen' : C.length≤B.length+1:=hlen
  have hbalance' : W-2*C.length=m-2+2*(B.length+1-C.length):=hbalance
  have hC : C.length=B.length+1 := by omega
  have hm23 : m=2 ∨ m=3 := by omega
  have hAQ : Admissible W Q:=hAQ0
  have hphase' : d=6 ∨ d=12:=hphase
  have hread : ∀ i,i<W→Q i=mirrorRow C d (W-2*C.length) i:=hread0
  have hk : B.length+1<W := by dsimp only [W]; omega
  have hfirst : q B.length=c :=
    originalLossMirrorMiddle B c m B.length (by omega) (by omega)
  have hsecond : q (B.length+1)=c :=
    originalLossMirrorMiddle B c m (B.length+1) (by omega) (by omega)
  have hpB : rowSlice q 0 B.length=B:=originalLossMirrorPrefix B c m
  have hlocal:=actual_local_reset_cap_step W q hAd B.length c hk hc hfirst hsecond
  rw [hpB] at hlocal
  have hd : d=2*(c-9*(c/10)):=congrArg Prod.fst hlocal
  have htrim : Charge.trim d (rowSlice Q 0 (B.length+1))=C := by
    change Charge.trim (Charge.step c B).1 (rowSlice Q 0 (B.length+1))=
      (Charge.step c B).2
    rw [hlocal]
  have hp:=originalLossPrefixTrim Q (B.length+1) d C htrim
  have hp' : rowSlice Q 0 (B.length+1)=C := by
    simpa only [hC,Nat.sub_self,List.replicate_zero,List.append_nil] using hp
  have hpC : rowSlice Q 0 C.length=C := by simpa only [hC] using hp'
  have hget : C.getD B.length 0=Q B.length := by
    have h:=congrArg (fun w : List Nat=>w.getD B.length 0) hp'
    rw [originalLossSliceGetD Q 0 (B.length+1) B.length (by omega)] at h
    simpa only [Nat.zero_add] using h.symm
  have hterm : C.getLast?≠some d := by
    have h:=Agent19.TwoStep.trim_last d (rowSlice Q 0 (B.length+1))
    change (Charge.trim d (rowSlice Q 0 (B.length+1))).getLast?≠some d at h
    rw [htrim] at h
    exact h
  have hik : B.length<C.length := by omega
  have hElem : C[B.length]'hik=Q B.length := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hik] using hget
  have hlast : C.getLast?=some (Q B.length) := by
    rw [List.getLast?_eq_getElem?,hC,
      show B.length+1-1=B.length by omega,
      List.getElem?_eq_getElem hik,hElem]
  have hother : q (W-2-B.length)=c := by
    exact originalLossMirrorMiddle B c m (W-2-B.length)
      (by dsimp only [W]; omega) (by dsimp only [W]; omega)
  have hcr : carry q (W-1-B.length)=c/10 := by
    have h:=originalLossResetCarry W q hAd c (W-2-B.length)
      (by dsimp only [W]; omega) hc hother
    simpa only [show W-2-B.length+1=W-1-B.length by omega] using h
  have hQ : Q B.length=(c+carry q B.length)%10+(c+c/10)%10 := by
    have h:=folded_emission_no_overflow q W B.length (by omega)
      hAd.2.2.2.1 hflat
    simpa only [hfirst,hcr] using h
  have hbad : carry q B.length≠c/10 := by
    intro hgood
    apply hterm
    rw [hlast]
    apply congrArg some
    rcases hc with rfl|rfl <;> simpa only [hgood,hd] using hQ
  have hclock :
      (Charge.normalize C.reverse (if d<9 then 0 else 1)).2=carry Q W := by
    rcases hm23 with hm2|hm3
    · have he:=carry_bounded q W hAd.2.2.1 B.length (by omega)
      have hqe:=carry_bounded Q W hAQ.2.2.1 B.length (by omega)
      have hseed : carry Q (W-C.length)=(if d<9 then 0 else 1) := by
        rw [show W-C.length=B.length+1 by dsimp only [W]; omega]
        change (Q B.length+carry Q B.length)/10=(if d<9 then 0 else 1)
        rcases hc with rfl|rfl
        · have hv : Q B.length=13 := by omega
          have hd12 : d=12:=hd
          rw [hv,hd12]
          change (13+carry Q B.length)/10=1
          omega
        · have hv : Q B.length=5 := by omega
          have hd6 : d=6:=hd
          rw [hv,hd6]
          change (5+carry Q B.length)/10=0
          omega
      have hnorm:=originalLossNormalizeReverse Q W C.length
        (by dsimp only [W]; omega) hAQ.2.2.2.1
      rw [hpC,hseed] at hnorm
      exact congrArg Prod.snd hnorm
    · have hstock : W-2*C.length=1 := by dsimp only [W]; omega
      have hkC : C.length<W := by dsimp only [W]; omega
      have hcellQ : Q C.length=d := by
        exact (hread C.length hkC).trans
          (originalLossMirrorMiddle C d (W-2*C.length) C.length
            (Nat.le_refl _) (by omega))
      have h:=actual_local_reset_clock W Q hAQ C.length d hkC hphase' hcellQ
      simpa only [hpC] using h
  exact ⟨hC,hm23,hbad,hclock⟩

/-- Computed next growth is transported to the SAME actual row by the
previous theorem. The resulting defect is immediate only. -/
theorem first_flat_stock_exhaustion_then_growth
    (B : List Nat) (c m : Nat) (hc : c=6 ∨ c=12) (hm : 2≤m)
    (hAd : Admissible (2*B.length+m) (mirrorRow B c m))
    (hflat : carry (mirrorRow B c m) (2*B.length+m)=0)
    (hlose : 2*B.length+m-2*(Charge.step c B).2.length<2)
    (hgrow : (Charge.normalize (Charge.step c B).2.reverse
      (if (Charge.step c B).1<9 then 0 else 1)).2=1) :
    let W:=2*B.length+m
    let q:=mirrorRow B c m
    let Q:=nextColumns q W
    let R:=nextColumns Q W
    carry Q W=1 ∧ (Charge.step c B).2.length=B.length+1 ∧
    ((m=2 ∧ ((c=6 ∧ R (B.length+1)=8) ∨
             (c=12 ∧ R (B.length+1)=10))) ∨
     (m=3 ∧ ((c=6 ∧ R (B.length+1)=7 ∧ R (B.length+2)=7) ∨
             (c=12 ∧ R (B.length+1)=11 ∧ R (B.length+2)=11)))) := by
  let W:=2*B.length+m
  let q:=mirrorRow B c m
  let Q:=nextColumns q W
  let R:=nextColumns Q W
  change carry Q W=1 ∧ (Charge.step c B).2.length=B.length+1 ∧
    ((m=2 ∧ ((c=6 ∧ R (B.length+1)=8) ∨
             (c=12 ∧ R (B.length+1)=10))) ∨
     (m=3 ∧ ((c=6 ∧ R (B.length+1)=7 ∧ R (B.length+2)=7) ∨
             (c=12 ∧ R (B.length+1)=11 ∧ R (B.length+2)=11))))
  obtain ⟨hC,hm23,hbad,hclock⟩:=
    first_flat_stock_exhaustion_clock B c m hc hm hAd hflat hlose
  have hg : carry Q W=1:=hclock.symm.trans hgrow
  have hfirst : q B.length=c :=
    originalLossMirrorMiddle B c m B.length (by omega) (by omega)
  have hsecond : q (B.length+1)=c :=
    originalLossMirrorMiddle B c m (B.length+1) (by omega) (by omega)
  refine ⟨hg,hC,?_⟩
  rcases hm23 with hm2|hm3
  · subst m
    have h:=two_cell_flat_mismatch_then_growth B.length q c
      hAd hc hfirst hflat hbad hg
    obtain ⟨_,_,hcases⟩:=h
    refine Or.inl ⟨rfl,?_⟩
    rcases hcases with ⟨hc6,_,_,hr⟩ | ⟨hc12,_,_,hr⟩
    · exact Or.inl ⟨hc6,hr⟩
    · exact Or.inr ⟨hc12,hr⟩
  · subst m
    have h:=three_cell_flat_mismatch_then_growth B.length q c
      hAd hc hfirst hsecond hflat hbad hg
    obtain ⟨_,_,hcases⟩:=h
    refine Or.inr ⟨rfl,?_⟩
    rcases hcases with ⟨hc6,_,_,_,hr,hr'⟩ | ⟨hc12,_,_,_,hr,hr'⟩
    · exact Or.inl ⟨hc6,hr,hr'⟩
    · exact Or.inr ⟨hc12,hr,hr'⟩

#print axioms first_flat_stock_exhaustion_clock
#print axioms first_flat_stock_exhaustion_then_growth
end NeutralNineCap.FirstFlatStockExhaustion
