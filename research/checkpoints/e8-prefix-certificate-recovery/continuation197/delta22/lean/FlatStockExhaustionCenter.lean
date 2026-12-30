import P196.Foundations.LychrelDigitSums

/-! Exact original two-step center values at a flat boundary mismatch.
The hypotheses describe the two- or three-cell source window and the
SAME actual clocks 0,1. Connecting a cap-length exhaustion event to this
boundary mismatch is a separate interface. No later regeneration or
actual196 conclusion is asserted. -/
namespace NeutralNineCap.FlatStockExhaustionCenter
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- A flat mismatch at a two-cell source stock produces the equal
13/13 or 5/5 middle pair. The following original growing step has odd
center8 or10, irrespective of the other inward carries. -/
theorem two_cell_flat_mismatch_then_growth
    (k : Nat) (q : Nat→Nat) (c : Nat)
    (hAd : Admissible (2*k+2) q) (hc : c=6 ∨ c=12)
    (hcell : q k=c)
    (hflat : carry q (2*k+2)=0)
    (hbad : carry q k≠c/10)
    (hgrow : carry (nextColumns q (2*k+2)) (2*k+2)=1) :
    let Q:=nextColumns q (2*k+2)
    let R:=nextColumns Q (2*k+2)
    nextWidth q (2*k+2)=2*k+2 ∧
    nextWidth Q (2*k+2)=2*k+3 ∧
    ((c=6 ∧ Q k=13 ∧ Q (k+1)=13 ∧ R (k+1)=8) ∨
     (c=12 ∧ Q k=5 ∧ Q (k+1)=5 ∧ R (k+1)=10)) := by
  let Q:=nextColumns q (2*k+2)
  let R:=nextColumns Q (2*k+2)
  change nextWidth q (2*k+2)=2*k+2 ∧
    nextWidth Q (2*k+2)=2*k+3 ∧
    ((c=6 ∧ Q k=13 ∧ Q (k+1)=13 ∧ R (k+1)=8) ∨
     (c=12 ∧ Q k=5 ∧ Q (k+1)=5 ∧ R (k+1)=10))
  have he:=carry_bounded q (2*k+2) hAd.2.2.1 k (by omega)
  have hm:=(odd_center_carry q k)
  rw [show 2*k+1-k=k+1 by omega,hcell] at hm
  have hreset : carry q (k+1)=c/10 := by
    rcases hc with rfl|rfl <;> omega
  have hwidth : nextWidth q (2*k+2)=2*k+2 := by
    simp [nextWidth,hflat]
  have hwidthQ : nextWidth Q (2*k+2)=2*k+3 := by
    change nextWidth (nextColumns q (2*k+2)) (2*k+2)=2*k+3
    simp [nextWidth,hgrow]
  have hAQ : Admissible (2*k+2) Q := by
    simpa only [hwidth] using NormalizationBridge.admissible_next q (2*k+2) hAd
  have hpair : Q (k+1)=Q k := by
    have h:=hAQ.2.2.2.1 k (by omega)
    rw [show 2*k+2-1-k=k+1 by omega] at h
    exact h.symm
  have hQ : Q k=(c+carry q k)%10+(c+c/10)%10 := by
    have h:=folded_emission_no_overflow q (2*k+2) k (by omega)
      hAd.2.2.2.1 hflat
    simpa only [show 2*k+2-1-k=k+1 by omega,hcell,hreset] using h
  have hQcarry:=carry_bounded Q (2*k+2) hAQ.2.2.1 k (by omega)
  have hg : carry Q (2*(k+1))=1 := by
    simpa only [show 2*(k+1)=2*k+2 by omega] using hgrow
  have hR:=even_center_overflow Q (k+1) hg
  rw [show 2*(k+1)=2*k+2 by omega] at hR
  have hRformula : R (k+1)=2*((Q (k+1)+carry Q (k+1))%10) := by
    simpa only [extended,if_pos (show k+1<2*k+2 by omega),output] using hR
  refine ⟨hwidth,hwidthQ,?_⟩
  rcases hc with rfl|rfl
  · have hQk : Q k=13 := by omega
    have hQk1 : Q (k+1)=13 := hpair.trans hQk
    have hcarry : carry Q (k+1)=1 := by
      change (Q k+carry Q k)/10=1
      rw [hQk]
      omega
    have hr : R (k+1)=8 := by
      simpa only [hQk1,hcarry] using hRformula
    exact Or.inl ⟨rfl,hQk,hQk1,hr⟩
  · have hQk : Q k=5 := by omega
    have hQk1 : Q (k+1)=5 := hpair.trans hQk
    have hcarry : carry Q (k+1)=0 := by
      change (Q k+carry Q k)/10=0
      rw [hQk]
      omega
    have hr : R (k+1)=10 := by
      simpa only [hQk1,hcarry] using hRformula
    exact Or.inr ⟨rfl,hQk,hQk1,hr⟩

/-- A flat mismatch at a three-cell source stock leaves one central
12 or6, between equal13 or5. The following original growing step has
equal central pair7 or11. The actual center carries are derived. -/
theorem three_cell_flat_mismatch_then_growth
    (k : Nat) (q : Nat→Nat) (c : Nat)
    (hAd : Admissible (2*k+3) q) (hc : c=6 ∨ c=12)
    (hcell : q k=c) (hcenter : q (k+1)=c)
    (hflat : carry q (2*k+3)=0)
    (hbad : carry q k≠c/10)
    (hgrow : carry (nextColumns q (2*k+3)) (2*k+3)=1) :
    let Q:=nextColumns q (2*k+3)
    let R:=nextColumns Q (2*k+3)
    nextWidth q (2*k+3)=2*k+3 ∧
    nextWidth Q (2*k+3)=2*k+4 ∧
    ((c=6 ∧ Q k=13 ∧ Q (k+1)=12 ∧ Q (k+2)=13 ∧
       R (k+1)=7 ∧ R (k+2)=7) ∨
     (c=12 ∧ Q k=5 ∧ Q (k+1)=6 ∧ Q (k+2)=5 ∧
       R (k+1)=11 ∧ R (k+2)=11)) := by
  let Q:=nextColumns q (2*k+3)
  let R:=nextColumns Q (2*k+3)
  change nextWidth q (2*k+3)=2*k+3 ∧
    nextWidth Q (2*k+3)=2*k+4 ∧
    ((c=6 ∧ Q k=13 ∧ Q (k+1)=12 ∧ Q (k+2)=13 ∧
       R (k+1)=7 ∧ R (k+2)=7) ∨
     (c=12 ∧ Q k=5 ∧ Q (k+1)=6 ∧ Q (k+2)=5 ∧
       R (k+1)=11 ∧ R (k+2)=11))
  have he:=carry_bounded q (2*k+3) hAd.2.2.1 k (by omega)
  have hm:=odd_center_carry q k
  rw [show 2*k+1-k=k+1 by omega,hcell] at hm
  have hreset : carry q (k+1)=c/10 := by
    rcases hc with rfl|rfl <;> omega
  have hm2:=odd_center_carry q (k+1)
  rw [show 2*(k+1)+1-(k+1)=k+2 by omega,hcenter,hreset] at hm2
  have hreset2 : carry q (k+2)=c/10 := by
    rcases hc with rfl|rfl <;> exact hm2
  have hwidth : nextWidth q (2*k+3)=2*k+3 := by
    simp [nextWidth,hflat]
  have hwidthQ : nextWidth Q (2*k+3)=2*k+4 := by
    change nextWidth (nextColumns q (2*k+3)) (2*k+3)=2*k+4
    simp [nextWidth,hgrow]
  have hAQ : Admissible (2*k+3) Q := by
    simpa only [hwidth] using NormalizationBridge.admissible_next q (2*k+3) hAd
  have hpairQ : Q (k+2)=Q k := by
    have h:=hAQ.2.2.2.1 k (by omega)
    rw [show 2*k+3-1-k=k+2 by omega] at h
    exact h.symm
  have hQ : Q k=(c+carry q k)%10+(c+c/10)%10 := by
    have h:=folded_emission_no_overflow q (2*k+3) k (by omega)
      hAd.2.2.2.1 hflat
    simpa only [show 2*k+3-1-k=k+2 by omega,hcell,hreset2] using h
  have hf : carry q (2*(k+1)+1)=0 := by
    simpa only [show 2*(k+1)+1=2*k+3 by omega] using hflat
  have hQmid : Q (k+1)=2*((c+c/10)%10) := by
    have h:=odd_center_no_overflow q (k+1) hf
    simpa only [show 2*(k+1)+1=2*k+3 by omega,hcenter,hreset] using h
  have hQcarry:=carry_bounded Q (2*k+3) hAQ.2.2.1 k (by omega)
  have hg : carry Q (2*(k+1)+1)=1 := by
    simpa only [show 2*(k+1)+1=2*k+3 by omega] using hgrow
  have hR:=odd_center_overflow Q (k+1) hg
  rw [show 2*(k+1)+1=2*k+3 by omega,
    show k+1+1=k+2 by omega] at hR
  have hRformula : R (k+1)=
      (Q (k+1)+carry Q (k+1))%10+
      (Q (k+2)+carry Q (k+2))%10 := by
    simpa only [extended,if_pos (show k+2<2*k+3 by omega),output] using hR
  have hAR : Admissible (2*k+4) R := by
    simpa only [hwidthQ] using NormalizationBridge.admissible_next Q (2*k+3) hAQ
  have hpairR : R (k+2)=R (k+1) := by
    have h:=hAR.2.2.2.1 (k+1) (by omega)
    rw [show 2*k+4-1-(k+1)=k+2 by omega] at h
    exact h.symm
  refine ⟨hwidth,hwidthQ,?_⟩
  rcases hc with rfl|rfl
  · have hQk : Q k=13 := by omega
    have hQmid' : Q (k+1)=12 := hQmid
    have hQright : Q (k+2)=13 := hpairQ.trans hQk
    have hcarry : carry Q (k+1)=1 := by
      change (Q k+carry Q k)/10=1
      rw [hQk]
      omega
    have hcarry2 : carry Q (k+2)=1 := by
      change (Q (k+1)+carry Q (k+1))/10=1
      rw [hQmid',hcarry]
    have hr : R (k+1)=7 := by
      simpa only [hQmid',hcarry,hQright,hcarry2] using hRformula
    exact Or.inl ⟨rfl,hQk,hQmid',hQright,hr,hpairR.trans hr⟩
  · have hQk : Q k=5 := by omega
    have hQmid' : Q (k+1)=6 := hQmid
    have hQright : Q (k+2)=5 := hpairQ.trans hQk
    have hcarry : carry Q (k+1)=0 := by
      change (Q k+carry Q k)/10=0
      rw [hQk]
      omega
    have hcarry2 : carry Q (k+2)=0 := by
      change (Q (k+1)+carry Q (k+1))/10=0
      rw [hQmid',hcarry]
    have hr : R (k+1)=11 := by
      simpa only [hQmid',hcarry,hQright,hcarry2] using hRformula
    exact Or.inr ⟨rfl,hQk,hQmid',hQright,hr,hpairR.trans hr⟩

#print axioms two_cell_flat_mismatch_then_growth
#print axioms three_cell_flat_mismatch_then_growth
end NeutralNineCap.FlatStockExhaustionCenter
