import P196.Foundations.LychrelDigitSums

/-! The one-cell residue after a growing stock exhaustion.
An actual flat/growing continuation cannot preserve the nominal6/12
center twice when the initial canonical neighbor satisfies the actual
growing-image terminal guard. The next clocks remain actual hypotheses;
no cap-clock or later regeneration assumption is inserted. -/
namespace NeutralNineCap.GrowingStockExhaustionCenter
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem flat_neighbor_equations
    (k : Nat) (q : Nat→Nat) (c : Nat) (hk : 0<k)
    (hAd : Admissible (2*k+1) q) (hc : c=6 ∨ c=12)
    (hcenter : q k=c) (hflat : carry q (2*k+1)=0) :
    carry q (k-1)≤1 ∧ carry q k≤1 ∧
    carry q k=(q (k-1)+carry q (k-1))/10 ∧
    nextColumns q (2*k+1) k=2*((c+carry q k)%10) ∧
    nextColumns q (2*k+1) (k-1)=
      (q (k-1)+carry q (k-1))%10+(q (k-1)+c/10)%10 := by
  have ha:=carry_bounded q (2*k+1) hAd.2.2.1 (k-1) (by omega)
  have he:=carry_bounded q (2*k+1) hAd.2.2.1 k (by omega)
  have heq : carry q k=(q (k-1)+carry q (k-1))/10 := by
    calc
      carry q k=carry q ((k-1)+1) := by
        congr 1
        omega
      _=(q (k-1)+carry q (k-1))/10 := rfl
  have hreset : carry q (k+1)=c/10 := by
    change (q k+carry q k)/10=c/10
    rw [hcenter]
    rcases hc with rfl|rfl <;> omega
  have hmid : nextColumns q (2*k+1) k=2*((c+carry q k)%10) := by
    simpa only [hcenter] using odd_center_no_overflow q k hflat
  have hnear : nextColumns q (2*k+1) (k-1)=
      (q (k-1)+carry q (k-1))%10+(q (k-1)+c/10)%10 := by
    have h:=folded_emission_no_overflow q (2*k+1) (k-1)
      (by omega) hAd.2.2.2.1 hflat
    simpa only [show 2*k+1-1-(k-1)=k+1 by omega,hreset] using h
  exact ⟨ha,he,heq,hmid,hnear⟩

/-- If the flat step preserves the nominal flipped center, the actual
neighbor remains nonbulk and cannot be the next growing repair alias.
The initial intervals are the exact6/12 growing-image terminal guards. -/
theorem flat_preserved_center_terminal_guard
    (k : Nat) (q : Nat→Nat) (c : Nat) (hk : 0<k)
    (hAd : Admissible (2*k+1) q) (hcenter : q k=c)
    (hboundary :
      (c=6 ∧ 2≤q (k-1) ∧ q (k-1)≤13) ∨
      (c=12 ∧ 5≤q (k-1) ∧ q (k-1)≤16))
    (hcanonical : q (k-1)≠c)
    (hflat : carry q (2*k+1)=0)
    (hpreserved : nextColumns q (2*k+1) k=2*(c-9*(c/10))) :
    (c=6 ∧ 4≤nextColumns q (2*k+1) (k-1) ∧
      nextColumns q (2*k+1) (k-1)≠12) ∨
    (c=12 ∧ nextColumns q (2*k+1) (k-1)≤14 ∧
      nextColumns q (2*k+1) (k-1)≠6) := by
  have hc : c=6 ∨ c=12 := hboundary.elim
    (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  obtain ⟨ha,he,heq,hmid,hnear⟩:=
    flat_neighbor_equations k q c hk hAd hc hcenter hflat
  have hp : 2*((c+carry q k)%10)=2*(c-9*(c/10)) :=
    hmid.symm.trans hpreserved
  rcases hboundary with ⟨rfl,hlo,hhi⟩|⟨rfl,hlo,hhi⟩
  · exact Or.inl ⟨rfl,by omega,by omega⟩
  · exact Or.inr ⟨rfl,by omega,by omega⟩

/-- Under SAME actual clocks0,1, the one-cell center with a canonical
growing-image neighbor must depart from the nominal6/12 alternation
by the second edge. The claim covers arbitrary width and exterior.
It does not derive those clocks from an exhausted cap representation. -/
theorem grown_terminal_single_center_exits_by_second_step
    (k : Nat) (q : Nat→Nat) (c : Nat) (hk : 0<k)
    (hAd : Admissible (2*k+1) q) (hcenter : q k=c)
    (hboundary :
      (c=6 ∧ 2≤q (k-1) ∧ q (k-1)≤13) ∨
      (c=12 ∧ 5≤q (k-1) ∧ q (k-1)≤16))
    (hcanonical : q (k-1)≠c)
    (hflat : carry q (2*k+1)=0)
    (hgrow : carry (nextColumns q (2*k+1)) (2*k+1)=1) :
    let Q:=nextColumns q (2*k+1)
    let R:=nextColumns Q (2*k+1)
    Q k≠2*(c-9*(c/10)) ∨
      (Q k=2*(c-9*(c/10)) ∧ R k≠c ∧ R (k+1)≠c) := by
  let Q:=nextColumns q (2*k+1)
  let R:=nextColumns Q (2*k+1)
  let d:=2*(c-9*(c/10))
  change Q k≠d ∨ (Q k=d ∧ R k≠c ∧ R (k+1)≠c)
  by_cases hp : Q k=d
  · have hc : c=6 ∨ c=12 := hboundary.elim
      (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
    have hguard : (c=6 ∧ 4≤Q (k-1) ∧ Q (k-1)≠12) ∨
        (c=12 ∧ Q (k-1)≤14 ∧ Q (k-1)≠6) :=
      flat_preserved_center_terminal_guard k q c hk hAd
        hcenter hboundary hcanonical hflat hp
    have hwidth : nextWidth q (2*k+1)=2*k+1 := by
      simp [nextWidth,hflat]
    have hAQ : Admissible (2*k+1) Q := by
      simpa only [hwidth] using
        NormalizationBridge.admissible_next q (2*k+1) hAd
    have ha:=carry_bounded Q (2*k+1) hAQ.2.2.1 (k-1) (by omega)
    have he:=carry_bounded Q (2*k+1) hAQ.2.2.1 k (by omega)
    have hb:=hAQ.2.2.1 (k-1) (by omega)
    have heq : carry Q k=(Q (k-1)+carry Q (k-1))/10 := by
      calc
        carry Q k=carry Q ((k-1)+1) := by
          congr 1
          omega
        _=(Q (k-1)+carry Q (k-1))/10 := rfl
    have hright : Q (k+1)=Q (k-1) := by
      have h:=hAQ.2.2.2.1 (k-1) (by omega)
      rw [show 2*k+1-1-(k-1)=k+1 by omega] at h
      exact h.symm
    have hreset : carry Q (k+1)=d/10 := by
      change (Q k+carry Q k)/10=d/10
      rw [hp]
      rcases hc with rfl|rfl <;> dsimp only [d] <;> omega
    have hR : R k=(d+carry Q k)%10+(Q (k-1)+d/10)%10 := by
      have h:=odd_center_overflow Q k hgrow
      simpa only [extended,if_pos (show k+1<2*k+1 by omega),
        output,hright,hreset,hp] using h
    have hne : R k≠c := by
      rcases hguard with ⟨rfl,hlo,hnot⟩|⟨rfl,hhi,hnot⟩
      · dsimp only [d] at hR
        omega
      · dsimp only [d] at hR
        omega
    have hwidthR : nextWidth Q (2*k+1)=2*k+2 := by
      change nextWidth (nextColumns q (2*k+1)) (2*k+1)=2*k+2
      simp [nextWidth,hgrow,Nat.add_assoc]
    have hAR : Admissible (2*k+2) R := by
      simpa only [hwidthR] using
        NormalizationBridge.admissible_next Q (2*k+1) hAQ
    have hpair : R (k+1)=R k := by
      have h:=hAR.2.2.2.1 k (by omega)
      rw [show 2*k+2-1-k=k+1 by omega] at h
      exact h.symm
    exact Or.inr ⟨hp,hne,fun h=>hne (hpair.symm.trans h)⟩
  · exact Or.inl hp

#print axioms flat_preserved_center_terminal_guard
#print axioms grown_terminal_single_center_exits_by_second_step
end NeutralNineCap.GrowingStockExhaustionCenter
