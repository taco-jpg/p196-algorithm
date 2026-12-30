import P196.Foundations.LychrelDigitSums

/-! Backward residuals through one original growing row.
The source bulk6/12 gives residual6/3, respectively. A suffix of doubled
residual coefficients transports that residual outward. All ports belong
to the same actual row; no cap representation or persistence is inferred. -/
namespace NeutralNineCap.GrowingBulkSuffixTerminal
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem reverse_residual_arithmetic
    (x e eNext f fNext a b r : Nat)
    (he : e≤1) (hE : eNext≤1) (hf : f≤1) (ha : a≤9)
    (hr0 : 1≤r) (hr9 : r≤9)
    (hlow : a+10*eNext=x+e)
    (hhigh : b+10*f=x+fNext)
    (hresidual : b+eNext=r+fNext) :
    eNext=f ∧ a+eNext=r+e := by
  have hmatch : eNext=f := by omega
  exact ⟨hmatch,by omega⟩

/-- The inner reflected residual identifies the actual outgoing carries
and determines the low-digit residual at the same source column. -/
theorem actual_reverse_residual
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (i : Nat) (hi : i<L) (r : Nat) (hr0 : 1≤r) (hr9 : r≤9)
    (hresidual : output q (L-1-i)+carry q (i+1)=
      r+carry q (L-1-i)) :
    carry q (i+1)=carry q (L-i) ∧
      output q i+carry q (i+1)=r+carry q i := by
  have he:=carry_bounded q L hAd.2.2.1 i (by omega)
  have hE:=carry_bounded q L hAd.2.2.1 (i+1) (by omega)
  have hf:=carry_bounded q L hAd.2.2.1 (L-i) (by omega)
  have ha:=output_bounded q i
  have hlow:=column_equation q i
  have hsym:=hAd.2.2.2.1 i hi
  have hind : L-1-i+1=L-i := by omega
  have hhigh : output q (L-1-i)+10*carry q (L-i)=
      q i+carry q (L-1-i) := by
    simpa only [hind,← hsym] using column_equation q (L-1-i)
  exact reverse_residual_arithmetic
    (q i) (carry q i) (carry q (i+1))
    (carry q (L-i)) (carry q (L-1-i))
    (output q i) (output q (L-1-i)) r
    he hE hf ha hr0 hr9 hlow hhigh hresidual

/-- A successor coefficient2*r transports residualr one position outward
along the same original growing row. -/
theorem growing_double_reverse_residual
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (i : Nat) (hi0 : 0<i) (hi : i<L) (hg : carry q L=1)
    (r : Nat) (hr0 : 1≤r) (hr9 : r≤9)
    (hresidual : output q (L-1-i)+carry q (i+1)=
      r+carry q (L-1-i))
    (hdouble : nextColumns q L i=2*r) :
    output q (L-i)+carry q i=r+carry q (L-i) := by
  have hr:=actual_reverse_residual L q hAd i hi r hr0 hr9 hresidual
  have hj : L-i<L := by omega
  have hc : nextColumns q L i=output q i+output q (L-i) := by
    simpa only [output,extended,if_pos hj] using
      folded_emission_overflow q L i hi hg
  omega

private theorem source_bulk_residual
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (c r : Nat) (hbulk : (c=12 ∧ r=3) ∨ (c=6 ∧ r=6))
    (k : Nat) (hk : k<L) (hstock : q k=c) :
    output q (L-1-k)+carry q (k+1)=
      r+carry q (L-1-k) := by
  have he:=carry_bounded q L hAd.2.2.1 k (by omega)
  have hf:=carry_bounded q L hAd.2.2.1 (L-1-k) (by omega)
  have hsym:=hAd.2.2.2.1 k hk
  rcases hbulk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    simp only [output,carry,← hsym,hstock]
    omega

private theorem suffix_residual
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hg : carry q L=1) (c r : Nat)
    (hbulk : (c=12 ∧ r=3) ∨ (c=6 ∧ r=6))
    (hr0 : 1≤r) (hr9 : r≤9) (j d : Nat)
    (hbound : j+d<L) (hstock : q (j+d)=c)
    (hsuffix : ∀ i, j<i → i≤j+d → nextColumns q L i=2*r) :
    output q (L-1-j)+carry q (j+1)=
      r+carry q (L-1-j) := by
  induction d generalizing j with
  | zero =>
    have hj : j<L := by omega
    have hstock' : q j=c := by
      simpa only [Nat.add_zero] using hstock
    exact source_bulk_residual L q hAd c r hbulk j hj hstock'
  | succ d ih =>
    have hsum : (j+1)+d=j+(d+1) := by omega
    have hbound' : (j+1)+d<L := by omega
    have hstock' : q ((j+1)+d)=c := by
      simpa only [hsum] using hstock
    have hsuffix' : ∀ i, j+1<i → i≤(j+1)+d →
        nextColumns q L i=2*r := by
      intro i hi hik
      exact hsuffix i (by omega) (by omega)
    have hr:=ih (j+1) hbound' hstock' hsuffix'
    have hb:=growing_double_reverse_residual L q hAd (j+1)
      (by omega) (by omega) hg r hr0 hr9 hr
      (hsuffix (j+1) (by omega) (by omega))
    simpa only [show L-(j+1)=L-1-j by omega] using hb

/-- Arbitrarily many successor bulk cells may be removed: the preceding
actual coefficient remains in [r-1,r+10]. Only one source bulk cell at k
is needed, and j=0 is included. -/
theorem growing_bulk_suffix_terminal_bounds
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hg : carry q L=1) (c r : Nat)
    (hbulk : (c=12 ∧ r=3) ∨ (c=6 ∧ r=6))
    (j k : Nat) (hjk : j≤k) (hk : k<L) (hstock : q k=c)
    (hsuffix : ∀ i, j<i → i≤k → nextColumns q L i=2*r) :
    r-1≤nextColumns q L j ∧ nextColumns q L j≤r+10 := by
  have hr0 : 1≤r := by rcases hbulk with h | h <;> omega
  have hr9 : r≤9 := by rcases hbulk with h | h <;> omega
  have hsum : j+(k-j)=k := by omega
  have hr:=suffix_residual L q hAd hg c r hbulk hr0 hr9 j (k-j) (by omega)
    (by simpa only [hsum] using hstock)
    (by intro i hi hik; exact hsuffix i hi (by omega))
  have hj : j<L := by omega
  have hl:=actual_reverse_residual L q hAd j hj r hr0 hr9 hr
  have he:=carry_bounded q L hAd.2.2.1 j (by omega)
  have hE:=carry_bounded q L hAd.2.2.1 (j+1) (by omega)
  have hx : extended q L (L-j)≤9 := by
    unfold extended
    split
    · exact output_bounded q (L-j)
    · rw [hg]
      omega
  have hc : nextColumns q L j=output q j+extended q L (L-j) := by
    simpa only [output] using folded_emission_overflow q L j hj hg
  omega

/-- Sourcebulk12, growing step, targetbulk6: the surviving actual
terminal coefficient is between2 and13. -/
theorem growing_twelve_six_suffix_bounds
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hg : carry q L=1) (j k : Nat) (hjk : j≤k) (hk : k<L)
    (hstock : q k=12)
    (hsix : ∀ i, j<i → i≤k → nextColumns q L i=6) :
    2≤nextColumns q L j ∧ nextColumns q L j≤13 := by
  exact growing_bulk_suffix_terminal_bounds L q hAd hg 12 3
    (Or.inl ⟨rfl,rfl⟩) j k hjk hk hstock hsix

/-- Sourcebulk6, growing step, targetbulk12: the surviving actual
terminal coefficient is between5 and16. -/
theorem growing_six_twelve_suffix_bounds
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hg : carry q L=1) (j k : Nat) (hjk : j≤k) (hk : k<L)
    (hstock : q k=6)
    (htwelve : ∀ i, j<i → i≤k → nextColumns q L i=12) :
    5≤nextColumns q L j ∧ nextColumns q L j≤16 := by
  exact growing_bulk_suffix_terminal_bounds L q hAd hg 6 6
    (Or.inr ⟨rfl,rfl⟩) j k hjk hk hstock htwelve

#print axioms actual_reverse_residual
#print axioms growing_double_reverse_residual
#print axioms growing_bulk_suffix_terminal_bounds
#print axioms growing_twelve_six_suffix_bounds
#print axioms growing_six_twelve_suffix_bounds
end NeutralNineCap.GrowingBulkSuffixTerminal
