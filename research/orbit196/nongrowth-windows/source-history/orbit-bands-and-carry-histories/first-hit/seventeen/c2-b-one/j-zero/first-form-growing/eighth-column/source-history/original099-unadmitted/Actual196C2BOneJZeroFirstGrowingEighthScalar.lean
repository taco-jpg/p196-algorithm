import P196.Agent104P620Witness.PrefixInverse

/-!
A coupled seventh/eighth-column restriction for the supplied first j0 growing
history. The original bit v is retained. All four nongrowing emissions and
all three following growing emissions concern the SAME words.
This scalar theorem supplies a necessary condition only. It asserts neither
actual occurrence nor an original FirstHit entrance.
-/
namespace Actual196C2BOneJZeroFirstGrowingEighthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem case_one_eighth_coupled_cases
    (i6 h6 g6 f6 e6 a6 p6 c6 i7 h7 : Nat)
    (v ir7 hr7 gr7 fr7 er7 ar7 pr7 cr7 ir8 hr8 : Nat)
    (hv : v<2)
    (hi6lo : 15≤i6) (hi6hi : i6≤17)
    (he6 : e6≤18) (ha6 : a6≤18) (hp6 : p6≤18) (hc6 : c6≤18)
    (hi7 : i7≤18) (hh7 : h7≤18)
    (hir7 : ir7<2) (hhr7 : hr7<2) (hgr7 : gr7<2) (hfr7 : fr7<2)
    (her7 : er7<2) (har7 : ar7<2) (hpr7 : pr7<2) (hcr7 : cr7<2)
    (hir8 : ir8<2) (hhr8 : hr8<2)
    (hIrev : carry i6 ir7=1)
    (hIH : h6=lowDigit i6 1+lowDigit i6 ir7)
    (hHrev : carry h6 hr7=1)
    (hHG : g6=lowDigit h6 1+lowDigit h6 hr7)
    (hGrev : carry g6 gr7=v)
    (hGF : f6=lowDigit g6 1+lowDigit g6 gr7)
    (hFrev : carry f6 fr7+v=1)
    (hFE : e6=lowDigit f6 0+lowDigit f6 fr7)
    (hEA : a6=lowDigit e6 1+lowDigit (16+v) (carry e6 er7))
    (hAP : p6=lowDigit a6 0+lowDigit (6+v) (carry a6 ar7))
    (hPC : c6=lowDigit p6 1+lowDigit (11+v) (carry p6 pr7))
    (hCrev : carry c6 cr7=1)
    (hIback7 : carry i7 ir8=ir7)
    (hIH7 : h7=lowDigit i7 1+lowDigit i7 ir8)
    (hHback7 : carry h7 hr8=hr7) :
    (v=0 ∧ i6=15 ∧ 9≤i7 ∧ i7≤14) ∨
    (v=0 ∧ i6=16 ∧ (i7≤4 ∨ i7=9)) ∨
    (v=1 ∧ i6=16 ∧ 9≤i7) ∨
    (v=1 ∧ i6=17 ∧ (i7≤9 ∨ 14≤i7)) := by
  have hEcarry : (e6+er7)/10<2 := by omega
  have hAcarry : (a6+ar7)/10<2 := by omega
  have hPcarry : (p6+pr7)/10<2 := by omega
  have hEdelay : (16+v+(e6+er7)/10)/10=1 := by omega
  have hAdelay : (6+v+(a6+ar7)/10)/10=0 := by omega
  have hPdelay : (11+v+(p6+pr7)/10)/10=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  have hiCases : i6=15 ∨ i6=16 ∨ i6=17 := by omega
  have hirCases : ir7=0 ∨ ir7=1 := by omega
  have hhrCases : hr7=0 ∨ hr7=1 := by omega
  rcases hvCases with rfl | rfl <;>
    rcases hiCases with rfl | rfl | rfl <;>
    rcases hirCases with rfl | rfl <;>
    rcases hhrCases with rfl | rfl <;>
    simp only [carry,lowDigit,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] at * <;>
    omega

#print axioms case_one_eighth_coupled_cases

end Actual196C2BOneJZeroFirstGrowingEighthScalar
