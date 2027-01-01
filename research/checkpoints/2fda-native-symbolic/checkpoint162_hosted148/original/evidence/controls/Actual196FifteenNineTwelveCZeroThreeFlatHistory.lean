import P196.Actual196SixteenSixteenEightFourZeroThreeFlatHistory
import P196.Actual196FifteenNineTwelveUpperThirdSixthEquality

/-! Preserve the entire same actual outer history and attach its c=0 flat ancestry. -/
namespace Actual196FifteenNineTwelveCZeroThreeFlatHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail)
open Actual196FifteenNineTwelveUpperThirdSixthEquality
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def CZeroThreeFlatAncestorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  UpperThirdSixthEqualHistory t L d ∧
  ∃ e K f J a b c u v r,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 7≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 6=[7,14,15,12,4,9] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ a=1 ∧
    c<2 ∧ u<2 ∧ v<2 ∧ r<2 ∧ b≤c ∧ u≤c ∧ u≤v ∧ r≤v ∧
    wordPrefix (columnSum f J) 6=[16,16,8+9*b,4+9*c,9*u,9+9*v] ∧
    SevenColumn.carry (9+9*v) r=v
    ∧ (b=1 → u=v)
    ∧ (c=0 → SixteenSixteenEightFourZeroHistory ((t-1)-1) J f)

theorem refine_c_zero_three_flat_ancestor
    (t L : Nat) (d : Nat → Nat) (old : UpperThirdSixthEqualHistory t L d) :
    CZeroThreeFlatAncestorHistory t L d := by
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,heq⟩ := old.2
  have hnew : c=0 → SixteenSixteenEightFourZeroHistory ((t-1)-1) J f := by
    intro hc0
    have hb0 : b=0 := by omega
    have hu0 : u=0 := by omega
    have hfive := congrArg (fun xs : List Nat => xs.take 5) hp6
    change wordPrefix (columnSum f J) 5=[16,16,8+9*b,4+9*c,9*u] at hfive
    have hprefix : wordPrefix (columnSum f J) 5=[16,16,8,4,0] := by
      simpa only [hb0,hc0,hu0,Nat.mul_zero,Nat.add_zero] using hfive
    exact actual_sixteen_sixteen_eight_four_zero_history
      ((t-1)-1) J f (by omega) hf hprefix
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,heq,hnew⟩

def CZeroThreeFlatActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  UpperThirdSixthEqualActualHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    CZeroThreeFlatAncestorHistory (t-1) K e ∧ t-1<t

theorem refine_c_zero_three_flat_actual
    (t L T : Nat) (d : Nat → Nat) (old : UpperThirdSixthEqualActualHistory t L T d) :
    CZeroThreeFlatActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage⟩ := old.2
  have hnew := refine_c_zero_three_flat_ancestor (t-1) K e hprior
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hnew,hage⟩

end Actual196FifteenNineTwelveCZeroThreeFlatHistory

#print axioms Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_ancestor
#print axioms Actual196FifteenNineTwelveCZeroThreeFlatHistory.refine_c_zero_three_flat_actual
