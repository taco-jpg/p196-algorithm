import P196.Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction
import P196.Actual196FifteenNineTwelveLowerFourthSixAncestor
import P196.Actual196FirstFamilyLowerFourthSixAncestor

/-! Keep the entire prior history and its same actual ancestor; order its last bits. -/
namespace Actual196FifteenNineTwelveUpperThirdSixthEquality

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail)
open Actual196FifteenNineTwelveLowerFourthSixAncestor
open Actual196FirstFamilyLowerFourthSixAncestor
open Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def UpperThirdSixthEqualHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  LowerFourthSixAncestorHistory t L d ∧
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

theorem refine_upper_third_sixth_equal_history
    (t L : Nat) (d : Nat → Nat) (old : LowerFourthSixAncestorHistory t L d) :
    UpperThirdSixthEqualHistory t L d := by
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal⟩ := old.2
  have hnew : b=1 → u=v := by
    intro hb1
    by_cases heq : u=v
    · exact heq
    · have hc1 : c=1 := by omega
      have hu0 : u=0 := by omega
      have hv1 : v=1 := by omega
      have hbad : wordPrefix (columnSum f J) 6=[16,16,17,13,0,18] := by
        simpa only [hb1,hc1,hu0,hv1,Nat.mul_one,Nat.mul_zero,
          Nat.add_zero,Nat.reduceAdd] using hp6
      exact False.elim
        (actual_sixteen_sixteen_seventeen_thirteen_zero_eighteen_impossible
          ((t-1)-1) J f hJ6 hf hbad)
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,hnew⟩

theorem actual_upper_third_sixth_equal_history
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,9,12,5,10,9]) :
    UpperThirdSixthEqualHistory t L d := by
  exact refine_upper_third_sixth_equal_history t L d
    (actual_lower_fourth_six_ancestor t L d hL hd hp)

def UpperThirdSixthEqualActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  LowerFourthSixActualHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    UpperThirdSixthEqualHistory (t-1) K e ∧ t-1<t

theorem refine_upper_third_sixth_equal_actual
    (t L T : Nat) (d : Nat → Nat) (old : LowerFourthSixActualHistory t L T d) :
    UpperThirdSixthEqualActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage⟩ := old.2
  have hnew := refine_upper_third_sixth_equal_history (t-1) K e hprior
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hnew,hage⟩

end Actual196FifteenNineTwelveUpperThirdSixthEquality

#print axioms Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_history
#print axioms Actual196FifteenNineTwelveUpperThirdSixthEquality.actual_upper_third_sixth_equal_history
#print axioms Actual196FifteenNineTwelveUpperThirdSixthEquality.refine_upper_third_sixth_equal_actual
