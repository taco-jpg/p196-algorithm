import P196.CapActualTwoTwoOneZeroTenOneOneSixthHistory
import P196.Actual196FifteenNineTwelveCZeroSixthHistory

/-! Attach the OneOne sixth restriction to the SAME original c=0 histories.
Each complete prior record is the first conjunct. All three old existential
witness bodies are retained literally before the new nested restriction.
No source witness, mode, terminal port, width or strict age is replaced. -/
namespace CapActualFifteenNineTwelveCZeroOneOneSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory
open CapActualTwoTwoOneZeroTenOneOneSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ThreeFlatOneOneSixthHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  ThreeFlatSixthHistory t L v d ∧
  ∃ e K f J g I,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 5=[8,8,4,2,0] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ J=K ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=0 ∧
    wordPrefix (columnSum f J) 5=[4,4,2,1,0] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g I ∧ ((t-1)-1)-1<(t-1)-1 ∧ I=J ∧
    nextWidth (columnSum g I) I=J ∧
    (∀ i, i<J → nextColumns (columnSum g I) I i=columnSum f J i) ∧
    DecimalDigits.carry (columnSum g I) I=0 ∧
    wordPrefix (columnSum g I) 5=[2,2,1,0,10] ∧
    TwoTwoOneZeroTenHistory (((t-1)-1)-1) I g
    ∧ wordPrefix (columnSum e K) 6=[8,8,4,2,0,4+5*v]
    ∧ wordPrefix (columnSum f J) 6=[4,4,2,1,0,2+2*v]
    ∧ wordPrefix (columnSum g I) 6=[2,2,1,0,10,v]
    ∧ SixthBoundaryHistory (((t-1)-1)-1) I v g
    ∧ OneOneRefinedSixthBoundaryHistory (((t-1)-1)-1) I v g

theorem refine_three_flat_one_one_sixth
    (t L v : Nat) (d : Nat → Nat) (old : ThreeFlatSixthHistory t L v d) :
    ThreeFlatOneOneSixthHistory t L v d := by
  have hcopy := old
  obtain ⟨_hprior,_hv,_hL,_hp,e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,
    hePrefix,hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,he6,hf6,hg6,hSixth⟩ := hcopy
  have hnew := refine_one_one_sixth_boundary (((t-1)-1)-1) I v g hSixth
  exact ⟨old,e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,he6,hf6,hg6,hSixth,hnew⟩

def CZeroOneOneSixthAncestorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  CZeroSixthAncestorHistory t L d ∧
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
    ∧ (c=0 → ThreeFlatBoundaryHistory ((t-1)-1) J f)
    ∧ (c=0 → ThreeFlatSixthHistory ((t-1)-1) J v f)
    ∧ (c=0 → ThreeFlatOneOneSixthHistory ((t-1)-1) J v f)

theorem refine_c_zero_one_one_sixth_ancestor
    (t L : Nat) (d : Nat → Nat) (old : CZeroSixthAncestorHistory t L d) :
    CZeroOneOneSixthAncestorHistory t L d := by
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hSixth⟩ := old.2
  have hnew : c=0 → ThreeFlatOneOneSixthHistory ((t-1)-1) J v f := by
    intro hc0
    exact refine_three_flat_one_one_sixth ((t-1)-1) J v f (hSixth hc0)
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hSixth,hnew⟩

def CZeroOneOneSixthActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  CZeroSixthActualHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    CZeroThreeFlatAncestorHistory (t-1) K e ∧ t-1<t ∧
    CZeroBoundaryAncestorHistory (t-1) K e
    ∧ CZeroSixthAncestorHistory (t-1) K e
    ∧ CZeroOneOneSixthAncestorHistory (t-1) K e

theorem refine_c_zero_one_one_sixth_actual
    (t L T : Nat) (d : Nat → Nat) (old : CZeroSixthActualHistory t L T d) :
    CZeroOneOneSixthActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,hboundary,hSixth⟩ :=
    old.2
  have hnew := refine_c_zero_one_one_sixth_ancestor (t-1) K e hSixth
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,hboundary,
    hSixth,hnew⟩

end CapActualFifteenNineTwelveCZeroOneOneSixthHistory

#print axioms CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_three_flat_one_one_sixth
#print axioms CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_ancestor
#print axioms CapActualFifteenNineTwelveCZeroOneOneSixthHistory.refine_c_zero_one_one_sixth_actual
