import P196.Actual196TwoTwoOneZeroTenSixthHistory
import P196.Actual196FifteenNineTwelveCZeroBoundaryHistory

/-! Sixth-column transport through the three existing nongrowing rows.
All old witnesses, widths, maps, modes, tails and strict ages are retained.
The new boundary restriction is attached to the SAME third predecessor. -/
namespace Actual196FifteenNineTwelveCZeroSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196FifteenNineTwelveCZeroBoundaryHistory
open Actual196TwoTwoOneZeroTenSixthHistory
open Actual196SixteenSixteenEightFourZeroThreeFlatHistory
open Actual196FifteenNineTwelveCZeroThreeFlatHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_flat_rows (v : Nat) (hv : v<2) :
    fastNoOverflowPred [16,16,8,4,0,9+9*v] 0 0=
      [[8,8,4,2,0,4+5*v]] ∧
    fastNoOverflowPred [8,8,4,2,0,4+5*v] 0 0=
      [[4,4,2,1,0,2+2*v]] ∧
    fastNoOverflowPred [4,4,2,1,0,2+2*v] 0 0=
      [[2,2,1,0,10,v]] := by
  have hv01 : v=0 ∨ v=1 := by omega
  rcases hv01 with rfl | rfl <;> decide +kernel

private theorem same_nongrowing_prefix6
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 6≤K) (hL : 6≤L)
    (hm : DecimalDigits.carry q K=0)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i)
    (hp : wordPrefix (columnSum d L) 6=p) :
    NoOverflow p (wordPrefix q 6) 0 0 := by
  have hcols : wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  exact nongrowing_prefix q K 6 p ha hK hm (hcols.trans hp)


def ThreeFlatSixthHistory (t L v : Nat) (d : Nat → Nat) : Prop :=
  ThreeFlatBoundaryHistory t L d ∧ v<2 ∧ 6≤L ∧
  wordPrefix (columnSum d L) 6=[16,16,8,4,0,9+9*v] ∧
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

theorem refine_three_flat_sixth
    (t L v : Nat) (d : Nat → Nat) (old : ThreeFlatBoundaryHistory t L d)
    (hv : v<2) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,16,8,4,0,9+9*v]) :
    ThreeFlatSixthHistory t L v d := by
  obtain ⟨e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo⟩ := old.2
  have rows := three_flat_rows v hv
  have heNo := same_nongrowing_prefix6 (columnSum e K) K L d _
    (canonical_admissible _ _ _ he) (by omega) hL heMode heMap hp
  have hemem := heNo.mem_fastNoOverflowPred (by decide)
  rw [rows.1] at hemem
  have he6 := List.mem_singleton.mp hemem
  have hfNo := same_nongrowing_prefix6 (columnSum f J) J K e _
    (canonical_admissible _ _ _ hf) (by omega) (by omega) hfMode hfMap he6
  have hfmem := hfNo.mem_fastNoOverflowPred (by decide)
  rw [rows.2.1] at hfmem
  have hf6 := List.mem_singleton.mp hfmem
  have hgNo := same_nongrowing_prefix6 (columnSum g I) I J f _
    (canonical_admissible _ _ _ hg) (by omega) (by omega) hgMode hgMap hf6
  have hgmem := hgNo.mem_fastNoOverflowPred (by decide)
  rw [rows.2.2] at hgmem
  have hg6 := List.mem_singleton.mp hgmem
  have hnew := refine_boundary_sixth (((t-1)-1)-1) I v g hTwo hv (by omega) hg6
  exact ⟨old,hv,hL,hp,e,K,f,J,g,I,he,heAge,hKL,heWidth,heMap,heMode,hePrefix,
    hf,hfAge,hJK,hfWidth,hfMap,hfMode,hfPrefix,
    hg,hgAge,hIJ,hgWidth,hgMap,hgMode,hgPrefix,hTwo,he6,hf6,hg6,hnew⟩

def CZeroSixthAncestorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  CZeroBoundaryAncestorHistory t L d ∧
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

theorem refine_c_zero_sixth_ancestor
    (t L : Nat) (d : Nat → Nat) (old : CZeroBoundaryAncestorHistory t L d) :
    CZeroSixthAncestorHistory t L d := by
  obtain ⟨e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary⟩ := old.2
  have hnew : c=0 → ThreeFlatSixthHistory ((t-1)-1) J v f := by
    intro hc0
    have hb0 : b=0 := by omega
    have hu0 : u=0 := by omega
    have hp : wordPrefix (columnSum f J) 6=[16,16,8,4,0,9+9*v] := by
      simpa only [hb0,hc0,hu0,Nat.mul_zero,Nat.add_zero] using hp6
    exact refine_three_flat_sixth ((t-1)-1) J v f (hboundary hc0) hv hJ6 hp
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal,
    heq,hprior,hboundary,hnew⟩

def CZeroSixthActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  CZeroBoundaryActualHistory t L T d ∧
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

theorem refine_c_zero_sixth_actual
    (t L T : Nat) (d : Nat → Nat) (old : CZeroBoundaryActualHistory t L T d) :
    CZeroSixthActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,hboundary⟩ :=
    old.2
  have hnew := refine_c_zero_sixth_ancestor (t-1) K e hboundary
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage,hboundary,hnew⟩

end Actual196FifteenNineTwelveCZeroSixthHistory

#print axioms Actual196FifteenNineTwelveCZeroSixthHistory.refine_three_flat_sixth
#print axioms Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_ancestor
#print axioms Actual196FifteenNineTwelveCZeroSixthHistory.refine_c_zero_sixth_actual
