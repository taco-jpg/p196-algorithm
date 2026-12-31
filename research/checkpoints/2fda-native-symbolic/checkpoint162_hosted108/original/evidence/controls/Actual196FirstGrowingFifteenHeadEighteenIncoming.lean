import P196.Actual196FirstGrowingFifteenHeadEighteenNextPorts
import P196.Actual196FirstGrowingFifteenIncomingHistory
import P196.Actual196CommonSourceHeadEighteenActualHistory

/-!
Attach the head18 refinement to the SAME actual q already stored by the
I15 incoming history. The complete old j/q tuple is retained. The public
pointwise extension also accepts an already selected q/j/i tuple, so later
consumers need not choose another incoming witness.
-/
namespace Actual196FirstGrowingFifteenHeadEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196FirstGrowingFifteenHeadEighteenNextPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure FifteenHeadEighteenActualExtension
    (t K N L : Nat) (q j i : Nat → Nat)
    (a b c d e f g h : Nat) : Prop where
  previous : FifteenTwoGrowingFrame K N L
    (columnSum q K) (columnSum j N) (columnSum i L) a b c d e f g h
  source_actual : Canonical (orbit 196 t) q K
  original_a_one : a=1
  original_b_one : b=1
  original_outer_bound : c+d≤1
  original_e_zero : e=0
  source_six : columnSum q K 6=5
  source_seven_upper : columnSum q K 7≤15
  earlier : ∃ r R x y z v w n,
    Canonical (orbit 196 (t-1)) r R ∧ 8≤R ∧ t-1<t ∧
    R+1=K ∧ nextWidth (columnSum r R) R=K ∧
    (∀ k, k<K → nextColumns (columnSum r R) R k=columnSum q K k) ∧
    DecimalDigits.carry (columnSum r R) R=1 ∧
    FifteenHeadEighteenNextFrame R K N L
      (columnSum r R) (columnSum q K) (columnSum j N) (columnSum i L)
      a b c d e f g h x y z v w n ∧
    (c=0 → d=0 → w=0 → y+v=1)

theorem actual_fifteen_head_eighteen_extension
    (t K N L : Nat) (q j i : Nat → Nat)
    (a b c d e f g h : Nat)
    (hq : Canonical (orbit 196 t) q K)
    (hi : FifteenTwoGrowingFrame K N L
      (columnSum q K) (columnSum j N) (columnSum i L) a b c d e f g h) :
    FifteenHeadEighteenActualExtension t K N L q j i a b c d e f g h := by
  have hK6 : 6≤K := Nat.le_trans (by decide : 6≤8) hi.source_width
  obtain ⟨ha1,hb1,hcd,r,R,x,y,z,v,w,n,hr,_hR6,hage,hRK,
    hwidth,hmap,hgrow,ht,hguard⟩ :=
    actual_common_source_head_eighteen_history t K a b c d q
      hi.common_six.a_bit hi.common_six.b_bit
      hi.common_six.c_bit hi.common_six.d_bit hK6 hq
      hi.common_six.source_prefix
  have hnext := refine_fifteen_head_eighteen_next_ports
    R K N L (columnSum r R) (columnSum q K) (columnSum j N) (columnSum i L)
    a b c d e f g h x y z v w n hi ht
  exact {
    previous := hi
    source_actual := hq
    original_a_one := ha1
    original_b_one := hb1
    original_outer_bound := hcd
    original_e_zero := hnext.original_e_zero
    source_six := hnext.source_six
    source_seven_upper := hnext.source_seven_upper
    earlier := ⟨r,R,x,y,z,v,w,n,hr,hnext.ancestor_width,hage,
      hRK,hwidth,hmap,hgrow,hnext,hguard⟩ }

structure FifteenHeadEighteenIncomingHistory (t L : Nat) (i : Nat → Nat) : Prop where
  previous : FifteenIncomingHistory t L i
  earlier : ∃ j N q K a b c d e f g h,
    Canonical (orbit 196 (t-1)) j N ∧
    Canonical (orbit 196 ((t-1)-1)) q K ∧
    14≤N ∧ 13≤K ∧ t-1<t ∧ (t-1)-1<t-1 ∧
    N+1=L ∧ K+1=N ∧
    nextWidth (columnSum j N) N=L ∧
    nextWidth (columnSum q K) K=N ∧
    (∀ k, k<L → nextColumns (columnSum j N) N k=columnSum i L k) ∧
    (∀ k, k<N → nextColumns (columnSum q K) K k=columnSum j N k) ∧
    DecimalDigits.carry (columnSum j N) N=1 ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    FifteenTwoGrowingFrame K N L
      (columnSum q K) (columnSum j N) (columnSum i L) a b c d e f g h ∧
    FifteenHeadEighteenActualExtension ((t-1)-1) K N L q j i a b c d e f g h

theorem refine_fifteen_head_eighteen_incoming_history
    (t L : Nat) (i : Nat → Nat) (history : FifteenIncomingHistory t L i) :
    FifteenHeadEighteenIncomingHistory t L i := by
  have saved := history
  obtain ⟨_unique,_hi,_hL,_hp,_hi6,_hi7lo,_hi7hi,
    j,N,q,K,a,b,c,d,e,f,g,h,hj,hq,hN,hK,hagej,hageq,
    hNL,hKN,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,hframe⟩ := history
  have hext := actual_fifteen_head_eighteen_extension
    ((t-1)-1) K N L q j i a b c d e f g h hq hframe
  exact {
    previous := saved
    earlier := ⟨j,N,q,K,a,b,c,d,e,f,g,h,hj,hq,hN,hK,hagej,hageq,
      hNL,hKN,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,hframe,hext⟩ }

theorem fifteen_head_eighteen_incoming_preserves
    (t L : Nat) (i : Nat → Nat)
    (history : FifteenHeadEighteenIncomingHistory t L i) :
    FifteenIncomingHistory t L i :=
  history.previous

#print axioms actual_fifteen_head_eighteen_extension
#print axioms refine_fifteen_head_eighteen_incoming_history
#print axioms fifteen_head_eighteen_incoming_preserves

end Actual196FirstGrowingFifteenHeadEighteenIncoming
