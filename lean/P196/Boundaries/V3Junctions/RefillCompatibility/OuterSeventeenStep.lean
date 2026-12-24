import P196.Boundaries.V3Junctions.RefillCompatibility.OuterSeventeen
import P196.Boundaries.V3Junctions.NeutralChannel.PairedPrefix

/-! Next-port prefix algebra for the actual head17 branch, including its
neutral neighbor9. Every inlet is a complete successor-remainder exit;
no temporal itinerary or recurrent source is assumed. -/
namespace V3RefillCompatibility.OuterSeventeenStep
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.PairedPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def nextEven17 (y : Nat) (D : List Nat) : List Nat := evenWhole 8 (17::y::D)
def evenNeighbor (y : Nat) (D : List Nat) : Nat :=
  (y+1)%10+7+(y+(norm 10 D.reverse 1).2)/10
def nextInlet17 (y : Nat) (D : List Nat) : Nat :=
  (norm 10 ((nextEven17 y D).drop 2).reverse 0).2

private theorem even_shape (y : Nat) (D : List Nat)
    (hy : y≤15) (hD : ∀ v ∈ D, v≤18) :
    nextEven17 y D=12::evenNeighbor y D::(nextEven17 y D).drop 2 ∧
      7≤evenNeighbor y D ∧ evenNeighbor y D≤16 := by
  have hDr : ∀ v ∈ D.reverse, v≤18 := by
    intro v hv; exact hD v (List.mem_reverse.mp hv)
  have he := norm_carry_le_one 10 (by decide) D.reverse 1 hDr (by decide)
  have hr : (y+(norm 10 D.reverse 1).2)/10≤1 := by omega
  have hdiv : (17+(y+(norm 10 D.reverse 1).2)/10)/10=1 := by omega
  have hmod : (17+(y+(norm 10 D.reverse 1).2)/10)%10=
      7+(y+(norm 10 D.reverse 1).2)/10 := by omega
  have hd : rightCarry 8=1 := by decide +kernel
  have hu : mwcU 10 (B 8) (U 8)=1 := by decide +kernel
  have hx : (norm 10 (U 8).reverse 1).1.headD 0=4 := by decide +kernel
  have hp : (nextEven17 y D).take 2=[12,evenNeighbor y D] := by
    simp only [nextEven17,evenWhole,List.reverse_cons,norm_append,norm_cons,norm_nil,
      hu,hd,hdiv,hx,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.zipWith_cons_cons,List.take_succ_cons,List.take_zero,
      hmod,evenNeighbor,Nat.add_assoc]
  refine ⟨?_,?_,?_⟩
  · simpa only [hp,List.cons_append,List.nil_append] using
      (List.take_append_drop 2 (nextEven17 y D)).symm
  · unfold evenNeighbor; omega
  · unfold evenNeighbor
    by_cases hy8 : y≤8
    · have hdiv0 : (y+(norm 10 D.reverse 1).2)/10=0 := by omega
      have hmod0 : (y+1)%10=y+1 := by omega
      rw [hdiv0,hmod0]
      omega
    · by_cases hy9 : y=9
      · subst y; omega
      · have hdiv1 : (y+(norm 10 D.reverse 1).2)/10=1 := by omega
        have hmod1 : (y+1)%10=y-9 := by omega
        rw [hdiv1,hmod1]
        omega

private theorem next_bound (y : Nat) (D : List Nat) : ∀ v ∈ nextEven17 y D, v≤18 :=
  evenWhole_bounded _ _

private theorem inlet_le (y : Nat) (D : List Nat) : nextInlet17 y D≤1 := by
  apply norm_carry_le_one 10 (by decide) _ 0 _ (by decide)
  intro v hv
  exact next_bound y D v (List.mem_of_mem_drop (List.mem_reverse.mp hv))

/-- The actual pair sends the head17 source to head5 or6, with its
choice determined by the actual normalized successor remainder. -/
theorem seventeen_pair_prefix (y : Nat) (D : List Nat)
    (hy : y≤15) (hD : ∀ v ∈ D, v≤18) :
    (nextEven17 y D).take 2=[12,evenNeighbor y D] ∧
      7≤evenNeighbor y D ∧ evenNeighbor y D≤16 ∧ nextInlet17 y D≤1 ∧
      (oddWhole 9 (nextEven17 y D)).take 2=
        [5+(evenNeighbor y D+nextInlet17 y D)/10,
          (evenNeighbor y D+1)%10+(evenNeighbor y D+nextInlet17 y D)%10] := by
  obtain ⟨hK,hz0,hz1⟩ := even_shape y D hy hD
  have he := inlet_le y D
  have hr : (evenNeighbor y D+nextInlet17 y D)/10≤1 := by omega
  have hmod : (12+(evenNeighbor y D+nextInlet17 y D)/10)%10=
      2+(evenNeighbor y D+nextInlet17 y D)/10 := by omega
  have hd : rightCarry 9=0 := by decide +kernel
  have hu : mwcU 10 (B 9) (U 9)=1 := by decide +kernel
  have heq : nextInlet17 y D=(norm 10 ((nextEven17 y D).drop 2).reverse 0).2 := rfl
  refine ⟨?_,hz0,hz1,he,?_⟩
  · rw [hK]; simp
  · rw [hK]
    simp only [oddWhole,oddMiddle,List.reverse_cons,norm_append,norm_cons,norm_nil,
      hu,hd,←heq,hmod,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.zipWith_cons_cons,List.take_succ_cons,List.take_zero,
      ←Nat.add_assoc]

/-- The actual neutral neighbor9 forces the head5 branch. This local
calculation does not assert survival of its remaining physical RIGHT port. -/
theorem neutral_neighbor_forces_five (D : List Nat) (hD : ∀ v ∈ D, v≤18) :
    (oddWhole 9 (nextEven17 9 D)).headD 0=5 := by
  have h := seventeen_pair_prefix 9 D (by decide) hD
  have hc := norm_carry_le_one 10 (by decide) D.reverse 1
    (by simpa only [List.mem_reverse] using hD) (by decide)
  have hz : evenNeighbor 9 D≤8 := by unfold evenNeighbor; omega
  have hdiv : (evenNeighbor 9 D+nextInlet17 9 D)/10=0 := by omega
  have hh := congrArg (fun w : List Nat => w.headD 0) h.2.2.2.2
  rw [hdiv] at hh
  cases hw : oddWhole 9 (nextEven17 9 D) with
  | nil => simp [hw] at hh
  | cons x X => simpa only [hw,List.take_succ_cons,List.headD_cons,Nat.add_zero] using hh

#print axioms seventeen_pair_prefix
#print axioms neutral_neighbor_forces_five
end V3RefillCompatibility.OuterSeventeenStep
