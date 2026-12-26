import P196.Boundaries.V3Junctions.RefillCompatibility.OuterSeventeenStep
import P196.Boundaries.V3Junctions.ReturnContract.PrefixProjection

/-! Original variable-trim interpretation of the source-derived head17
prefix. The next actual RIGHT exit is retained, with no cap return claim. -/
namespace V3RefillCompatibility.OuterSeventeenActual
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.PairedPrefix
open V3ReturnContract.PrefixProjection V3RefillCompatibility.OuterSeventeenStep
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- Any complete original even splice from the derived head17 class,
with arbitrary extra RIGHT suffix, supplies its exact next neighbor and
the next actual odd LEFT port. The full odd splice therefore holds exactly
when its actual RIGHT low exit is zero. -/
theorem actual_successor_port (y : Nat) (D K R : List Nat)
    (hy : y≤15) (hD : ∀ v ∈ D, v≤18)
    (hK : ∀ v ∈ K, v≤18) (hlen : 2≤K.length)
    (hs : mwNextJ 10 (B 8) (U 8) (17::y::D) (V 8) (C 8)=
      U 9++(K++R)) :
    K.take 2=[12,evenNeighbor y D] ∧
      ((mwNextJ 10 (B 9) (U 9) K (V 9) (C 9)=
        U 10++(oddWhole 9 K++V 10)) ↔ mweJ 10 (B 9) (U 9) K=0) := by
  have hJ : ∀ v ∈ 17::y::D, v≤18 := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · decide
    · rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · exact hD v hv
  have he := actual_exit 8 17 y D hJ
  have hc := (background_hyp 8 (17::y::D) hJ).eJb_le
  have hl : pairLeftPort 8 17 y (norm 10 D.reverse (rightCarry 8)).2=U 9 := by
    simp only [pairLeftPort,Nat.reduceMod,if_true]
    rw [←he]
    exact even_left_port 8 _ (by decide) hc
  have hp : pairImage 8 17 y (norm 10 D.reverse (rightCarry 8)).2=
      (nextEven17 y D).take 2 := by
    simp [pairImage,pairExit,nextEven17,evenWhole,List.reverse_cons,
      norm_append,norm_cons,norm_nil]
  have ht := congrArg (fun w : List Nat => w.take 22) hs
  dsimp only at ht
  rw [raw_prefix22 8 17 y D hJ,hl,hp,(seventeen_pair_prefix y D hy hD).1] at ht
  have hu := (background_sizes 9).1
  have hr : (U 9++(K++R)).take 22=U 9++K.take 2 := by
    have h : 22=(U 9).length+2 := by omega
    rw [h,List.take_append,List.take_append_of_le_length hlen]
  rw [hr] at ht
  have htake : K.take 2=[12,evenNeighbor y D] := ((List.append_right_inj (U 9)).mp ht).symm
  have hform : K=12::evenNeighbor y D::K.drop 2 := by
    simpa only [htake,List.cons_append,List.nil_append] using
      (List.take_append_drop 2 K).symm
  have hhigh : mweJb 10 (B 9) (U 9) K (V 9) (C 9)=
      P8UniversalPump.highCarry (phase 9) := by
    have htail : ∀ v ∈ (evenNeighbor y D::K.drop 2).reverse, v≤18 := by
      intro v hv
      have hv' := List.mem_reverse.mp hv
      have hmem : v ∈ K := by
        rw [hform]
        exact List.mem_cons_of_mem _ hv'
      exact hK v hmem
    have hc := norm_carry_le_one 10 (by decide) (evenNeighbor y D::K.drop 2).reverse 0 htail (by decide)
    have hd : rightCarry 9=0 := by decide +kernel
    have hh : P8UniversalPump.highCarry (phase 9)=1 := by decide +kernel
    unfold mweJb
    rw [right_carry 9 K hK,hd,hform]
    simp only [List.reverse_cons,norm_append,norm_cons,norm_nil,hh]
    have hc' : (norm 10 (evenNeighbor y D::K.drop 2).reverse 0).2=
        (evenNeighbor y D+(norm 10 (K.drop 2).reverse 0).2)/10 := by
      simp [List.reverse_cons,norm_append,norm_cons,norm_nil]
    rw [hc'] at hc
    omega
  refine ⟨htake,?_⟩
  have h := odd_splice_iff 9 K (oddWhole 9 K) (by decide) hK
  simpa only [Nat.reduceAdd,hhigh,oddWhole,true_and,and_true] using h

#print axioms actual_successor_port
end V3RefillCompatibility.OuterSeventeenActual
