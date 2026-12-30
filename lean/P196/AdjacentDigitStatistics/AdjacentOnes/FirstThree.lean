import P196.AdjacentDigitStatistics.AdjacentOnes.Transfers
import P196.AdjacentDigitStatistics.AdjacentOnes.Spatial

/-! All-repetition rigidity of the first three actual spatial columns.
Every temporal block is obtained from the arbitrary input prefix, then
classified by the complete finite transfer, with closure used explicitly. -/
namespace P196.PaperAdjacentOnes

variable {k width : Nat} (P : Prefix (5*k) width overflow)

theorem first_boundaries (hw : 1 ≤ width) :
    ∀ j, j < k → boundary P 0 j=9 := by
  intro j hj
  obtain ⟨tr,hr,hstart,hstop,hports,hcoeff⟩ := block_witness P 0 j (by omega) hj
  rw [inputBlock_root P j hj] at hr
  have hm : tr ∈ allPaths G rootInputs := mem_allPaths hr
  have he := (root_transfer hm).1
  rwa [hstart] at he

theorem first_ports (hk : 0 < k) (hw : 1 ≤ width) (j : Nat) (hj : j < k) :
    ∃ u : Bool, inputBlock P 1 j=secondInputs u ∧
      coefficientBlock P 0 j=[9,10,1,2,4] := by
  obtain ⟨tr,hr,hstart,hstop,hports,hcoeff⟩ := block_witness P 0 j (by omega) hj
  rw [inputBlock_root P j hj] at hr
  have hm : tr ∈ allPaths G rootInputs := mem_allPaths hr
  have hend : tr.stop=9 := hstop.trans
    (next_of_constant k 9 hk (boundary P 0) (boundary_closed P 0 (by omega))
      (first_boundaries P hw) j hj)
  obtain ⟨u,hx,hc,ho⟩ := (root_transfer hm).2 hend
  exact ⟨u,hports.symm.trans ho,hcoeff.symm.trans hx⟩

theorem second_ranks (hk : 0 < k) (hw : 2 ≤ width) :
    ∀ j, j < k → rankSecond (boundary P 1 (j+1)) ≤ rankSecond (boundary P 1 j) := by
  intro j hj
  obtain ⟨u,hu,_⟩ := first_ports P hk (by omega) j hj
  obtain ⟨tr,hr,hstart,hstop,hports,hcoeff⟩ := block_witness P 1 j (by omega) hj
  rw [hu] at hr
  have hm : tr ∈ allPaths G (secondInputs u) := mem_allPaths hr
  simpa only [hstart,hstop] using (second_transfer hm).2.1

theorem second_ports (hk : 0 < k) (hw : 2 ≤ width) (j : Nat) (hj : j < k) :
    boundary P 1 j=13 ∧ ∃ a b : Bool, inputBlock P 2 j=thirdInputs a b ∧
      coefficientBlock P 1 j=[13,3,4,8,16] := by
  obtain ⟨u,hu,_⟩ := first_ports P hk (by omega) j hj
  obtain ⟨tr,hr,hstart,hstop,hports,hcoeff⟩ := block_witness P 1 j (by omega) hj
  rw [hu] at hr
  have hm : tr ∈ allPaths G (secondInputs u) := mem_allPaths hr
  have he := closed_rank_equal k (fun t => rankSecond (boundary P 1 t))
    (congrArg rankSecond (boundary_closed P 1 (by omega))) (second_ranks P hk hw) j hj
  have hsame : rankSecond tr.stop=rankSecond tr.start := by simpa only [hstop,hstart] using he
  obtain ⟨hs,ht,a,b,hx,hc,ho⟩ := (second_transfer hm).2.2 hsame
  exact ⟨hstart.symm.trans hs,a,b,hports.symm.trans ho,hcoeff.symm.trans hx⟩

theorem third_ranks (hk : 0 < k) (hw : 3 ≤ width) :
    ∀ j, j < k → rankThird (boundary P 2 (j+1)) ≤ rankThird (boundary P 2 j) := by
  intro j hj
  obtain ⟨_,a,b,hi,_⟩ := second_ports P hk (by omega) j hj
  obtain ⟨tr,hr,hstart,hstop,hports,hcoeff⟩ := block_witness P 2 j (by omega) hj
  rw [hi] at hr
  have hm : tr ∈ allPaths G (thirdInputs a b) := mem_allPaths hr
  simpa only [hstart,hstop] using (third_transfer hm).1

theorem third_ports (hk : 0 < k) (hw : 3 ≤ width) (j : Nat) (hj : j < k) :
    boundary P 2 j=15 ∧ ∃ a b : Bool, inputBlock P 3 j=fourthInputs a b ∧
      coefficientBlock P 2 j=[15,10,4,8,17] := by
  obtain ⟨_,a,b,hi,_⟩ := second_ports P hk (by omega) j hj
  obtain ⟨tr,hr,hstart,hstop,hports,hcoeff⟩ := block_witness P 2 j (by omega) hj
  rw [hi] at hr
  have hm : tr ∈ allPaths G (thirdInputs a b) := mem_allPaths hr
  have he := closed_rank_equal k (fun t => rankThird (boundary P 2 t))
    (congrArg rankThird (boundary_closed P 2 (by omega))) (third_ranks P hk hw) j hj
  have hsame : rankThird tr.stop=rankThird tr.start := by simpa only [hstop,hstart] using he
  obtain ⟨ha,hb,hs,ht,a',b',hx,hc,ho⟩ := (third_transfer hm).2 hsame
  exact ⟨hstart.symm.trans hs,a',b',hports.symm.trans ho,hcoeff.symm.trans hx⟩

/-- The source's three coefficient words are forced at every block of an
arbitrary positive repetition count.  The fourth inputs retain both actual
third-column outgoing carry choices. -/
theorem first_three_coefficients (hk : 0 < k) (hw : 3 ≤ width) (j : Nat) (hj : j < k) :
    coefficientBlock P 0 j=[9,10,1,2,4] ∧
    coefficientBlock P 1 j=[13,3,4,8,16] ∧
    coefficientBlock P 2 j=[15,10,4,8,17] ∧
    ∃ a b : Bool, inputBlock P 3 j=fourthInputs a b := by
  obtain ⟨u,hu,h0⟩ := first_ports P hk (by omega) j hj
  obtain ⟨_,a,b,hi,h1⟩ := second_ports P hk (by omega) j hj
  obtain ⟨_,c,d,ho,h2⟩ := third_ports P hk hw j hj
  exact ⟨h0,h1,h2,c,d,ho⟩

end P196.PaperAdjacentOnes
