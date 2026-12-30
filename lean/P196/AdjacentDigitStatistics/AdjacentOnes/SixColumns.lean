import P196.AdjacentDigitStatistics.AdjacentOnes.FirstThree
import P196.AdjacentDigitStatistics.AdjacentOnes.Certificates

/-! The all-repetition sixth-column obstruction for genuine TStep prefixes. -/
namespace P196.PaperAdjacentOnes

variable {k width : Nat} (P : Prefix (5*k) width overflow)

theorem fifth_witness (hk : 0 < k) (hw : 5 ≤ width) (j : Nat) (hj : j < k) :
    ∃ p : FifthPath, p ∈ fifthPaths ∧
      p.fourth.start=boundary P 3 j ∧ p.fourth.stop=boundary P 3 (j+1) ∧
      p.fifth.start=boundary P 4 j ∧ p.fifth.stop=boundary P 4 (j+1) ∧
      p.fifth.ports=inputBlock P 5 j := by
  obtain ⟨_,a,b,hin,_⟩ := third_ports P hk (by omega) j hj
  obtain ⟨fourth,h4,h4s,h4t,h4p,h4x⟩ := block_witness P 3 j (by omega) hj
  obtain ⟨fifth,h5,h5s,h5t,h5p,h5x⟩ := block_witness P 4 j (by omega) hj
  rw [hin] at h4
  rw [← h4p] at h5
  let p : FifthPath := ⟨a,b,fourth,fifth⟩
  refine ⟨p,?_,h4s,h4t,h5s,h5t,h5p⟩
  apply (mem_fifthPaths_iff p).mpr
  constructor
  · change Realizes G (fourthInputs a b) fourth.start fourth
    rwa [h4s]
  · change Realizes G fourth.ports fifth.start fifth
    rwa [h5s]

theorem fifth_ranks (hk : 0 < k) (hw : 5 ≤ width) :
    ∀ j, j < k → rankFifth (boundary P 3 (j+1)) (boundary P 4 (j+1)) ≤
      rankFifth (boundary P 3 j) (boundary P 4 j) := by
  intro j hj
  obtain ⟨p,hp,h4s,h4t,h5s,h5t,h5p⟩ := fifth_witness P hk hw j hj
  simpa only [h4s,h4t,h5s,h5t] using (fifth_transfer hp).1

theorem fifth_rank_equal (hk : 0 < k) (hw : 5 ≤ width) (j : Nat) (hj : j < k) :
    rankFifth (boundary P 3 (j+1)) (boundary P 4 (j+1)) =
      rankFifth (boundary P 3 j) (boundary P 4 j) := by
  apply closed_rank_equal k (fun t => rankFifth (boundary P 3 t) (boundary P 4 t))
    _ (fifth_ranks P hk hw) j hj
  dsimp only
  rw [boundary_closed P 3 (by omega),boundary_closed P 4 (by omega)]

/-- No assumed SCC information: the complete original transfer's checked
rank inequalities force every boundary of every closed history into S. -/
theorem fifth_boundaries (hk : 0 < k) (hw : 5 ≤ width) (j : Nat) (hj : j < k) :
    inS (boundary P 3 j) (boundary P 4 j) ∧
      inS (boundary P 3 (j+1)) (boundary P 4 (j+1)) := by
  obtain ⟨p,hp,h4s,h4t,h5s,h5t,h5p⟩ := fifth_witness P hk hw j hj
  have he : rankFifth p.fourth.stop p.fifth.stop = rankFifth p.fourth.start p.fifth.start := by
    simpa only [h4s,h4t,h5s,h5t] using fifth_rank_equal P hk hw j hj
  simpa only [h4s,h4t,h5s,h5t] using (fifth_transfer hp).2 he

theorem sixth_direction (hk : 0 < k) (hw : 6 ≤ width) (j : Nat) (hj : j < k) :
    boundary P 3 j=15 ∧ boundary P 3 (j+1)=9 := by
  obtain ⟨p,hp,h4s,h4t,h5s,h5t,h5p⟩ := fifth_witness P hk (by omega) j hj
  obtain ⟨sixth,h6,h6s,h6t,h6p,h6x⟩ := block_witness P 5 j (by omega) hj
  have hs := fifth_boundaries P hk (by omega) j hj
  have hsrc : inS p.fourth.start p.fifth.start := by simpa only [h4s,h5s] using hs.1
  have htgt : inS p.fourth.stop p.fifth.stop := by simpa only [h4t,h5t] using hs.2
  rw [← h5p] at h6
  have hm : sixth ∈ allPaths G p.fifth.ports := mem_allPaths h6
  simpa only [h4s,h4t] using sixth_transfer hp hsrc htgt hm

include P in
/-- Every positive repetition count is excluded at the sixth spatial
column.  The input contains arbitrary actual transducer states and carries. -/
theorem no_six_columns (hk : 0 < k) (hw : 6 ≤ width) : False := by
  have hfirst := (sixth_direction P hk hw 0 hk).1
  have hlast := (sixth_direction P hk hw (k-1) (by omega)).2
  rw [show k-1+1=k by omega,boundary_closed P 3 (by omega)] at hlast
  omega

end P196.PaperAdjacentOnes
