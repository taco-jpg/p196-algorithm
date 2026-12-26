import P196.Direct196Overflow.SeventhBoundary
import P196.Direct196Overflow.ZeroGapA
import P196.Direct196Overflow.ZeroGapB

/-! Complete coverage of the remaining actual196 overflow targets by A/B
prefixes. The gap ends at the first subsequent11. Full word symmetry puts
that11 before the final column, retaining its actual binary follower.
No arbitrary-gap rank or ancestry bound is asserted. -/
namespace Direct196Overflow.ZeroGapCoverage
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection SevenColumnKernel.PalindromeBridge

private theorem segment_add (q : Nat → Nat) (start n k : Nat) :
    segment q start (n+k) =
      segment q start n ++ segment q (start+n) k := by
  induction n generalizing start with
  | zero => simp [segment]
  | succ n ih =>
      rw [Nat.succ_add n k]
      change q start :: segment q (start+1) (n+k) =
        (q start :: segment q (start+1) n) ++ segment q (start+(n+1)) k
      have hidx : start+1+n=start+(n+1) := by omega
      rw [List.cons_append,ih (start+1)] <;> simp only [hidx]

private theorem zero_segment (q : Nat → Nat) (start n : Nat)
    (h : ∀ i, i<n → q (start+i)=0) :
    segment q start n=List.replicate n 0 := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
      have h0 : q start=0 := by simpa using h 0 (by omega)
      have ht : ∀ i, i<n → q (start+1+i)=0 := by
        intro i hi
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (by omega)
      simp [segment,List.replicate_succ,h0,ih (start+1) ht]

private theorem gap_prefix (q : Nat → Nat) (start m b : Nat)
    (hz : ∀ i, i<m → q (start+i)=0)
    (hm : q (start+m)=11) (hb : q (start+m+1)=b) :
    wordPrefix q (start+m+2) =
      wordPrefix q start ++ (List.replicate m 0 ++ [11,b]) := by
  have hlen : start+m+2=start+(m+2) := by omega
  change segment q 0 (start+m+2) =
    segment q 0 start ++ (List.replicate m 0 ++ [11,b])
  rw [hlen,segment_add q 0 start (m+2)]
  simp only [Nat.zero_add]
  rw [segment_add q start m 2,zero_segment q start m hz]
  simp [segment,hm,hb]

private theorem least_marked (q : Nat → Nat) (start bound : Nat) :
    (∃ i, start≤i ∧ i≤bound ∧ q i=11) →
      ∃ j, start≤j ∧ j≤bound ∧ q j=11 ∧
        ∀ i, start≤i → i<j → q i≠11 := by
  classical
  induction bound with
  | zero =>
      intro hex
      obtain ⟨j,hs,hb,hq⟩ := hex
      refine ⟨j,hs,hb,hq,?_⟩
      intro i hsi hij hiq
      omega
  | succ bound ih =>
      intro hex
      by_cases hprev : ∃ i, start≤i ∧ i≤bound ∧ q i=11
      · obtain ⟨j,hs,hb,hq,hleast⟩ := ih hprev
        exact ⟨j,hs,by omega,hq,hleast⟩
      · obtain ⟨j,hs,hb,hq⟩ := hex
        refine ⟨j,hs,hb,hq,?_⟩
        intro i hsi hij hiq
        exact hprev ⟨i,hsi,by omega,hiq⟩

private theorem first_gap (q : Nat → Nat) (L start bound : Nat)
    (hs : start≤bound) (hfit : bound+1<L) (hq : q bound=11)
    (hbinary : ∀ i, i<L → q i=0 ∨ q i=11)
    (hzero : ∀ i, start≤i → i<start+4 → q i=0) :
    ∃ m b, 4≤m ∧ (b=0 ∨ b=11) ∧ start+m+2≤L ∧
      wordPrefix q (start+m+2) =
        wordPrefix q start ++ (List.replicate m 0 ++ [11,b]) := by
  obtain ⟨j,hstart,hbound,hmark,hleast⟩ :=
    least_marked q start bound ⟨bound,hs,Nat.le_refl bound,hq⟩
  have hj : start+4≤j := by
    by_cases hge : start+4≤j
    · exact hge
    · have hz := hzero j hstart (by omega)
      omega
  let m := j-start
  let b := q (j+1)
  have hsum : start+m=j := by dsimp [m]; omega
  have hm : 4≤m := by dsimp [m]; omega
  have hb : b=0 ∨ b=11 := hbinary (j+1) (by omega)
  have hz : ∀ i, i<m → q (start+i)=0 := by
    intro i hi
    have hij : start+i<j := by omega
    rcases hbinary (start+i) (by omega) with hi0 | hi11
    · exact hi0
    · exact False.elim (hleast (start+i) (by omega) hij hi11)
  have hmark' : q (start+m)=11 := by rw [hsum]; exact hmark
  have hb' : q (start+m+1)=b := by
    dsimp [b]
    rw [hsum]
  exact ⟨m,b,hm,hb,by omega,gap_prefix q start m b hz hmark' hb'⟩

/-- Every actual196 source of an overflowing palindromic successor has
an A or B prefix with gap at least4, binary follower, and actual-width fit.
The selected final11 is the first11 after the initial101 or11. -/
theorem actual_overflow_gap_coverage (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (orbit 196 (t+1))) :
    (∃ m b, 4≤m ∧ (b=0 ∨ b=11) ∧ m+5≤L ∧
      wordPrefix (columnSum d L) (m+5)=ZeroGapA.target m b) ∨
    (∃ m b, 4≤m ∧ (b=0 ∨ b=11) ∧ m+4≤L ∧
      wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m b) := by
  have ht : ¬t+1≤100 := fun ht => no_palindrome_through_100 (t+1) ht hpal
  obtain ⟨e,W,he,hlow,_⟩ := numeric196_width_bounds t
  have hLW : L=W := (canonical_unique hcan he).1
  have hL : 7≤L := by omega
  let q := columnSum d L
  change
    (∃ m b, 4≤m ∧ (b=0 ∨ b=11) ∧ m+5≤L ∧
      wordPrefix q (m+5)=ZeroGapA.target m b) ∨
    (∃ m b, 4≤m ∧ (b=0 ∨ b=11) ∧ m+4≤L ∧
      wordPrefix q (m+4)=ZeroGapB.target m b)
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  obtain ⟨_,hbinary⟩ := (step_palindrome_iff_overflow d L hcan.1
    hcan.2.1 hcan.2.2.1 hc).mp hpvalue
  have hsymm : ∀ i, i<L → q i=q (L-1-i) := columnSum_symmetric d L
  have hprefix := SeventhBoundary.remaining_three_seven_prefixes t L d hcan hc hpal
  change wordPrefix q 7=[11,0,11,0,0,0,0] ∨
    wordPrefix q 7=[11,11,0,0,0,0,0] ∨
    wordPrefix q 7=[11,11,0,0,0,0,11] at hprefix
  rcases hprefix with hA | hB
  · have hv : q 0=11 ∧ q 1=0 ∧ q 2=11 ∧ q 3=0 ∧ q 4=0 ∧
        q 5=0 ∧ q 6=0 := by
      simpa [wordPrefix,segment] using hA
    rcases hv with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    have hmark : q (L-3)=11 := by
      have heq := hsymm 2 (by omega)
      have hi : L-1-2=L-3 := by omega
      rw [hi] at heq
      exact heq.symm.trans h2
    have hz : ∀ i, 3≤i → i<3+4 → q i=0 := by
      intro i hi hj
      have hcases : i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨m,b,hm,hb,hfit,hword⟩ :=
      first_gap q L 3 (L-3) (by omega) (by omega) hmark hbinary hz
    have hfront : wordPrefix q 3=[11,0,11] := by
      simp [wordPrefix,segment,h0,h1,h2]
    have hlen : 3+m+2=m+5 := by omega
    rw [hfront] at hword
    exact Or.inl ⟨m,b,hm,hb,by omega,by simpa [hlen,ZeroGapA.target] using hword⟩
  · have hB6 : wordPrefix q 6=[11,11,0,0,0,0] := by
      rcases hB with hB | hB
      all_goals
        have hh := congrArg (fun xs : List Nat => xs.take 6) hB
        simpa [wordPrefix,segment] using hh
    have hv : q 0=11 ∧ q 1=11 ∧ q 2=0 ∧ q 3=0 ∧ q 4=0 ∧ q 5=0 := by
      simpa [wordPrefix,segment] using hB6
    rcases hv with ⟨h0,h1,h2,h3,h4,h5⟩
    have hmark : q (L-2)=11 := by
      have heq := hsymm 1 (by omega)
      have hi : L-1-1=L-2 := by omega
      rw [hi] at heq
      exact heq.symm.trans h1
    have hz : ∀ i, 2≤i → i<2+4 → q i=0 := by
      intro i hi hj
      have hcases : i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨m,b,hm,hb,hfit,hword⟩ :=
      first_gap q L 2 (L-2) (by omega) (by omega) hmark hbinary hz
    have hfront : wordPrefix q 2=[11,11] := by
      simp [wordPrefix,segment,h0,h1]
    have hlen : 2+m+2=m+4 := by omega
    rw [hfront] at hword
    exact Or.inr ⟨m,b,hm,hb,by omega,by simpa [hlen,ZeroGapB.target] using hword⟩

#print axioms actual_overflow_gap_coverage
end Direct196Overflow.ZeroGapCoverage


