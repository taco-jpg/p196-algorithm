import P196.AdjacentDigitStatistics.AdjacentOnes.Certificate00
import P196.AdjacentDigitStatistics.AdjacentOnes.Certificate01
import P196.AdjacentDigitStatistics.AdjacentOnes.Certificate10
import P196.AdjacentDigitStatistics.AdjacentOnes.Certificate11

/-! Assembly of the bounded exhaustive transfer certificates. -/
namespace P196.PaperAdjacentOnes

theorem rank_all : ∀ (a b : Bool) (x : Nat), x < 19 → checkRank a b x=true
  | false,false,0,_ => rank_00_0
  | false,false,1,_ => rank_00_1
  | false,false,2,_ => rank_00_2
  | false,false,3,_ => rank_00_3
  | false,false,4,_ => rank_00_4
  | false,false,5,_ => rank_00_5
  | false,false,6,_ => rank_00_6
  | false,false,7,_ => rank_00_7
  | false,false,8,_ => rank_00_8
  | false,false,9,_ => rank_00_9
  | false,false,10,_ => rank_00_10
  | false,false,11,_ => rank_00_11
  | false,false,12,_ => rank_00_12
  | false,false,13,_ => rank_00_13
  | false,false,14,_ => rank_00_14
  | false,false,15,_ => rank_00_15
  | false,false,16,_ => rank_00_16
  | false,false,17,_ => rank_00_17
  | false,false,18,_ => rank_00_18
  | false,true,0,_ => rank_01_0
  | false,true,1,_ => rank_01_1
  | false,true,2,_ => rank_01_2
  | false,true,3,_ => rank_01_3
  | false,true,4,_ => rank_01_4
  | false,true,5,_ => rank_01_5
  | false,true,6,_ => rank_01_6
  | false,true,7,_ => rank_01_7
  | false,true,8,_ => rank_01_8
  | false,true,9,_ => rank_01_9
  | false,true,10,_ => rank_01_10
  | false,true,11,_ => rank_01_11
  | false,true,12,_ => rank_01_12
  | false,true,13,_ => rank_01_13
  | false,true,14,_ => rank_01_14
  | false,true,15,_ => rank_01_15
  | false,true,16,_ => rank_01_16
  | false,true,17,_ => rank_01_17
  | false,true,18,_ => rank_01_18
  | true,false,0,_ => rank_10_0
  | true,false,1,_ => rank_10_1
  | true,false,2,_ => rank_10_2
  | true,false,3,_ => rank_10_3
  | true,false,4,_ => rank_10_4
  | true,false,5,_ => rank_10_5
  | true,false,6,_ => rank_10_6
  | true,false,7,_ => rank_10_7
  | true,false,8,_ => rank_10_8
  | true,false,9,_ => rank_10_9
  | true,false,10,_ => rank_10_10
  | true,false,11,_ => rank_10_11
  | true,false,12,_ => rank_10_12
  | true,false,13,_ => rank_10_13
  | true,false,14,_ => rank_10_14
  | true,false,15,_ => rank_10_15
  | true,false,16,_ => rank_10_16
  | true,false,17,_ => rank_10_17
  | true,false,18,_ => rank_10_18
  | true,true,0,_ => rank_11_0
  | true,true,1,_ => rank_11_1
  | true,true,2,_ => rank_11_2
  | true,true,3,_ => rank_11_3
  | true,true,4,_ => rank_11_4
  | true,true,5,_ => rank_11_5
  | true,true,6,_ => rank_11_6
  | true,true,7,_ => rank_11_7
  | true,true,8,_ => rank_11_8
  | true,true,9,_ => rank_11_9
  | true,true,10,_ => rank_11_10
  | true,true,11,_ => rank_11_11
  | true,true,12,_ => rank_11_12
  | true,true,13,_ => rank_11_13
  | true,true,14,_ => rank_11_14
  | true,true,15,_ => rank_11_15
  | true,true,16,_ => rank_11_16
  | true,true,17,_ => rank_11_17
  | true,true,18,_ => rank_11_18
  | _,_,x+19,h => by omega

theorem sixth_all : ∀ (a b : Bool) (x : Nat), x < 19 → checkSixth a b x=true
  | false,false,0,_ => sixth_00_0
  | false,false,1,_ => sixth_00_1
  | false,false,2,_ => sixth_00_2
  | false,false,3,_ => sixth_00_3
  | false,false,4,_ => sixth_00_4
  | false,false,5,_ => sixth_00_5
  | false,false,6,_ => sixth_00_6
  | false,false,7,_ => sixth_00_7
  | false,false,8,_ => sixth_00_8
  | false,false,9,_ => sixth_00_9
  | false,false,10,_ => sixth_00_10
  | false,false,11,_ => sixth_00_11
  | false,false,12,_ => sixth_00_12
  | false,false,13,_ => sixth_00_13
  | false,false,14,_ => sixth_00_14
  | false,false,15,_ => sixth_00_15
  | false,false,16,_ => sixth_00_16
  | false,false,17,_ => sixth_00_17
  | false,false,18,_ => sixth_00_18
  | false,true,0,_ => sixth_01_0
  | false,true,1,_ => sixth_01_1
  | false,true,2,_ => sixth_01_2
  | false,true,3,_ => sixth_01_3
  | false,true,4,_ => sixth_01_4
  | false,true,5,_ => sixth_01_5
  | false,true,6,_ => sixth_01_6
  | false,true,7,_ => sixth_01_7
  | false,true,8,_ => sixth_01_8
  | false,true,9,_ => sixth_01_9
  | false,true,10,_ => sixth_01_10
  | false,true,11,_ => sixth_01_11
  | false,true,12,_ => sixth_01_12
  | false,true,13,_ => sixth_01_13
  | false,true,14,_ => sixth_01_14
  | false,true,15,_ => sixth_01_15
  | false,true,16,_ => sixth_01_16
  | false,true,17,_ => sixth_01_17
  | false,true,18,_ => sixth_01_18
  | true,false,0,_ => sixth_10_0
  | true,false,1,_ => sixth_10_1
  | true,false,2,_ => sixth_10_2
  | true,false,3,_ => sixth_10_3
  | true,false,4,_ => sixth_10_4
  | true,false,5,_ => sixth_10_5
  | true,false,6,_ => sixth_10_6
  | true,false,7,_ => sixth_10_7
  | true,false,8,_ => sixth_10_8
  | true,false,9,_ => sixth_10_9
  | true,false,10,_ => sixth_10_10
  | true,false,11,_ => sixth_10_11
  | true,false,12,_ => sixth_10_12
  | true,false,13,_ => sixth_10_13
  | true,false,14,_ => sixth_10_14
  | true,false,15,_ => sixth_10_15
  | true,false,16,_ => sixth_10_16
  | true,false,17,_ => sixth_10_17
  | true,false,18,_ => sixth_10_18
  | true,true,0,_ => sixth_11_0
  | true,true,1,_ => sixth_11_1
  | true,true,2,_ => sixth_11_2
  | true,true,3,_ => sixth_11_3
  | true,true,4,_ => sixth_11_4
  | true,true,5,_ => sixth_11_5
  | true,true,6,_ => sixth_11_6
  | true,true,7,_ => sixth_11_7
  | true,true,8,_ => sixth_11_8
  | true,true,9,_ => sixth_11_9
  | true,true,10,_ => sixth_11_10
  | true,true,11,_ => sixth_11_11
  | true,true,12,_ => sixth_11_12
  | true,true,13,_ => sixth_11_13
  | true,true,14,_ => sixth_11_14
  | true,true,15,_ => sixth_11_15
  | true,true,16,_ => sixth_11_16
  | true,true,17,_ => sixth_11_17
  | true,true,18,_ => sixth_11_18
  | _,_,x+19,h => by omega

theorem fifth_transfer {p : FifthPath} (hp : p ∈ fifthPaths) :
    fifthRankCondition p.fourth p.fifth := by
  obtain ⟨h4,h5⟩ := (mem_fifthPaths_iff p).mp hp
  have hx : p.fourth.start < 19 := by have := h4.start_bound; omega
  have hc := rank_all p.a p.b p.fourth.start hx
  exact of_decide_eq_true ((List.all_eq_true.mp
    ((List.all_eq_true.mp hc) p.fourth ((mem_paths _ _ _ _).mpr h4)))
    p.fifth (mem_allPaths h5))

/-- A complete sixth transfer between recurrent fifth boundaries changes
its fourth-coordinate boundary from 15 to 9, which cannot close in time. -/
theorem sixth_transfer {p : FifthPath} {sixth : Trace}
    (hp : p ∈ fifthPaths)
    (hs : inS p.fourth.start p.fifth.start)
    (ht : inS p.fourth.stop p.fifth.stop)
    (h6 : sixth ∈ allPaths G p.fifth.ports) : p.fourth.start=15 ∧ p.fourth.stop=9 := by
  obtain ⟨h4,h5⟩ := (mem_fifthPaths_iff p).mp hp
  have hx : p.fourth.start < 19 := by have := h4.start_bound; omega
  have hc := sixth_all p.a p.b p.fourth.start hx
  have h1 := (List.all_eq_true.mp hc) p.fourth ((mem_paths _ _ _ _).mpr h4)
  have h2 := (List.all_eq_true.mp h1) p.fifth (mem_allPaths h5)
  rw [if_pos (And.intro hs ht)] at h2
  exact of_decide_eq_true ((List.all_eq_true.mp h2) sixth h6)

end P196.PaperAdjacentOnes
