import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.LeftFiveEval

namespace PeriodicCapReturn.LeftFiveCheck
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A kernel slice has19 roots; explicit intermediate rows preserve the original block. -/
private def row (s a b c : Nat) : Bool :=
  (List.range 19).all (fun d=>Eval.eagerRejectNine s a b c d)

private theorem block_of_rows (s a b : Nat)
    (h : ∀ c∈List.range 19, row s a b c=true) : block s a b=true := by
  simpa only [block,row,List.all_eq_true,Eval.eagerRejectNine_eq] using h

private theorem certificate_of_blocks (s a : Nat)
    (h : ∀ b∈List.range 19, block s a b=true) : certificate s a=true := by
  simpa only [certificate,List.all_eq_true] using h

private theorem r0_0 : row 1 18 0 0=true := by decide +kernel
private theorem r0_1 : row 1 18 0 1=true := by decide +kernel
private theorem r0_2 : row 1 18 0 2=true := by decide +kernel
private theorem r0_3 : row 1 18 0 3=true := by decide +kernel
private theorem r0_4 : row 1 18 0 4=true := by decide +kernel
private theorem r0_5 : row 1 18 0 5=true := by decide +kernel
private theorem r0_6 : row 1 18 0 6=true := by decide +kernel
private theorem r0_7 : row 1 18 0 7=true := by decide +kernel
private theorem r0_8 : row 1 18 0 8=true := by decide +kernel
private theorem r0_9 : row 1 18 0 9=true := by decide +kernel
private theorem r0_10 : row 1 18 0 10=true := by decide +kernel
private theorem r0_11 : row 1 18 0 11=true := by decide +kernel
private theorem r0_12 : row 1 18 0 12=true := by decide +kernel
private theorem r0_13 : row 1 18 0 13=true := by decide +kernel
private theorem r0_14 : row 1 18 0 14=true := by decide +kernel
private theorem r0_15 : row 1 18 0 15=true := by decide +kernel
private theorem r0_16 : row 1 18 0 16=true := by decide +kernel
private theorem r0_17 : row 1 18 0 17=true := by decide +kernel
private theorem r0_18 : row 1 18 0 18=true := by decide +kernel

private theorem b0 : block 1 18 0=true := by
  apply block_of_rows 1 18 0
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r0_0
  · exact r0_1
  · exact r0_2
  · exact r0_3
  · exact r0_4
  · exact r0_5
  · exact r0_6
  · exact r0_7
  · exact r0_8
  · exact r0_9
  · exact r0_10
  · exact r0_11
  · exact r0_12
  · exact r0_13
  · exact r0_14
  · exact r0_15
  · exact r0_16
  · exact r0_17
  · exact r0_18

#check b0

private theorem r1_0 : row 1 18 1 0=true := by decide +kernel
private theorem r1_1 : row 1 18 1 1=true := by decide +kernel
private theorem r1_2 : row 1 18 1 2=true := by decide +kernel
private theorem r1_3 : row 1 18 1 3=true := by decide +kernel
private theorem r1_4 : row 1 18 1 4=true := by decide +kernel
private theorem r1_5 : row 1 18 1 5=true := by decide +kernel
private theorem r1_6 : row 1 18 1 6=true := by decide +kernel
private theorem r1_7 : row 1 18 1 7=true := by decide +kernel
private theorem r1_8 : row 1 18 1 8=true := by decide +kernel
private theorem r1_9 : row 1 18 1 9=true := by decide +kernel
private theorem r1_10 : row 1 18 1 10=true := by decide +kernel
private theorem r1_11 : row 1 18 1 11=true := by decide +kernel
private theorem r1_12 : row 1 18 1 12=true := by decide +kernel
private theorem r1_13 : row 1 18 1 13=true := by decide +kernel
private theorem r1_14 : row 1 18 1 14=true := by decide +kernel
private theorem r1_15 : row 1 18 1 15=true := by decide +kernel
private theorem r1_16 : row 1 18 1 16=true := by decide +kernel
private theorem r1_17 : row 1 18 1 17=true := by decide +kernel
private theorem r1_18 : row 1 18 1 18=true := by decide +kernel

private theorem b1 : block 1 18 1=true := by
  apply block_of_rows 1 18 1
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_0
  · exact r1_1
  · exact r1_2
  · exact r1_3
  · exact r1_4
  · exact r1_5
  · exact r1_6
  · exact r1_7
  · exact r1_8
  · exact r1_9
  · exact r1_10
  · exact r1_11
  · exact r1_12
  · exact r1_13
  · exact r1_14
  · exact r1_15
  · exact r1_16
  · exact r1_17
  · exact r1_18

#check b1

private theorem r2_0 : row 1 18 2 0=true := by decide +kernel
private theorem r2_1 : row 1 18 2 1=true := by decide +kernel
private theorem r2_2 : row 1 18 2 2=true := by decide +kernel
private theorem r2_3 : row 1 18 2 3=true := by decide +kernel
private theorem r2_4 : row 1 18 2 4=true := by decide +kernel
private theorem r2_5 : row 1 18 2 5=true := by decide +kernel
private theorem r2_6 : row 1 18 2 6=true := by decide +kernel
private theorem r2_7 : row 1 18 2 7=true := by decide +kernel
private theorem r2_8 : row 1 18 2 8=true := by decide +kernel
private theorem r2_9 : row 1 18 2 9=true := by decide +kernel
private theorem r2_10 : row 1 18 2 10=true := by decide +kernel
private theorem r2_11 : row 1 18 2 11=true := by decide +kernel
private theorem r2_12 : row 1 18 2 12=true := by decide +kernel
private theorem r2_13 : row 1 18 2 13=true := by decide +kernel
private theorem r2_14 : row 1 18 2 14=true := by decide +kernel
private theorem r2_15 : row 1 18 2 15=true := by decide +kernel
private theorem r2_16 : row 1 18 2 16=true := by decide +kernel
private theorem r2_17 : row 1 18 2 17=true := by decide +kernel
private theorem r2_18 : row 1 18 2 18=true := by decide +kernel

private theorem b2 : block 1 18 2=true := by
  apply block_of_rows 1 18 2
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r2_0
  · exact r2_1
  · exact r2_2
  · exact r2_3
  · exact r2_4
  · exact r2_5
  · exact r2_6
  · exact r2_7
  · exact r2_8
  · exact r2_9
  · exact r2_10
  · exact r2_11
  · exact r2_12
  · exact r2_13
  · exact r2_14
  · exact r2_15
  · exact r2_16
  · exact r2_17
  · exact r2_18

#check b2

private theorem r3_0 : row 1 18 3 0=true := by decide +kernel
private theorem r3_1 : row 1 18 3 1=true := by decide +kernel
private theorem r3_2 : row 1 18 3 2=true := by decide +kernel
private theorem r3_3 : row 1 18 3 3=true := by decide +kernel
private theorem r3_4 : row 1 18 3 4=true := by decide +kernel
private theorem r3_5 : row 1 18 3 5=true := by decide +kernel
private theorem r3_6 : row 1 18 3 6=true := by decide +kernel
private theorem r3_7 : row 1 18 3 7=true := by decide +kernel
private theorem r3_8 : row 1 18 3 8=true := by decide +kernel
private theorem r3_9 : row 1 18 3 9=true := by decide +kernel
private theorem r3_10 : row 1 18 3 10=true := by decide +kernel
private theorem r3_11 : row 1 18 3 11=true := by decide +kernel
private theorem r3_12 : row 1 18 3 12=true := by decide +kernel
private theorem r3_13 : row 1 18 3 13=true := by decide +kernel
private theorem r3_14 : row 1 18 3 14=true := by decide +kernel
private theorem r3_15 : row 1 18 3 15=true := by decide +kernel
private theorem r3_16 : row 1 18 3 16=true := by decide +kernel
private theorem r3_17 : row 1 18 3 17=true := by decide +kernel
private theorem r3_18 : row 1 18 3 18=true := by decide +kernel

private theorem b3 : block 1 18 3=true := by
  apply block_of_rows 1 18 3
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r3_0
  · exact r3_1
  · exact r3_2
  · exact r3_3
  · exact r3_4
  · exact r3_5
  · exact r3_6
  · exact r3_7
  · exact r3_8
  · exact r3_9
  · exact r3_10
  · exact r3_11
  · exact r3_12
  · exact r3_13
  · exact r3_14
  · exact r3_15
  · exact r3_16
  · exact r3_17
  · exact r3_18

#check b3

private theorem r4_0 : row 1 18 4 0=true := by decide +kernel
private theorem r4_1 : row 1 18 4 1=true := by decide +kernel
private theorem r4_2 : row 1 18 4 2=true := by decide +kernel
private theorem r4_3 : row 1 18 4 3=true := by decide +kernel
private theorem r4_4 : row 1 18 4 4=true := by decide +kernel
private theorem r4_5 : row 1 18 4 5=true := by decide +kernel
private theorem r4_6 : row 1 18 4 6=true := by decide +kernel
private theorem r4_7 : row 1 18 4 7=true := by decide +kernel
private theorem r4_8 : row 1 18 4 8=true := by decide +kernel
private theorem r4_9 : row 1 18 4 9=true := by decide +kernel
private theorem r4_10 : row 1 18 4 10=true := by decide +kernel
private theorem r4_11 : row 1 18 4 11=true := by decide +kernel
private theorem r4_12 : row 1 18 4 12=true := by decide +kernel
private theorem r4_13 : row 1 18 4 13=true := by decide +kernel
private theorem r4_14 : row 1 18 4 14=true := by decide +kernel
private theorem r4_15 : row 1 18 4 15=true := by decide +kernel
private theorem r4_16 : row 1 18 4 16=true := by decide +kernel
private theorem r4_17 : row 1 18 4 17=true := by decide +kernel
private theorem r4_18 : row 1 18 4 18=true := by decide +kernel

private theorem b4 : block 1 18 4=true := by
  apply block_of_rows 1 18 4
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r4_0
  · exact r4_1
  · exact r4_2
  · exact r4_3
  · exact r4_4
  · exact r4_5
  · exact r4_6
  · exact r4_7
  · exact r4_8
  · exact r4_9
  · exact r4_10
  · exact r4_11
  · exact r4_12
  · exact r4_13
  · exact r4_14
  · exact r4_15
  · exact r4_16
  · exact r4_17
  · exact r4_18

#check b4

private theorem r5_0 : row 1 18 5 0=true := by decide +kernel
private theorem r5_1 : row 1 18 5 1=true := by decide +kernel
private theorem r5_2 : row 1 18 5 2=true := by decide +kernel
private theorem r5_3 : row 1 18 5 3=true := by decide +kernel
private theorem r5_4 : row 1 18 5 4=true := by decide +kernel
private theorem r5_5 : row 1 18 5 5=true := by decide +kernel
private theorem r5_6 : row 1 18 5 6=true := by decide +kernel
private theorem r5_7 : row 1 18 5 7=true := by decide +kernel
private theorem r5_8 : row 1 18 5 8=true := by decide +kernel
private theorem r5_9 : row 1 18 5 9=true := by decide +kernel
private theorem r5_10 : row 1 18 5 10=true := by decide +kernel
private theorem r5_11 : row 1 18 5 11=true := by decide +kernel
private theorem r5_12 : row 1 18 5 12=true := by decide +kernel
private theorem r5_13 : row 1 18 5 13=true := by decide +kernel
private theorem r5_14 : row 1 18 5 14=true := by decide +kernel
private theorem r5_15 : row 1 18 5 15=true := by decide +kernel
private theorem r5_16 : row 1 18 5 16=true := by decide +kernel
private theorem r5_17 : row 1 18 5 17=true := by decide +kernel
private theorem r5_18 : row 1 18 5 18=true := by decide +kernel

private theorem b5 : block 1 18 5=true := by
  apply block_of_rows 1 18 5
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r5_0
  · exact r5_1
  · exact r5_2
  · exact r5_3
  · exact r5_4
  · exact r5_5
  · exact r5_6
  · exact r5_7
  · exact r5_8
  · exact r5_9
  · exact r5_10
  · exact r5_11
  · exact r5_12
  · exact r5_13
  · exact r5_14
  · exact r5_15
  · exact r5_16
  · exact r5_17
  · exact r5_18

#check b5

private theorem r6_0 : row 1 18 6 0=true := by decide +kernel
private theorem r6_1 : row 1 18 6 1=true := by decide +kernel
private theorem r6_2 : row 1 18 6 2=true := by decide +kernel
private theorem r6_3 : row 1 18 6 3=true := by decide +kernel
private theorem r6_4 : row 1 18 6 4=true := by decide +kernel
private theorem r6_5 : row 1 18 6 5=true := by decide +kernel
private theorem r6_6 : row 1 18 6 6=true := by decide +kernel
private theorem r6_7 : row 1 18 6 7=true := by decide +kernel
private theorem r6_8 : row 1 18 6 8=true := by decide +kernel
private theorem r6_9 : row 1 18 6 9=true := by decide +kernel
private theorem r6_10 : row 1 18 6 10=true := by decide +kernel
private theorem r6_11 : row 1 18 6 11=true := by decide +kernel
private theorem r6_12 : row 1 18 6 12=true := by decide +kernel
private theorem r6_13 : row 1 18 6 13=true := by decide +kernel
private theorem r6_14 : row 1 18 6 14=true := by decide +kernel
private theorem r6_15 : row 1 18 6 15=true := by decide +kernel
private theorem r6_16 : row 1 18 6 16=true := by decide +kernel
private theorem r6_17 : row 1 18 6 17=true := by decide +kernel
private theorem r6_18 : row 1 18 6 18=true := by decide +kernel

private theorem b6 : block 1 18 6=true := by
  apply block_of_rows 1 18 6
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r6_0
  · exact r6_1
  · exact r6_2
  · exact r6_3
  · exact r6_4
  · exact r6_5
  · exact r6_6
  · exact r6_7
  · exact r6_8
  · exact r6_9
  · exact r6_10
  · exact r6_11
  · exact r6_12
  · exact r6_13
  · exact r6_14
  · exact r6_15
  · exact r6_16
  · exact r6_17
  · exact r6_18

#check b6

private theorem r7_0 : row 1 18 7 0=true := by decide +kernel
private theorem r7_1 : row 1 18 7 1=true := by decide +kernel
private theorem r7_2 : row 1 18 7 2=true := by decide +kernel
private theorem r7_3 : row 1 18 7 3=true := by decide +kernel
private theorem r7_4 : row 1 18 7 4=true := by decide +kernel
private theorem r7_5 : row 1 18 7 5=true := by decide +kernel
private theorem r7_6 : row 1 18 7 6=true := by decide +kernel
private theorem r7_7 : row 1 18 7 7=true := by decide +kernel
private theorem r7_8 : row 1 18 7 8=true := by decide +kernel
private theorem r7_9 : row 1 18 7 9=true := by decide +kernel
private theorem r7_10 : row 1 18 7 10=true := by decide +kernel
private theorem r7_11 : row 1 18 7 11=true := by decide +kernel
private theorem r7_12 : row 1 18 7 12=true := by decide +kernel
private theorem r7_13 : row 1 18 7 13=true := by decide +kernel
private theorem r7_14 : row 1 18 7 14=true := by decide +kernel
private theorem r7_15 : row 1 18 7 15=true := by decide +kernel
private theorem r7_16 : row 1 18 7 16=true := by decide +kernel
private theorem r7_17 : row 1 18 7 17=true := by decide +kernel
private theorem r7_18 : row 1 18 7 18=true := by decide +kernel

private theorem b7 : block 1 18 7=true := by
  apply block_of_rows 1 18 7
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r7_0
  · exact r7_1
  · exact r7_2
  · exact r7_3
  · exact r7_4
  · exact r7_5
  · exact r7_6
  · exact r7_7
  · exact r7_8
  · exact r7_9
  · exact r7_10
  · exact r7_11
  · exact r7_12
  · exact r7_13
  · exact r7_14
  · exact r7_15
  · exact r7_16
  · exact r7_17
  · exact r7_18

#check b7

private theorem r8_0 : row 1 18 8 0=true := by decide +kernel
private theorem r8_1 : row 1 18 8 1=true := by decide +kernel
private theorem r8_2 : row 1 18 8 2=true := by decide +kernel
private theorem r8_3 : row 1 18 8 3=true := by decide +kernel
private theorem r8_4 : row 1 18 8 4=true := by decide +kernel
private theorem r8_5 : row 1 18 8 5=true := by decide +kernel
private theorem r8_6 : row 1 18 8 6=true := by decide +kernel
private theorem r8_7 : row 1 18 8 7=true := by decide +kernel
private theorem r8_8 : row 1 18 8 8=true := by decide +kernel
private theorem r8_9 : row 1 18 8 9=true := by decide +kernel
private theorem r8_10 : row 1 18 8 10=true := by decide +kernel
private theorem r8_11 : row 1 18 8 11=true := by decide +kernel
private theorem r8_12 : row 1 18 8 12=true := by decide +kernel
private theorem r8_13 : row 1 18 8 13=true := by decide +kernel
private theorem r8_14 : row 1 18 8 14=true := by decide +kernel
private theorem r8_15 : row 1 18 8 15=true := by decide +kernel
private theorem r8_16 : row 1 18 8 16=true := by decide +kernel
private theorem r8_17 : row 1 18 8 17=true := by decide +kernel
private theorem r8_18 : row 1 18 8 18=true := by decide +kernel

private theorem b8 : block 1 18 8=true := by
  apply block_of_rows 1 18 8
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r8_0
  · exact r8_1
  · exact r8_2
  · exact r8_3
  · exact r8_4
  · exact r8_5
  · exact r8_6
  · exact r8_7
  · exact r8_8
  · exact r8_9
  · exact r8_10
  · exact r8_11
  · exact r8_12
  · exact r8_13
  · exact r8_14
  · exact r8_15
  · exact r8_16
  · exact r8_17
  · exact r8_18

#check b8

private theorem r9_0 : row 1 18 9 0=true := by decide +kernel
private theorem r9_1 : row 1 18 9 1=true := by decide +kernel
private theorem r9_2 : row 1 18 9 2=true := by decide +kernel
private theorem r9_3 : row 1 18 9 3=true := by decide +kernel
private theorem r9_4 : row 1 18 9 4=true := by decide +kernel
private theorem r9_5 : row 1 18 9 5=true := by decide +kernel
private theorem r9_6 : row 1 18 9 6=true := by decide +kernel
private theorem r9_7 : row 1 18 9 7=true := by decide +kernel
private theorem r9_8 : row 1 18 9 8=true := by decide +kernel
private theorem r9_9 : row 1 18 9 9=true := by decide +kernel
private theorem r9_10 : row 1 18 9 10=true := by decide +kernel
private theorem r9_11 : row 1 18 9 11=true := by decide +kernel
private theorem r9_12 : row 1 18 9 12=true := by decide +kernel
private theorem r9_13 : row 1 18 9 13=true := by decide +kernel
private theorem r9_14 : row 1 18 9 14=true := by decide +kernel
private theorem r9_15 : row 1 18 9 15=true := by decide +kernel
private theorem r9_16 : row 1 18 9 16=true := by decide +kernel
private theorem r9_17 : row 1 18 9 17=true := by decide +kernel
private theorem r9_18 : row 1 18 9 18=true := by decide +kernel

private theorem b9 : block 1 18 9=true := by
  apply block_of_rows 1 18 9
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r9_0
  · exact r9_1
  · exact r9_2
  · exact r9_3
  · exact r9_4
  · exact r9_5
  · exact r9_6
  · exact r9_7
  · exact r9_8
  · exact r9_9
  · exact r9_10
  · exact r9_11
  · exact r9_12
  · exact r9_13
  · exact r9_14
  · exact r9_15
  · exact r9_16
  · exact r9_17
  · exact r9_18

#check b9

private theorem r10_0 : row 1 18 10 0=true := by decide +kernel
private theorem r10_1 : row 1 18 10 1=true := by decide +kernel
private theorem r10_2 : row 1 18 10 2=true := by decide +kernel
private theorem r10_3 : row 1 18 10 3=true := by decide +kernel
private theorem r10_4 : row 1 18 10 4=true := by decide +kernel
private theorem r10_5 : row 1 18 10 5=true := by decide +kernel
private theorem r10_6 : row 1 18 10 6=true := by decide +kernel
private theorem r10_7 : row 1 18 10 7=true := by decide +kernel
private theorem r10_8 : row 1 18 10 8=true := by decide +kernel
private theorem r10_9 : row 1 18 10 9=true := by decide +kernel
private theorem r10_10 : row 1 18 10 10=true := by decide +kernel
private theorem r10_11 : row 1 18 10 11=true := by decide +kernel
private theorem r10_12 : row 1 18 10 12=true := by decide +kernel
private theorem r10_13 : row 1 18 10 13=true := by decide +kernel
private theorem r10_14 : row 1 18 10 14=true := by decide +kernel
private theorem r10_15 : row 1 18 10 15=true := by decide +kernel
private theorem r10_16 : row 1 18 10 16=true := by decide +kernel
private theorem r10_17 : row 1 18 10 17=true := by decide +kernel
private theorem r10_18 : row 1 18 10 18=true := by decide +kernel

private theorem b10 : block 1 18 10=true := by
  apply block_of_rows 1 18 10
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r10_0
  · exact r10_1
  · exact r10_2
  · exact r10_3
  · exact r10_4
  · exact r10_5
  · exact r10_6
  · exact r10_7
  · exact r10_8
  · exact r10_9
  · exact r10_10
  · exact r10_11
  · exact r10_12
  · exact r10_13
  · exact r10_14
  · exact r10_15
  · exact r10_16
  · exact r10_17
  · exact r10_18

#check b10

private theorem r11_0 : row 1 18 11 0=true := by decide +kernel
private theorem r11_1 : row 1 18 11 1=true := by decide +kernel
private theorem r11_2 : row 1 18 11 2=true := by decide +kernel
private theorem r11_3 : row 1 18 11 3=true := by decide +kernel
private theorem r11_4 : row 1 18 11 4=true := by decide +kernel
private theorem r11_5 : row 1 18 11 5=true := by decide +kernel
private theorem r11_6 : row 1 18 11 6=true := by decide +kernel
private theorem r11_7 : row 1 18 11 7=true := by decide +kernel
private theorem r11_8 : row 1 18 11 8=true := by decide +kernel
private theorem r11_9 : row 1 18 11 9=true := by decide +kernel
private theorem r11_10 : row 1 18 11 10=true := by decide +kernel
private theorem r11_11 : row 1 18 11 11=true := by decide +kernel
private theorem r11_12 : row 1 18 11 12=true := by decide +kernel
private theorem r11_13 : row 1 18 11 13=true := by decide +kernel
private theorem r11_14 : row 1 18 11 14=true := by decide +kernel
private theorem r11_15 : row 1 18 11 15=true := by decide +kernel
private theorem r11_16 : row 1 18 11 16=true := by decide +kernel
private theorem r11_17 : row 1 18 11 17=true := by decide +kernel
private theorem r11_18 : row 1 18 11 18=true := by decide +kernel

private theorem b11 : block 1 18 11=true := by
  apply block_of_rows 1 18 11
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r11_0
  · exact r11_1
  · exact r11_2
  · exact r11_3
  · exact r11_4
  · exact r11_5
  · exact r11_6
  · exact r11_7
  · exact r11_8
  · exact r11_9
  · exact r11_10
  · exact r11_11
  · exact r11_12
  · exact r11_13
  · exact r11_14
  · exact r11_15
  · exact r11_16
  · exact r11_17
  · exact r11_18

#check b11

private theorem r12_0 : row 1 18 12 0=true := by decide +kernel
private theorem r12_1 : row 1 18 12 1=true := by decide +kernel
private theorem r12_2 : row 1 18 12 2=true := by decide +kernel
private theorem r12_3 : row 1 18 12 3=true := by decide +kernel
private theorem r12_4 : row 1 18 12 4=true := by decide +kernel
private theorem r12_5 : row 1 18 12 5=true := by decide +kernel
private theorem r12_6 : row 1 18 12 6=true := by decide +kernel
private theorem r12_7 : row 1 18 12 7=true := by decide +kernel
private theorem r12_8 : row 1 18 12 8=true := by decide +kernel
private theorem r12_9 : row 1 18 12 9=true := by decide +kernel
private theorem r12_10 : row 1 18 12 10=true := by decide +kernel
private theorem r12_11 : row 1 18 12 11=true := by decide +kernel
private theorem r12_12 : row 1 18 12 12=true := by decide +kernel
private theorem r12_13 : row 1 18 12 13=true := by decide +kernel
private theorem r12_14 : row 1 18 12 14=true := by decide +kernel
private theorem r12_15 : row 1 18 12 15=true := by decide +kernel
private theorem r12_16 : row 1 18 12 16=true := by decide +kernel
private theorem r12_17 : row 1 18 12 17=true := by decide +kernel
private theorem r12_18 : row 1 18 12 18=true := by decide +kernel

private theorem b12 : block 1 18 12=true := by
  apply block_of_rows 1 18 12
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r12_0
  · exact r12_1
  · exact r12_2
  · exact r12_3
  · exact r12_4
  · exact r12_5
  · exact r12_6
  · exact r12_7
  · exact r12_8
  · exact r12_9
  · exact r12_10
  · exact r12_11
  · exact r12_12
  · exact r12_13
  · exact r12_14
  · exact r12_15
  · exact r12_16
  · exact r12_17
  · exact r12_18

#check b12

private theorem r13_0 : row 1 18 13 0=true := by decide +kernel
private theorem r13_1 : row 1 18 13 1=true := by decide +kernel
private theorem r13_2 : row 1 18 13 2=true := by decide +kernel
private theorem r13_3 : row 1 18 13 3=true := by decide +kernel
private theorem r13_4 : row 1 18 13 4=true := by decide +kernel
private theorem r13_5 : row 1 18 13 5=true := by decide +kernel
private theorem r13_6 : row 1 18 13 6=true := by decide +kernel
private theorem r13_7 : row 1 18 13 7=true := by decide +kernel
private theorem r13_8 : row 1 18 13 8=true := by decide +kernel
private theorem r13_9 : row 1 18 13 9=true := by decide +kernel
private theorem r13_10 : row 1 18 13 10=true := by decide +kernel
private theorem r13_11 : row 1 18 13 11=true := by decide +kernel
private theorem r13_12 : row 1 18 13 12=true := by decide +kernel
private theorem r13_13 : row 1 18 13 13=true := by decide +kernel
private theorem r13_14 : row 1 18 13 14=true := by decide +kernel
private theorem r13_15 : row 1 18 13 15=true := by decide +kernel
private theorem r13_16 : row 1 18 13 16=true := by decide +kernel
private theorem r13_17 : row 1 18 13 17=true := by decide +kernel
private theorem r13_18 : row 1 18 13 18=true := by decide +kernel

private theorem b13 : block 1 18 13=true := by
  apply block_of_rows 1 18 13
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r13_0
  · exact r13_1
  · exact r13_2
  · exact r13_3
  · exact r13_4
  · exact r13_5
  · exact r13_6
  · exact r13_7
  · exact r13_8
  · exact r13_9
  · exact r13_10
  · exact r13_11
  · exact r13_12
  · exact r13_13
  · exact r13_14
  · exact r13_15
  · exact r13_16
  · exact r13_17
  · exact r13_18

#check b13

private theorem r14_0 : row 1 18 14 0=true := by decide +kernel
private theorem r14_1 : row 1 18 14 1=true := by decide +kernel
private theorem r14_2 : row 1 18 14 2=true := by decide +kernel
private theorem r14_3 : row 1 18 14 3=true := by decide +kernel
private theorem r14_4 : row 1 18 14 4=true := by decide +kernel
private theorem r14_5 : row 1 18 14 5=true := by decide +kernel
private theorem r14_6 : row 1 18 14 6=true := by decide +kernel
private theorem r14_7 : row 1 18 14 7=true := by decide +kernel
private theorem r14_8 : row 1 18 14 8=true := by decide +kernel
private theorem r14_9 : row 1 18 14 9=true := by decide +kernel
private theorem r14_10 : row 1 18 14 10=true := by decide +kernel
private theorem r14_11 : row 1 18 14 11=true := by decide +kernel
private theorem r14_12 : row 1 18 14 12=true := by decide +kernel
private theorem r14_13 : row 1 18 14 13=true := by decide +kernel
private theorem r14_14 : row 1 18 14 14=true := by decide +kernel
private theorem r14_15 : row 1 18 14 15=true := by decide +kernel
private theorem r14_16 : row 1 18 14 16=true := by decide +kernel
private theorem r14_17 : row 1 18 14 17=true := by decide +kernel
private theorem r14_18 : row 1 18 14 18=true := by decide +kernel

private theorem b14 : block 1 18 14=true := by
  apply block_of_rows 1 18 14
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r14_0
  · exact r14_1
  · exact r14_2
  · exact r14_3
  · exact r14_4
  · exact r14_5
  · exact r14_6
  · exact r14_7
  · exact r14_8
  · exact r14_9
  · exact r14_10
  · exact r14_11
  · exact r14_12
  · exact r14_13
  · exact r14_14
  · exact r14_15
  · exact r14_16
  · exact r14_17
  · exact r14_18

#check b14

private theorem r15_0 : row 1 18 15 0=true := by decide +kernel
private theorem r15_1 : row 1 18 15 1=true := by decide +kernel
private theorem r15_2 : row 1 18 15 2=true := by decide +kernel
private theorem r15_3 : row 1 18 15 3=true := by decide +kernel
private theorem r15_4 : row 1 18 15 4=true := by decide +kernel
private theorem r15_5 : row 1 18 15 5=true := by decide +kernel
private theorem r15_6 : row 1 18 15 6=true := by decide +kernel
private theorem r15_7 : row 1 18 15 7=true := by decide +kernel
private theorem r15_8 : row 1 18 15 8=true := by decide +kernel
private theorem r15_9 : row 1 18 15 9=true := by decide +kernel
private theorem r15_10 : row 1 18 15 10=true := by decide +kernel
private theorem r15_11 : row 1 18 15 11=true := by decide +kernel
private theorem r15_12 : row 1 18 15 12=true := by decide +kernel
private theorem r15_13 : row 1 18 15 13=true := by decide +kernel
private theorem r15_14 : row 1 18 15 14=true := by decide +kernel
private theorem r15_15 : row 1 18 15 15=true := by decide +kernel
private theorem r15_16 : row 1 18 15 16=true := by decide +kernel
private theorem r15_17 : row 1 18 15 17=true := by decide +kernel
private theorem r15_18 : row 1 18 15 18=true := by decide +kernel

private theorem b15 : block 1 18 15=true := by
  apply block_of_rows 1 18 15
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r15_0
  · exact r15_1
  · exact r15_2
  · exact r15_3
  · exact r15_4
  · exact r15_5
  · exact r15_6
  · exact r15_7
  · exact r15_8
  · exact r15_9
  · exact r15_10
  · exact r15_11
  · exact r15_12
  · exact r15_13
  · exact r15_14
  · exact r15_15
  · exact r15_16
  · exact r15_17
  · exact r15_18

#check b15

private theorem r16_0 : row 1 18 16 0=true := by decide +kernel
private theorem r16_1 : row 1 18 16 1=true := by decide +kernel
private theorem r16_2 : row 1 18 16 2=true := by decide +kernel
private theorem r16_3 : row 1 18 16 3=true := by decide +kernel
private theorem r16_4 : row 1 18 16 4=true := by decide +kernel
private theorem r16_5 : row 1 18 16 5=true := by decide +kernel
private theorem r16_6 : row 1 18 16 6=true := by decide +kernel
private theorem r16_7 : row 1 18 16 7=true := by decide +kernel
private theorem r16_8 : row 1 18 16 8=true := by decide +kernel
private theorem r16_9 : row 1 18 16 9=true := by decide +kernel
private theorem r16_10 : row 1 18 16 10=true := by decide +kernel
private theorem r16_11 : row 1 18 16 11=true := by decide +kernel
private theorem r16_12 : row 1 18 16 12=true := by decide +kernel
private theorem r16_13 : row 1 18 16 13=true := by decide +kernel
private theorem r16_14 : row 1 18 16 14=true := by decide +kernel
private theorem r16_15 : row 1 18 16 15=true := by decide +kernel
private theorem r16_16 : row 1 18 16 16=true := by decide +kernel
private theorem r16_17 : row 1 18 16 17=true := by decide +kernel
private theorem r16_18 : row 1 18 16 18=true := by decide +kernel

private theorem b16 : block 1 18 16=true := by
  apply block_of_rows 1 18 16
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r16_0
  · exact r16_1
  · exact r16_2
  · exact r16_3
  · exact r16_4
  · exact r16_5
  · exact r16_6
  · exact r16_7
  · exact r16_8
  · exact r16_9
  · exact r16_10
  · exact r16_11
  · exact r16_12
  · exact r16_13
  · exact r16_14
  · exact r16_15
  · exact r16_16
  · exact r16_17
  · exact r16_18

#check b16

private theorem r17_0 : row 1 18 17 0=true := by decide +kernel
private theorem r17_1 : row 1 18 17 1=true := by decide +kernel
private theorem r17_2 : row 1 18 17 2=true := by decide +kernel
private theorem r17_3 : row 1 18 17 3=true := by decide +kernel
private theorem r17_4 : row 1 18 17 4=true := by decide +kernel
private theorem r17_5 : row 1 18 17 5=true := by decide +kernel
private theorem r17_6 : row 1 18 17 6=true := by decide +kernel
private theorem r17_7 : row 1 18 17 7=true := by decide +kernel
private theorem r17_8 : row 1 18 17 8=true := by decide +kernel
private theorem r17_9 : row 1 18 17 9=true := by decide +kernel
private theorem r17_10 : row 1 18 17 10=true := by decide +kernel
private theorem r17_11 : row 1 18 17 11=true := by decide +kernel
private theorem r17_12 : row 1 18 17 12=true := by decide +kernel
private theorem r17_13 : row 1 18 17 13=true := by decide +kernel
private theorem r17_14 : row 1 18 17 14=true := by decide +kernel
private theorem r17_15 : row 1 18 17 15=true := by decide +kernel
private theorem r17_16 : row 1 18 17 16=true := by decide +kernel
private theorem r17_17 : row 1 18 17 17=true := by decide +kernel
private theorem r17_18 : row 1 18 17 18=true := by decide +kernel

private theorem b17 : block 1 18 17=true := by
  apply block_of_rows 1 18 17
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r17_0
  · exact r17_1
  · exact r17_2
  · exact r17_3
  · exact r17_4
  · exact r17_5
  · exact r17_6
  · exact r17_7
  · exact r17_8
  · exact r17_9
  · exact r17_10
  · exact r17_11
  · exact r17_12
  · exact r17_13
  · exact r17_14
  · exact r17_15
  · exact r17_16
  · exact r17_17
  · exact r17_18

#check b17

private theorem r18_0 : row 1 18 18 0=true := by decide +kernel
private theorem r18_1 : row 1 18 18 1=true := by decide +kernel
private theorem r18_2 : row 1 18 18 2=true := by decide +kernel
private theorem r18_3 : row 1 18 18 3=true := by decide +kernel
private theorem r18_4 : row 1 18 18 4=true := by decide +kernel
private theorem r18_5 : row 1 18 18 5=true := by decide +kernel
private theorem r18_6 : row 1 18 18 6=true := by decide +kernel
private theorem r18_7 : row 1 18 18 7=true := by decide +kernel
private theorem r18_8 : row 1 18 18 8=true := by decide +kernel
private theorem r18_9 : row 1 18 18 9=true := by decide +kernel
private theorem r18_10 : row 1 18 18 10=true := by decide +kernel
private theorem r18_11 : row 1 18 18 11=true := by decide +kernel
private theorem r18_12 : row 1 18 18 12=true := by decide +kernel
private theorem r18_13 : row 1 18 18 13=true := by decide +kernel
private theorem r18_14 : row 1 18 18 14=true := by decide +kernel
private theorem r18_15 : row 1 18 18 15=true := by decide +kernel
private theorem r18_16 : row 1 18 18 16=true := by decide +kernel
private theorem r18_17 : row 1 18 18 17=true := by decide +kernel
private theorem r18_18 : row 1 18 18 18=true := by decide +kernel

private theorem b18 : block 1 18 18=true := by
  apply block_of_rows 1 18 18
  intro c hc
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r18_0
  · exact r18_1
  · exact r18_2
  · exact r18_3
  · exact r18_4
  · exact r18_5
  · exact r18_6
  · exact r18_7
  · exact r18_8
  · exact r18_9
  · exact r18_10
  · exact r18_11
  · exact r18_12
  · exact r18_13
  · exact r18_14
  · exact r18_15
  · exact r18_16
  · exact r18_17
  · exact r18_18

#check b18

theorem checked_s1_h18 : certificate 1 18=true := by
  apply certificate_of_blocks 1 18
  intro b hb
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18

#print axioms checked_s1_h18
end PeriodicCapReturn.LeftFiveCheck
