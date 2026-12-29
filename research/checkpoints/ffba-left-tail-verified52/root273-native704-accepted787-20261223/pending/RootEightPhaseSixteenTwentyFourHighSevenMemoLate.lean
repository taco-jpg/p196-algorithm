import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Exact shared-state evaluation of the late five-stage exclusion's first
inverse table. Every node reuses only already declared child equalities.
No recursive native evaluation or additional assumption is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.PhaseSixteenTwentyFourHighSevenMemoLate
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem memo0 :
    prefixPreimages [7,12,12,9,7,7,7,11] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem memo1 :
    prefixPreimages [] [] 0 0 1 0 7=[[]] := by
  rfl

private theorem memo2 :
    prefixPreimages [] [] 0 0 1 1 8=[[]] := by
  rfl

private theorem memo3 :
    prefixPreimages [11] [] 0 0 0 0 4=[[3],[3]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[3],[3]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo1, memo2]

private theorem memo4 :
    prefixPreimages [] [] 0 1 0 0 6=[[]] := by
  rfl

private theorem memo5 :
    prefixPreimages [] [] 0 1 0 1 7=[[]] := by
  rfl

private theorem memo6 :
    prefixPreimages [11] [] 0 0 0 1 5=[[8],[8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+5=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[8],[8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo4, memo5]

private theorem memo7 :
    prefixPreimages [7,11] [] 0 0 0 0 3=[[2,3],[2,3],[2,8],[2,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[2,3],[2,3],[2,8],[2,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo3, memo6]

private theorem memo8 :
    prefixPreimages [] [] 1 0 1 0 7=[[]] := by
  rfl

private theorem memo9 :
    prefixPreimages [] [] 1 0 1 1 8=[[]] := by
  rfl

private theorem memo10 :
    prefixPreimages [11] [] 0 1 1 0 3=[[13],[13]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+3=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[13],[13]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo8, memo9]

private theorem memo11 :
    prefixPreimages [] [] 1 1 0 0 6=[[]] := by
  rfl

private theorem memo12 :
    prefixPreimages [] [] 1 1 0 1 7=[[]] := by
  rfl

private theorem memo13 :
    prefixPreimages [11] [] 0 1 1 1 4=[[18],[18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[18],[18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo11, memo12]

private theorem memo14 :
    prefixPreimages [7,11] [] 0 0 0 1 4=[[6,13],[6,13],[6,18],[6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,13],[6,13],[6,18],[6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo10, memo13]

private theorem memo15 :
    prefixPreimages [7,7,11] [] 1 0 0 0 4=[[1,2,3],[1,2,3],[1,2,8],[1,2,8],[1,6,13],[1,6,13],[1,6,18],[1,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,2,3],[1,2,3],[1,2,8],[1,2,8],[1,6,13],[1,6,13],[1,6,18],[1,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo7, memo14]

private theorem memo16 :
    prefixPreimages [] [] 0 0 0 0 7=[[]] := by
  rfl

private theorem memo17 :
    prefixPreimages [] [] 0 0 0 1 8=[[]] := by
  rfl

private theorem memo18 :
    prefixPreimages [11] [] 1 0 0 0 4=[[3],[3]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[3],[3]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo16, memo17]

private theorem memo19 :
    prefixPreimages [] [] 0 1 1 0 6=[[]] := by
  rfl

private theorem memo20 :
    prefixPreimages [] [] 0 1 1 1 7=[[]] := by
  rfl

private theorem memo21 :
    prefixPreimages [11] [] 1 0 0 1 5=[[7],[7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+5=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[7],[7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo19, memo20]

private theorem memo22 :
    prefixPreimages [7,11] [] 0 1 1 0 2=[[12,3],[12,3],[12,7],[12,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[12,3],[12,3],[12,7],[12,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo18, memo21]

private theorem memo23 :
    prefixPreimages [] [] 1 0 0 0 7=[[]] := by
  rfl

private theorem memo24 :
    prefixPreimages [] [] 1 0 0 1 8=[[]] := by
  rfl

private theorem memo25 :
    prefixPreimages [11] [] 1 1 1 0 3=[[13],[13]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+3=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[13],[13]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo23, memo24]

private theorem memo26 :
    prefixPreimages [] [] 1 1 1 0 6=[[]] := by
  rfl

private theorem memo27 :
    prefixPreimages [] [] 1 1 1 1 7=[[]] := by
  rfl

private theorem memo28 :
    prefixPreimages [11] [] 1 1 1 1 4=[[17],[17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[17],[17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo26, memo27]

private theorem memo29 :
    prefixPreimages [7,11] [] 0 1 1 1 3=[[16,13],[16,13],[16,17],[16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,13],[16,13],[16,17],[16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo25, memo28]

private theorem memo30 :
    prefixPreimages [7,7,11] [] 1 0 0 1 5=[[5,12,3],[5,12,3],[5,12,7],[5,12,7],[5,16,13],[5,16,13],[5,16,17],[5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+5=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[5,12,3],[5,12,3],[5,12,7],[5,12,7],[5,16,13],[5,16,13],[5,16,17],[5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo22, memo29]

private theorem memo31 :
    prefixPreimages [7,7,7,11] [] 0 0 1 0 3=[[12,1,2,3],[12,1,2,3],[12,1,2,8],[12,1,2,8],[12,1,6,13],[12,1,6,13],[12,1,6,18],[12,1,6,18],[12,5,12,3],[12,5,12,3],[12,5,12,7],[12,5,12,7],[12,5,16,13],[12,5,16,13],[12,5,16,17],[12,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[12,1,2,3],[12,1,2,3],[12,1,2,8],[12,1,2,8],[12,1,6,13],[12,1,6,13],[12,1,6,18],[12,1,6,18],[12,5,12,3],[12,5,12,3],[12,5,12,7],[12,5,12,7],[12,5,16,13],[12,5,16,13],[12,5,16,17],[12,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo15, memo30]

private theorem memo32 :
    prefixPreimages [11] [] 0 0 1 0 4=[[13],[13]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[13],[13]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo8, memo9]

private theorem memo33 :
    prefixPreimages [11] [] 0 0 1 1 5=[[18],[18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+5=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[18],[18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo11, memo12]

private theorem memo34 :
    prefixPreimages [7,11] [] 1 0 0 0 3=[[1,13],[1,13],[1,18],[1,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,13],[1,13],[1,18],[1,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo32, memo33]

private theorem memo35 :
    prefixPreimages [11] [] 0 1 0 0 3=[[3],[3]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+3=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[3],[3]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo1, memo2]

private theorem memo36 :
    prefixPreimages [11] [] 0 1 0 1 4=[[8],[8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[8],[8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo4, memo5]

private theorem memo37 :
    prefixPreimages [7,11] [] 1 0 0 1 4=[[6,3],[6,3],[6,8],[6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,3],[6,3],[6,8],[6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo35, memo36]

private theorem memo38 :
    prefixPreimages [7,7,11] [] 1 1 1 0 3=[[11,1,13],[11,1,13],[11,1,18],[11,1,18],[11,6,3],[11,6,3],[11,6,8],[11,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,1,13],[11,1,13],[11,1,18],[11,1,18],[11,6,3],[11,6,3],[11,6,8],[11,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo34, memo37]

private theorem memo39 :
    prefixPreimages [11] [] 1 0 1 0 4=[[13],[13]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[13],[13]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo23, memo24]

private theorem memo40 :
    prefixPreimages [11] [] 1 0 1 1 5=[[17],[17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+5=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[17],[17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo26, memo27]

private theorem memo41 :
    prefixPreimages [7,11] [] 1 1 1 0 2=[[11,13],[11,13],[11,17],[11,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,13],[11,13],[11,17],[11,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo39, memo40]

private theorem memo42 :
    prefixPreimages [11] [] 1 1 0 0 3=[[3],[3]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+3=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[3],[3]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo16, memo17]

private theorem memo43 :
    prefixPreimages [11] [] 1 1 0 1 4=[[7],[7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+4=11 then
          (prefixPreimages [] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[7],[7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo19, memo20]

private theorem memo44 :
    prefixPreimages [7,11] [] 1 1 1 1 3=[[16,3],[16,3],[16,7],[16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,3],[16,3],[16,7],[16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo42, memo43]

private theorem memo45 :
    prefixPreimages [7,7,11] [] 1 1 1 1 4=[[15,11,13],[15,11,13],[15,11,17],[15,11,17],[15,16,3],[15,16,3],[15,16,7],[15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[15,11,13],[15,11,13],[15,11,17],[15,11,17],[15,16,3],[15,16,3],[15,16,7],[15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo41, memo44]

private theorem memo46 :
    prefixPreimages [7,7,7,11] [] 0 0 1 1 4=[[16,11,1,13],[16,11,1,13],[16,11,1,18],[16,11,1,18],[16,11,6,3],[16,11,6,3],[16,11,6,8],[16,11,6,8],[16,15,11,13],[16,15,11,13],[16,15,11,17],[16,15,11,17],[16,15,16,3],[16,15,16,3],[16,15,16,7],[16,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,11,1,13],[16,11,1,13],[16,11,1,18],[16,11,1,18],[16,11,6,3],[16,11,6,3],[16,11,6,8],[16,11,6,8],[16,15,11,13],[16,15,11,13],[16,15,11,17],[16,15,11,17],[16,15,16,3],[16,15,16,3],[16,15,16,7],[16,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo38, memo45]

private theorem memo47 :
    prefixPreimages [9,7,7,7,11] [] 0 0 0 0 6=[[1,12,1,2,3],[1,12,1,2,3],[1,12,1,2,8],[1,12,1,2,8],[1,12,1,6,13],[1,12,1,6,13],[1,12,1,6,18],[1,12,1,6,18],[1,12,5,12,3],[1,12,5,12,3],[1,12,5,12,7],[1,12,5,12,7],[1,12,5,16,13],[1,12,5,16,13],[1,12,5,16,17],[1,12,5,16,17],[1,16,11,1,13],[1,16,11,1,13],[1,16,11,1,18],[1,16,11,1,18],[1,16,11,6,3],[1,16,11,6,3],[1,16,11,6,8],[1,16,11,6,8],[1,16,15,11,13],[1,16,15,11,13],[1,16,15,11,17],[1,16,15,11,17],[1,16,15,16,3],[1,16,15,16,3],[1,16,15,16,7],[1,16,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,12,1,2,3],[1,12,1,2,3],[1,12,1,2,8],[1,12,1,2,8],[1,12,1,6,13],[1,12,1,6,13],[1,12,1,6,18],[1,12,1,6,18],[1,12,5,12,3],[1,12,5,12,3],[1,12,5,12,7],[1,12,5,12,7],[1,12,5,16,13],[1,12,5,16,13],[1,12,5,16,17],[1,12,5,16,17],[1,16,11,1,13],[1,16,11,1,13],[1,16,11,1,18],[1,16,11,1,18],[1,16,11,6,3],[1,16,11,6,3],[1,16,11,6,8],[1,16,11,6,8],[1,16,15,11,13],[1,16,15,11,13],[1,16,15,11,17],[1,16,15,11,17],[1,16,15,16,3],[1,16,15,16,3],[1,16,15,16,7],[1,16,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo31, memo46]

private theorem memo48 :
    prefixPreimages [7,11] [] 0 0 1 0 3=[[12,3],[12,3],[12,7],[12,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[12,3],[12,3],[12,7],[12,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo18, memo21]

private theorem memo49 :
    prefixPreimages [7,11] [] 0 0 1 1 4=[[16,13],[16,13],[16,17],[16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,13],[16,13],[16,17],[16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo25, memo28]

private theorem memo50 :
    prefixPreimages [7,7,11] [] 0 0 0 0 4=[[1,12,3],[1,12,3],[1,12,7],[1,12,7],[1,16,13],[1,16,13],[1,16,17],[1,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,12,3],[1,12,3],[1,12,7],[1,12,7],[1,16,13],[1,16,13],[1,16,17],[1,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo48, memo49]

private theorem memo51 :
    prefixPreimages [7,11] [] 0 1 0 0 2=[[2,3],[2,3],[2,8],[2,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[2,3],[2,3],[2,8],[2,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo3, memo6]

private theorem memo52 :
    prefixPreimages [7,11] [] 0 1 0 1 3=[[6,13],[6,13],[6,18],[6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,13],[6,13],[6,18],[6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo10, memo13]

private theorem memo53 :
    prefixPreimages [7,7,11] [] 0 0 0 1 5=[[6,2,3],[6,2,3],[6,2,8],[6,2,8],[6,6,13],[6,6,13],[6,6,18],[6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+5=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,2,3],[6,2,3],[6,2,8],[6,2,8],[6,6,13],[6,6,13],[6,6,18],[6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo51, memo52]

private theorem memo54 :
    prefixPreimages [7,7,7,11] [] 0 1 0 0 2=[[2,1,12,3],[2,1,12,3],[2,1,12,7],[2,1,12,7],[2,1,16,13],[2,1,16,13],[2,1,16,17],[2,1,16,17],[2,6,2,3],[2,6,2,3],[2,6,2,8],[2,6,2,8],[2,6,6,13],[2,6,6,13],[2,6,6,18],[2,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[2,1,12,3],[2,1,12,3],[2,1,12,7],[2,1,12,7],[2,1,16,13],[2,1,16,13],[2,1,16,17],[2,1,16,17],[2,6,2,3],[2,6,2,3],[2,6,2,8],[2,6,2,8],[2,6,6,13],[2,6,6,13],[2,6,6,18],[2,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo50, memo53]

private theorem memo55 :
    prefixPreimages [7,11] [] 1 0 1 0 3=[[11,13],[11,13],[11,17],[11,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,13],[11,13],[11,17],[11,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo39, memo40]

private theorem memo56 :
    prefixPreimages [7,11] [] 1 0 1 1 4=[[16,3],[16,3],[16,7],[16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,3],[16,3],[16,7],[16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo42, memo43]

private theorem memo57 :
    prefixPreimages [7,7,11] [] 0 1 1 0 3=[[11,11,13],[11,11,13],[11,11,17],[11,11,17],[11,16,3],[11,16,3],[11,16,7],[11,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,11,13],[11,11,13],[11,11,17],[11,11,17],[11,16,3],[11,16,3],[11,16,7],[11,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo55, memo56]

private theorem memo58 :
    prefixPreimages [7,11] [] 1 1 0 0 2=[[1,13],[1,13],[1,18],[1,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,13],[1,13],[1,18],[1,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo32, memo33]

private theorem memo59 :
    prefixPreimages [7,11] [] 1 1 0 1 3=[[6,3],[6,3],[6,8],[6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,3],[6,3],[6,8],[6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo35, memo36]

private theorem memo60 :
    prefixPreimages [7,7,11] [] 0 1 1 1 4=[[16,1,13],[16,1,13],[16,1,18],[16,1,18],[16,6,3],[16,6,3],[16,6,8],[16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,1,13],[16,1,13],[16,1,18],[16,1,18],[16,6,3],[16,6,3],[16,6,8],[16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo58, memo59]

private theorem memo61 :
    prefixPreimages [7,7,7,11] [] 0 1 0 1 3=[[6,11,11,13],[6,11,11,13],[6,11,11,17],[6,11,11,17],[6,11,16,3],[6,11,16,3],[6,11,16,7],[6,11,16,7],[6,16,1,13],[6,16,1,13],[6,16,1,18],[6,16,1,18],[6,16,6,3],[6,16,6,3],[6,16,6,8],[6,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,11,11,13],[6,11,11,13],[6,11,11,17],[6,11,11,17],[6,11,16,3],[6,11,16,3],[6,11,16,7],[6,11,16,7],[6,16,1,13],[6,16,1,13],[6,16,1,18],[6,16,1,18],[6,16,6,3],[6,16,6,3],[6,16,6,8],[6,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo57, memo60]

private theorem memo62 :
    prefixPreimages [9,7,7,7,11] [] 0 0 0 1 7=[[6,2,1,12,3],[6,2,1,12,3],[6,2,1,12,7],[6,2,1,12,7],[6,2,1,16,13],[6,2,1,16,13],[6,2,1,16,17],[6,2,1,16,17],[6,2,6,2,3],[6,2,6,2,3],[6,2,6,2,8],[6,2,6,2,8],[6,2,6,6,13],[6,2,6,6,13],[6,2,6,6,18],[6,2,6,6,18],[6,6,11,11,13],[6,6,11,11,13],[6,6,11,11,17],[6,6,11,11,17],[6,6,11,16,3],[6,6,11,16,3],[6,6,11,16,7],[6,6,11,16,7],[6,6,16,1,13],[6,6,16,1,13],[6,6,16,1,18],[6,6,16,1,18],[6,6,16,6,3],[6,6,16,6,3],[6,6,16,6,8],[6,6,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,2,1,12,3],[6,2,1,12,3],[6,2,1,12,7],[6,2,1,12,7],[6,2,1,16,13],[6,2,1,16,13],[6,2,1,16,17],[6,2,1,16,17],[6,2,6,2,3],[6,2,6,2,3],[6,2,6,2,8],[6,2,6,2,8],[6,2,6,6,13],[6,2,6,6,13],[6,2,6,6,18],[6,2,6,6,18],[6,6,11,11,13],[6,6,11,11,13],[6,6,11,11,17],[6,6,11,11,17],[6,6,11,16,3],[6,6,11,16,3],[6,6,11,16,7],[6,6,11,16,7],[6,6,16,1,13],[6,6,16,1,13],[6,6,16,1,18],[6,6,16,1,18],[6,6,16,6,3],[6,6,16,6,3],[6,6,16,6,8],[6,6,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo54, memo61]

private theorem memo63 :
    prefixPreimages [12,9,7,7,7,11] [] 0 0 0 0 6=[[3,1,12,1,2,3],[3,1,12,1,2,3],[3,1,12,1,2,8],[3,1,12,1,2,8],[3,1,12,1,6,13],[3,1,12,1,6,13],[3,1,12,1,6,18],[3,1,12,1,6,18],[3,1,12,5,12,3],[3,1,12,5,12,3],[3,1,12,5,12,7],[3,1,12,5,12,7],[3,1,12,5,16,13],[3,1,12,5,16,13],[3,1,12,5,16,17],[3,1,12,5,16,17],[3,1,16,11,1,13],[3,1,16,11,1,13],[3,1,16,11,1,18],[3,1,16,11,1,18],[3,1,16,11,6,3],[3,1,16,11,6,3],[3,1,16,11,6,8],[3,1,16,11,6,8],[3,1,16,15,11,13],[3,1,16,15,11,13],[3,1,16,15,11,17],[3,1,16,15,11,17],[3,1,16,15,16,3],[3,1,16,15,16,3],[3,1,16,15,16,7],[3,1,16,15,16,7],[3,6,2,1,12,3],[3,6,2,1,12,3],[3,6,2,1,12,7],[3,6,2,1,12,7],[3,6,2,1,16,13],[3,6,2,1,16,13],[3,6,2,1,16,17],[3,6,2,1,16,17],[3,6,2,6,2,3],[3,6,2,6,2,3],[3,6,2,6,2,8],[3,6,2,6,2,8],[3,6,2,6,6,13],[3,6,2,6,6,13],[3,6,2,6,6,18],[3,6,2,6,6,18],[3,6,6,11,11,13],[3,6,6,11,11,13],[3,6,6,11,11,17],[3,6,6,11,11,17],[3,6,6,11,16,3],[3,6,6,11,16,3],[3,6,6,11,16,7],[3,6,6,11,16,7],[3,6,6,16,1,13],[3,6,6,16,1,13],[3,6,6,16,1,18],[3,6,6,16,1,18],[3,6,6,16,6,3],[3,6,6,16,6,3],[3,6,6,16,6,8],[3,6,6,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[3,1,12,1,2,3],[3,1,12,1,2,3],[3,1,12,1,2,8],[3,1,12,1,2,8],[3,1,12,1,6,13],[3,1,12,1,6,13],[3,1,12,1,6,18],[3,1,12,1,6,18],[3,1,12,5,12,3],[3,1,12,5,12,3],[3,1,12,5,12,7],[3,1,12,5,12,7],[3,1,12,5,16,13],[3,1,12,5,16,13],[3,1,12,5,16,17],[3,1,12,5,16,17],[3,1,16,11,1,13],[3,1,16,11,1,13],[3,1,16,11,1,18],[3,1,16,11,1,18],[3,1,16,11,6,3],[3,1,16,11,6,3],[3,1,16,11,6,8],[3,1,16,11,6,8],[3,1,16,15,11,13],[3,1,16,15,11,13],[3,1,16,15,11,17],[3,1,16,15,11,17],[3,1,16,15,16,3],[3,1,16,15,16,3],[3,1,16,15,16,7],[3,1,16,15,16,7],[3,6,2,1,12,3],[3,6,2,1,12,3],[3,6,2,1,12,7],[3,6,2,1,12,7],[3,6,2,1,16,13],[3,6,2,1,16,13],[3,6,2,1,16,17],[3,6,2,1,16,17],[3,6,2,6,2,3],[3,6,2,6,2,3],[3,6,2,6,2,8],[3,6,2,6,2,8],[3,6,2,6,6,13],[3,6,2,6,6,13],[3,6,2,6,6,18],[3,6,2,6,6,18],[3,6,6,11,11,13],[3,6,6,11,11,13],[3,6,6,11,11,17],[3,6,6,11,11,17],[3,6,6,11,16,3],[3,6,6,11,16,3],[3,6,6,11,16,7],[3,6,6,11,16,7],[3,6,6,16,1,13],[3,6,6,16,1,13],[3,6,6,16,1,18],[3,6,6,16,1,18],[3,6,6,16,6,3],[3,6,6,16,6,3],[3,6,6,16,6,8],[3,6,6,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo47, memo62]

private theorem memo64 :
    prefixPreimages [7,7,11] [] 1 0 1 0 4=[[11,1,13],[11,1,13],[11,1,18],[11,1,18],[11,6,3],[11,6,3],[11,6,8],[11,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,1,13],[11,1,13],[11,1,18],[11,1,18],[11,6,3],[11,6,3],[11,6,8],[11,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo34, memo37]

private theorem memo65 :
    prefixPreimages [7,7,11] [] 1 0 1 1 5=[[15,11,13],[15,11,13],[15,11,17],[15,11,17],[15,16,3],[15,16,3],[15,16,7],[15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+5=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[15,11,13],[15,11,13],[15,11,17],[15,11,17],[15,16,3],[15,16,3],[15,16,7],[15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo41, memo44]

private theorem memo66 :
    prefixPreimages [7,7,7,11] [] 1 0 1 0 3=[[11,11,1,13],[11,11,1,13],[11,11,1,18],[11,11,1,18],[11,11,6,3],[11,11,6,3],[11,11,6,8],[11,11,6,8],[11,15,11,13],[11,15,11,13],[11,15,11,17],[11,15,11,17],[11,15,16,3],[11,15,16,3],[11,15,16,7],[11,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,11,1,13],[11,11,1,13],[11,11,1,18],[11,11,1,18],[11,11,6,3],[11,11,6,3],[11,11,6,8],[11,11,6,8],[11,15,11,13],[11,15,11,13],[11,15,11,17],[11,15,11,17],[11,15,16,3],[11,15,16,3],[11,15,16,7],[11,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo64, memo65]

private theorem memo67 :
    prefixPreimages [7,7,11] [] 1 1 0 0 3=[[1,2,3],[1,2,3],[1,2,8],[1,2,8],[1,6,13],[1,6,13],[1,6,18],[1,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,2,3],[1,2,3],[1,2,8],[1,2,8],[1,6,13],[1,6,13],[1,6,18],[1,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo7, memo14]

private theorem memo68 :
    prefixPreimages [7,7,11] [] 1 1 0 1 4=[[5,12,3],[5,12,3],[5,12,7],[5,12,7],[5,16,13],[5,16,13],[5,16,17],[5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[5,12,3],[5,12,3],[5,12,7],[5,12,7],[5,16,13],[5,16,13],[5,16,17],[5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo22, memo29]

private theorem memo69 :
    prefixPreimages [7,7,7,11] [] 1 0 1 1 4=[[16,1,2,3],[16,1,2,3],[16,1,2,8],[16,1,2,8],[16,1,6,13],[16,1,6,13],[16,1,6,18],[16,1,6,18],[16,5,12,3],[16,5,12,3],[16,5,12,7],[16,5,12,7],[16,5,16,13],[16,5,16,13],[16,5,16,17],[16,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,1,2,3],[16,1,2,3],[16,1,2,8],[16,1,2,8],[16,1,6,13],[16,1,6,13],[16,1,6,18],[16,1,6,18],[16,5,12,3],[16,5,12,3],[16,5,12,7],[16,5,12,7],[16,5,16,13],[16,5,16,13],[16,5,16,17],[16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo67, memo68]

private theorem memo70 :
    prefixPreimages [9,7,7,7,11] [] 0 1 1 0 5=[[11,11,11,1,13],[11,11,11,1,13],[11,11,11,1,18],[11,11,11,1,18],[11,11,11,6,3],[11,11,11,6,3],[11,11,11,6,8],[11,11,11,6,8],[11,11,15,11,13],[11,11,15,11,13],[11,11,15,11,17],[11,11,15,11,17],[11,11,15,16,3],[11,11,15,16,3],[11,11,15,16,7],[11,11,15,16,7],[11,16,1,2,3],[11,16,1,2,3],[11,16,1,2,8],[11,16,1,2,8],[11,16,1,6,13],[11,16,1,6,13],[11,16,1,6,18],[11,16,1,6,18],[11,16,5,12,3],[11,16,5,12,3],[11,16,5,12,7],[11,16,5,12,7],[11,16,5,16,13],[11,16,5,16,13],[11,16,5,16,17],[11,16,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,11,11,1,13],[11,11,11,1,13],[11,11,11,1,18],[11,11,11,1,18],[11,11,11,6,3],[11,11,11,6,3],[11,11,11,6,8],[11,11,11,6,8],[11,11,15,11,13],[11,11,15,11,13],[11,11,15,11,17],[11,11,15,11,17],[11,11,15,16,3],[11,11,15,16,3],[11,11,15,16,7],[11,11,15,16,7],[11,16,1,2,3],[11,16,1,2,3],[11,16,1,2,8],[11,16,1,2,8],[11,16,1,6,13],[11,16,1,6,13],[11,16,1,6,18],[11,16,1,6,18],[11,16,5,12,3],[11,16,5,12,3],[11,16,5,12,7],[11,16,5,12,7],[11,16,5,16,13],[11,16,5,16,13],[11,16,5,16,17],[11,16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo66, memo69]

private theorem memo71 :
    prefixPreimages [7,7,11] [] 0 0 1 0 4=[[11,11,13],[11,11,13],[11,11,17],[11,11,17],[11,16,3],[11,16,3],[11,16,7],[11,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,11,13],[11,11,13],[11,11,17],[11,11,17],[11,16,3],[11,16,3],[11,16,7],[11,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo55, memo56]

private theorem memo72 :
    prefixPreimages [7,7,11] [] 0 0 1 1 5=[[16,1,13],[16,1,13],[16,1,18],[16,1,18],[16,6,3],[16,6,3],[16,6,8],[16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+0)%10+5=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,1,13],[16,1,13],[16,1,18],[16,1,18],[16,6,3],[16,6,3],[16,6,8],[16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo58, memo59]

private theorem memo73 :
    prefixPreimages [7,7,7,11] [] 1 1 0 0 2=[[1,11,11,13],[1,11,11,13],[1,11,11,17],[1,11,11,17],[1,11,16,3],[1,11,16,3],[1,11,16,7],[1,11,16,7],[1,16,1,13],[1,16,1,13],[1,16,1,18],[1,16,1,18],[1,16,6,3],[1,16,6,3],[1,16,6,8],[1,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,11,11,13],[1,11,11,13],[1,11,11,17],[1,11,11,17],[1,11,16,3],[1,11,16,3],[1,11,16,7],[1,11,16,7],[1,16,1,13],[1,16,1,13],[1,16,1,18],[1,16,1,18],[1,16,6,3],[1,16,6,3],[1,16,6,8],[1,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo71, memo72]

private theorem memo74 :
    prefixPreimages [7,7,11] [] 0 1 0 0 3=[[1,12,3],[1,12,3],[1,12,7],[1,12,7],[1,16,13],[1,16,13],[1,16,17],[1,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,12,3],[1,12,3],[1,12,7],[1,12,7],[1,16,13],[1,16,13],[1,16,17],[1,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo48, memo49]

private theorem memo75 :
    prefixPreimages [7,7,11] [] 0 1 0 1 4=[[6,2,3],[6,2,3],[6,2,8],[6,2,8],[6,6,13],[6,6,13],[6,6,18],[6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+4=7 then
          (prefixPreimages [7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,2,3],[6,2,3],[6,2,8],[6,2,8],[6,6,13],[6,6,13],[6,6,18],[6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo51, memo52]

private theorem memo76 :
    prefixPreimages [7,7,7,11] [] 1 1 0 1 3=[[6,1,12,3],[6,1,12,3],[6,1,12,7],[6,1,12,7],[6,1,16,13],[6,1,16,13],[6,1,16,17],[6,1,16,17],[6,6,2,3],[6,6,2,3],[6,6,2,8],[6,6,2,8],[6,6,6,13],[6,6,6,13],[6,6,6,18],[6,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,1,12,3],[6,1,12,3],[6,1,12,7],[6,1,12,7],[6,1,16,13],[6,1,16,13],[6,1,16,17],[6,1,16,17],[6,6,2,3],[6,6,2,3],[6,6,2,8],[6,6,2,8],[6,6,6,13],[6,6,6,13],[6,6,6,18],[6,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo74, memo75]

private theorem memo77 :
    prefixPreimages [9,7,7,7,11] [] 0 1 1 1 6=[[16,1,11,11,13],[16,1,11,11,13],[16,1,11,11,17],[16,1,11,11,17],[16,1,11,16,3],[16,1,11,16,3],[16,1,11,16,7],[16,1,11,16,7],[16,1,16,1,13],[16,1,16,1,13],[16,1,16,1,18],[16,1,16,1,18],[16,1,16,6,3],[16,1,16,6,3],[16,1,16,6,8],[16,1,16,6,8],[16,6,1,12,3],[16,6,1,12,3],[16,6,1,12,7],[16,6,1,12,7],[16,6,1,16,13],[16,6,1,16,13],[16,6,1,16,17],[16,6,1,16,17],[16,6,6,2,3],[16,6,6,2,3],[16,6,6,2,8],[16,6,6,2,8],[16,6,6,6,13],[16,6,6,6,13],[16,6,6,6,18],[16,6,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,1,11,11,13],[16,1,11,11,13],[16,1,11,11,17],[16,1,11,11,17],[16,1,11,16,3],[16,1,11,16,3],[16,1,11,16,7],[16,1,11,16,7],[16,1,16,1,13],[16,1,16,1,13],[16,1,16,1,18],[16,1,16,1,18],[16,1,16,6,3],[16,1,16,6,3],[16,1,16,6,8],[16,1,16,6,8],[16,6,1,12,3],[16,6,1,12,3],[16,6,1,12,7],[16,6,1,12,7],[16,6,1,16,13],[16,6,1,16,13],[16,6,1,16,17],[16,6,1,16,17],[16,6,6,2,3],[16,6,6,2,3],[16,6,6,2,8],[16,6,6,2,8],[16,6,6,6,13],[16,6,6,6,13],[16,6,6,6,18],[16,6,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo73, memo76]

private theorem memo78 :
    prefixPreimages [12,9,7,7,7,11] [] 0 0 0 1 7=[[7,11,11,11,1,13],[7,11,11,11,1,13],[7,11,11,11,1,18],[7,11,11,11,1,18],[7,11,11,11,6,3],[7,11,11,11,6,3],[7,11,11,11,6,8],[7,11,11,11,6,8],[7,11,11,15,11,13],[7,11,11,15,11,13],[7,11,11,15,11,17],[7,11,11,15,11,17],[7,11,11,15,16,3],[7,11,11,15,16,3],[7,11,11,15,16,7],[7,11,11,15,16,7],[7,11,16,1,2,3],[7,11,16,1,2,3],[7,11,16,1,2,8],[7,11,16,1,2,8],[7,11,16,1,6,13],[7,11,16,1,6,13],[7,11,16,1,6,18],[7,11,16,1,6,18],[7,11,16,5,12,3],[7,11,16,5,12,3],[7,11,16,5,12,7],[7,11,16,5,12,7],[7,11,16,5,16,13],[7,11,16,5,16,13],[7,11,16,5,16,17],[7,11,16,5,16,17],[7,16,1,11,11,13],[7,16,1,11,11,13],[7,16,1,11,11,17],[7,16,1,11,11,17],[7,16,1,11,16,3],[7,16,1,11,16,3],[7,16,1,11,16,7],[7,16,1,11,16,7],[7,16,1,16,1,13],[7,16,1,16,1,13],[7,16,1,16,1,18],[7,16,1,16,1,18],[7,16,1,16,6,3],[7,16,1,16,6,3],[7,16,1,16,6,8],[7,16,1,16,6,8],[7,16,6,1,12,3],[7,16,6,1,12,3],[7,16,6,1,12,7],[7,16,6,1,12,7],[7,16,6,1,16,13],[7,16,6,1,16,13],[7,16,6,1,16,17],[7,16,6,1,16,17],[7,16,6,6,2,3],[7,16,6,6,2,3],[7,16,6,6,2,8],[7,16,6,6,2,8],[7,16,6,6,6,13],[7,16,6,6,6,13],[7,16,6,6,6,18],[7,16,6,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[7,11,11,11,1,13],[7,11,11,11,1,13],[7,11,11,11,1,18],[7,11,11,11,1,18],[7,11,11,11,6,3],[7,11,11,11,6,3],[7,11,11,11,6,8],[7,11,11,11,6,8],[7,11,11,15,11,13],[7,11,11,15,11,13],[7,11,11,15,11,17],[7,11,11,15,11,17],[7,11,11,15,16,3],[7,11,11,15,16,3],[7,11,11,15,16,7],[7,11,11,15,16,7],[7,11,16,1,2,3],[7,11,16,1,2,3],[7,11,16,1,2,8],[7,11,16,1,2,8],[7,11,16,1,6,13],[7,11,16,1,6,13],[7,11,16,1,6,18],[7,11,16,1,6,18],[7,11,16,5,12,3],[7,11,16,5,12,3],[7,11,16,5,12,7],[7,11,16,5,12,7],[7,11,16,5,16,13],[7,11,16,5,16,13],[7,11,16,5,16,17],[7,11,16,5,16,17],[7,16,1,11,11,13],[7,16,1,11,11,13],[7,16,1,11,11,17],[7,16,1,11,11,17],[7,16,1,11,16,3],[7,16,1,11,16,3],[7,16,1,11,16,7],[7,16,1,11,16,7],[7,16,1,16,1,13],[7,16,1,16,1,13],[7,16,1,16,1,18],[7,16,1,16,1,18],[7,16,1,16,6,3],[7,16,1,16,6,3],[7,16,1,16,6,8],[7,16,1,16,6,8],[7,16,6,1,12,3],[7,16,6,1,12,3],[7,16,6,1,12,7],[7,16,6,1,12,7],[7,16,6,1,16,13],[7,16,6,1,16,13],[7,16,6,1,16,17],[7,16,6,1,16,17],[7,16,6,6,2,3],[7,16,6,6,2,3],[7,16,6,6,2,8],[7,16,6,6,2,8],[7,16,6,6,6,13],[7,16,6,6,6,13],[7,16,6,6,6,18],[7,16,6,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo70, memo77]

private theorem memo79 :
    prefixPreimages [12,12,9,7,7,7,11] [] 0 1 0 0 5=[[3,3,1,12,1,2,3],[3,3,1,12,1,2,3],[3,3,1,12,1,2,8],[3,3,1,12,1,2,8],[3,3,1,12,1,6,13],[3,3,1,12,1,6,13],[3,3,1,12,1,6,18],[3,3,1,12,1,6,18],[3,3,1,12,5,12,3],[3,3,1,12,5,12,3],[3,3,1,12,5,12,7],[3,3,1,12,5,12,7],[3,3,1,12,5,16,13],[3,3,1,12,5,16,13],[3,3,1,12,5,16,17],[3,3,1,12,5,16,17],[3,3,1,16,11,1,13],[3,3,1,16,11,1,13],[3,3,1,16,11,1,18],[3,3,1,16,11,1,18],[3,3,1,16,11,6,3],[3,3,1,16,11,6,3],[3,3,1,16,11,6,8],[3,3,1,16,11,6,8],[3,3,1,16,15,11,13],[3,3,1,16,15,11,13],[3,3,1,16,15,11,17],[3,3,1,16,15,11,17],[3,3,1,16,15,16,3],[3,3,1,16,15,16,3],[3,3,1,16,15,16,7],[3,3,1,16,15,16,7],[3,3,6,2,1,12,3],[3,3,6,2,1,12,3],[3,3,6,2,1,12,7],[3,3,6,2,1,12,7],[3,3,6,2,1,16,13],[3,3,6,2,1,16,13],[3,3,6,2,1,16,17],[3,3,6,2,1,16,17],[3,3,6,2,6,2,3],[3,3,6,2,6,2,3],[3,3,6,2,6,2,8],[3,3,6,2,6,2,8],[3,3,6,2,6,6,13],[3,3,6,2,6,6,13],[3,3,6,2,6,6,18],[3,3,6,2,6,6,18],[3,3,6,6,11,11,13],[3,3,6,6,11,11,13],[3,3,6,6,11,11,17],[3,3,6,6,11,11,17],[3,3,6,6,11,16,3],[3,3,6,6,11,16,3],[3,3,6,6,11,16,7],[3,3,6,6,11,16,7],[3,3,6,6,16,1,13],[3,3,6,6,16,1,13],[3,3,6,6,16,1,18],[3,3,6,6,16,1,18],[3,3,6,6,16,6,3],[3,3,6,6,16,6,3],[3,3,6,6,16,6,8],[3,3,6,6,16,6,8],[3,7,11,11,11,1,13],[3,7,11,11,11,1,13],[3,7,11,11,11,1,18],[3,7,11,11,11,1,18],[3,7,11,11,11,6,3],[3,7,11,11,11,6,3],[3,7,11,11,11,6,8],[3,7,11,11,11,6,8],[3,7,11,11,15,11,13],[3,7,11,11,15,11,13],[3,7,11,11,15,11,17],[3,7,11,11,15,11,17],[3,7,11,11,15,16,3],[3,7,11,11,15,16,3],[3,7,11,11,15,16,7],[3,7,11,11,15,16,7],[3,7,11,16,1,2,3],[3,7,11,16,1,2,3],[3,7,11,16,1,2,8],[3,7,11,16,1,2,8],[3,7,11,16,1,6,13],[3,7,11,16,1,6,13],[3,7,11,16,1,6,18],[3,7,11,16,1,6,18],[3,7,11,16,5,12,3],[3,7,11,16,5,12,3],[3,7,11,16,5,12,7],[3,7,11,16,5,12,7],[3,7,11,16,5,16,13],[3,7,11,16,5,16,13],[3,7,11,16,5,16,17],[3,7,11,16,5,16,17],[3,7,16,1,11,11,13],[3,7,16,1,11,11,13],[3,7,16,1,11,11,17],[3,7,16,1,11,11,17],[3,7,16,1,11,16,3],[3,7,16,1,11,16,3],[3,7,16,1,11,16,7],[3,7,16,1,11,16,7],[3,7,16,1,16,1,13],[3,7,16,1,16,1,13],[3,7,16,1,16,1,18],[3,7,16,1,16,1,18],[3,7,16,1,16,6,3],[3,7,16,1,16,6,3],[3,7,16,1,16,6,8],[3,7,16,1,16,6,8],[3,7,16,6,1,12,3],[3,7,16,6,1,12,3],[3,7,16,6,1,12,7],[3,7,16,6,1,12,7],[3,7,16,6,1,16,13],[3,7,16,6,1,16,13],[3,7,16,6,1,16,17],[3,7,16,6,1,16,17],[3,7,16,6,6,2,3],[3,7,16,6,6,2,3],[3,7,16,6,6,2,8],[3,7,16,6,6,2,8],[3,7,16,6,6,6,13],[3,7,16,6,6,6,13],[3,7,16,6,6,6,18],[3,7,16,6,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[3,3,1,12,1,2,3],[3,3,1,12,1,2,3],[3,3,1,12,1,2,8],[3,3,1,12,1,2,8],[3,3,1,12,1,6,13],[3,3,1,12,1,6,13],[3,3,1,12,1,6,18],[3,3,1,12,1,6,18],[3,3,1,12,5,12,3],[3,3,1,12,5,12,3],[3,3,1,12,5,12,7],[3,3,1,12,5,12,7],[3,3,1,12,5,16,13],[3,3,1,12,5,16,13],[3,3,1,12,5,16,17],[3,3,1,12,5,16,17],[3,3,1,16,11,1,13],[3,3,1,16,11,1,13],[3,3,1,16,11,1,18],[3,3,1,16,11,1,18],[3,3,1,16,11,6,3],[3,3,1,16,11,6,3],[3,3,1,16,11,6,8],[3,3,1,16,11,6,8],[3,3,1,16,15,11,13],[3,3,1,16,15,11,13],[3,3,1,16,15,11,17],[3,3,1,16,15,11,17],[3,3,1,16,15,16,3],[3,3,1,16,15,16,3],[3,3,1,16,15,16,7],[3,3,1,16,15,16,7],[3,3,6,2,1,12,3],[3,3,6,2,1,12,3],[3,3,6,2,1,12,7],[3,3,6,2,1,12,7],[3,3,6,2,1,16,13],[3,3,6,2,1,16,13],[3,3,6,2,1,16,17],[3,3,6,2,1,16,17],[3,3,6,2,6,2,3],[3,3,6,2,6,2,3],[3,3,6,2,6,2,8],[3,3,6,2,6,2,8],[3,3,6,2,6,6,13],[3,3,6,2,6,6,13],[3,3,6,2,6,6,18],[3,3,6,2,6,6,18],[3,3,6,6,11,11,13],[3,3,6,6,11,11,13],[3,3,6,6,11,11,17],[3,3,6,6,11,11,17],[3,3,6,6,11,16,3],[3,3,6,6,11,16,3],[3,3,6,6,11,16,7],[3,3,6,6,11,16,7],[3,3,6,6,16,1,13],[3,3,6,6,16,1,13],[3,3,6,6,16,1,18],[3,3,6,6,16,1,18],[3,3,6,6,16,6,3],[3,3,6,6,16,6,3],[3,3,6,6,16,6,8],[3,3,6,6,16,6,8],[3,7,11,11,11,1,13],[3,7,11,11,11,1,13],[3,7,11,11,11,1,18],[3,7,11,11,11,1,18],[3,7,11,11,11,6,3],[3,7,11,11,11,6,3],[3,7,11,11,11,6,8],[3,7,11,11,11,6,8],[3,7,11,11,15,11,13],[3,7,11,11,15,11,13],[3,7,11,11,15,11,17],[3,7,11,11,15,11,17],[3,7,11,11,15,16,3],[3,7,11,11,15,16,3],[3,7,11,11,15,16,7],[3,7,11,11,15,16,7],[3,7,11,16,1,2,3],[3,7,11,16,1,2,3],[3,7,11,16,1,2,8],[3,7,11,16,1,2,8],[3,7,11,16,1,6,13],[3,7,11,16,1,6,13],[3,7,11,16,1,6,18],[3,7,11,16,1,6,18],[3,7,11,16,5,12,3],[3,7,11,16,5,12,3],[3,7,11,16,5,12,7],[3,7,11,16,5,12,7],[3,7,11,16,5,16,13],[3,7,11,16,5,16,13],[3,7,11,16,5,16,17],[3,7,11,16,5,16,17],[3,7,16,1,11,11,13],[3,7,16,1,11,11,13],[3,7,16,1,11,11,17],[3,7,16,1,11,11,17],[3,7,16,1,11,16,3],[3,7,16,1,11,16,3],[3,7,16,1,11,16,7],[3,7,16,1,11,16,7],[3,7,16,1,16,1,13],[3,7,16,1,16,1,13],[3,7,16,1,16,1,18],[3,7,16,1,16,1,18],[3,7,16,1,16,6,3],[3,7,16,1,16,6,3],[3,7,16,1,16,6,8],[3,7,16,1,16,6,8],[3,7,16,6,1,12,3],[3,7,16,6,1,12,3],[3,7,16,6,1,12,7],[3,7,16,6,1,12,7],[3,7,16,6,1,16,13],[3,7,16,6,1,16,13],[3,7,16,6,1,16,17],[3,7,16,6,1,16,17],[3,7,16,6,6,2,3],[3,7,16,6,6,2,3],[3,7,16,6,6,2,8],[3,7,16,6,6,2,8],[3,7,16,6,6,6,13],[3,7,16,6,6,6,13],[3,7,16,6,6,6,18],[3,7,16,6,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo63, memo78]

private theorem memo80 :
    prefixPreimages [7,7,7,11] [] 0 0 0 0 3=[[2,1,12,3],[2,1,12,3],[2,1,12,7],[2,1,12,7],[2,1,16,13],[2,1,16,13],[2,1,16,17],[2,1,16,17],[2,6,2,3],[2,6,2,3],[2,6,2,8],[2,6,2,8],[2,6,6,13],[2,6,6,13],[2,6,6,18],[2,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[2,1,12,3],[2,1,12,3],[2,1,12,7],[2,1,12,7],[2,1,16,13],[2,1,16,13],[2,1,16,17],[2,1,16,17],[2,6,2,3],[2,6,2,3],[2,6,2,8],[2,6,2,8],[2,6,6,13],[2,6,6,13],[2,6,6,18],[2,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo50, memo53]

private theorem memo81 :
    prefixPreimages [7,7,7,11] [] 0 0 0 1 4=[[6,11,11,13],[6,11,11,13],[6,11,11,17],[6,11,11,17],[6,11,16,3],[6,11,16,3],[6,11,16,7],[6,11,16,7],[6,16,1,13],[6,16,1,13],[6,16,1,18],[6,16,1,18],[6,16,6,3],[6,16,6,3],[6,16,6,8],[6,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,11,11,13],[6,11,11,13],[6,11,11,17],[6,11,11,17],[6,11,16,3],[6,11,16,3],[6,11,16,7],[6,11,16,7],[6,16,1,13],[6,16,1,13],[6,16,1,18],[6,16,1,18],[6,16,6,3],[6,16,6,3],[6,16,6,8],[6,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo57, memo60]

private theorem memo82 :
    prefixPreimages [9,7,7,7,11] [] 1 0 0 0 6=[[1,2,1,12,3],[1,2,1,12,3],[1,2,1,12,7],[1,2,1,12,7],[1,2,1,16,13],[1,2,1,16,13],[1,2,1,16,17],[1,2,1,16,17],[1,2,6,2,3],[1,2,6,2,3],[1,2,6,2,8],[1,2,6,2,8],[1,2,6,6,13],[1,2,6,6,13],[1,2,6,6,18],[1,2,6,6,18],[1,6,11,11,13],[1,6,11,11,13],[1,6,11,11,17],[1,6,11,11,17],[1,6,11,16,3],[1,6,11,16,3],[1,6,11,16,7],[1,6,11,16,7],[1,6,16,1,13],[1,6,16,1,13],[1,6,16,1,18],[1,6,16,1,18],[1,6,16,6,3],[1,6,16,6,3],[1,6,16,6,8],[1,6,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,2,1,12,3],[1,2,1,12,3],[1,2,1,12,7],[1,2,1,12,7],[1,2,1,16,13],[1,2,1,16,13],[1,2,1,16,17],[1,2,1,16,17],[1,2,6,2,3],[1,2,6,2,3],[1,2,6,2,8],[1,2,6,2,8],[1,2,6,6,13],[1,2,6,6,13],[1,2,6,6,18],[1,2,6,6,18],[1,6,11,11,13],[1,6,11,11,13],[1,6,11,11,17],[1,6,11,11,17],[1,6,11,16,3],[1,6,11,16,3],[1,6,11,16,7],[1,6,11,16,7],[1,6,16,1,13],[1,6,16,1,13],[1,6,16,1,18],[1,6,16,1,18],[1,6,16,6,3],[1,6,16,6,3],[1,6,16,6,8],[1,6,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo80, memo81]

private theorem memo83 :
    prefixPreimages [7,7,7,11] [] 0 1 1 0 2=[[12,1,2,3],[12,1,2,3],[12,1,2,8],[12,1,2,8],[12,1,6,13],[12,1,6,13],[12,1,6,18],[12,1,6,18],[12,5,12,3],[12,5,12,3],[12,5,12,7],[12,5,12,7],[12,5,16,13],[12,5,16,13],[12,5,16,17],[12,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[12,1,2,3],[12,1,2,3],[12,1,2,8],[12,1,2,8],[12,1,6,13],[12,1,6,13],[12,1,6,18],[12,1,6,18],[12,5,12,3],[12,5,12,3],[12,5,12,7],[12,5,12,7],[12,5,16,13],[12,5,16,13],[12,5,16,17],[12,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo15, memo30]

private theorem memo84 :
    prefixPreimages [7,7,7,11] [] 0 1 1 1 3=[[16,11,1,13],[16,11,1,13],[16,11,1,18],[16,11,1,18],[16,11,6,3],[16,11,6,3],[16,11,6,8],[16,11,6,8],[16,15,11,13],[16,15,11,13],[16,15,11,17],[16,15,11,17],[16,15,16,3],[16,15,16,3],[16,15,16,7],[16,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,11,1,13],[16,11,1,13],[16,11,1,18],[16,11,1,18],[16,11,6,3],[16,11,6,3],[16,11,6,8],[16,11,6,8],[16,15,11,13],[16,15,11,13],[16,15,11,17],[16,15,11,17],[16,15,16,3],[16,15,16,3],[16,15,16,7],[16,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo38, memo45]

private theorem memo85 :
    prefixPreimages [9,7,7,7,11] [] 1 0 0 1 7=[[5,12,1,2,3],[5,12,1,2,3],[5,12,1,2,8],[5,12,1,2,8],[5,12,1,6,13],[5,12,1,6,13],[5,12,1,6,18],[5,12,1,6,18],[5,12,5,12,3],[5,12,5,12,3],[5,12,5,12,7],[5,12,5,12,7],[5,12,5,16,13],[5,12,5,16,13],[5,12,5,16,17],[5,12,5,16,17],[5,16,11,1,13],[5,16,11,1,13],[5,16,11,1,18],[5,16,11,1,18],[5,16,11,6,3],[5,16,11,6,3],[5,16,11,6,8],[5,16,11,6,8],[5,16,15,11,13],[5,16,15,11,13],[5,16,15,11,17],[5,16,15,11,17],[5,16,15,16,3],[5,16,15,16,3],[5,16,15,16,7],[5,16,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[5,12,1,2,3],[5,12,1,2,3],[5,12,1,2,8],[5,12,1,2,8],[5,12,1,6,13],[5,12,1,6,13],[5,12,1,6,18],[5,12,1,6,18],[5,12,5,12,3],[5,12,5,12,3],[5,12,5,12,7],[5,12,5,12,7],[5,12,5,16,13],[5,12,5,16,13],[5,12,5,16,17],[5,12,5,16,17],[5,16,11,1,13],[5,16,11,1,13],[5,16,11,1,18],[5,16,11,1,18],[5,16,11,6,3],[5,16,11,6,3],[5,16,11,6,8],[5,16,11,6,8],[5,16,15,11,13],[5,16,15,11,13],[5,16,15,11,17],[5,16,15,11,17],[5,16,15,16,3],[5,16,15,16,3],[5,16,15,16,7],[5,16,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo83, memo84]

private theorem memo86 :
    prefixPreimages [12,9,7,7,7,11] [] 0 1 1 0 5=[[13,1,2,1,12,3],[13,1,2,1,12,3],[13,1,2,1,12,7],[13,1,2,1,12,7],[13,1,2,1,16,13],[13,1,2,1,16,13],[13,1,2,1,16,17],[13,1,2,1,16,17],[13,1,2,6,2,3],[13,1,2,6,2,3],[13,1,2,6,2,8],[13,1,2,6,2,8],[13,1,2,6,6,13],[13,1,2,6,6,13],[13,1,2,6,6,18],[13,1,2,6,6,18],[13,1,6,11,11,13],[13,1,6,11,11,13],[13,1,6,11,11,17],[13,1,6,11,11,17],[13,1,6,11,16,3],[13,1,6,11,16,3],[13,1,6,11,16,7],[13,1,6,11,16,7],[13,1,6,16,1,13],[13,1,6,16,1,13],[13,1,6,16,1,18],[13,1,6,16,1,18],[13,1,6,16,6,3],[13,1,6,16,6,3],[13,1,6,16,6,8],[13,1,6,16,6,8],[13,5,12,1,2,3],[13,5,12,1,2,3],[13,5,12,1,2,8],[13,5,12,1,2,8],[13,5,12,1,6,13],[13,5,12,1,6,13],[13,5,12,1,6,18],[13,5,12,1,6,18],[13,5,12,5,12,3],[13,5,12,5,12,3],[13,5,12,5,12,7],[13,5,12,5,12,7],[13,5,12,5,16,13],[13,5,12,5,16,13],[13,5,12,5,16,17],[13,5,12,5,16,17],[13,5,16,11,1,13],[13,5,16,11,1,13],[13,5,16,11,1,18],[13,5,16,11,1,18],[13,5,16,11,6,3],[13,5,16,11,6,3],[13,5,16,11,6,8],[13,5,16,11,6,8],[13,5,16,15,11,13],[13,5,16,15,11,13],[13,5,16,15,11,17],[13,5,16,15,11,17],[13,5,16,15,16,3],[13,5,16,15,16,3],[13,5,16,15,16,7],[13,5,16,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[13,1,2,1,12,3],[13,1,2,1,12,3],[13,1,2,1,12,7],[13,1,2,1,12,7],[13,1,2,1,16,13],[13,1,2,1,16,13],[13,1,2,1,16,17],[13,1,2,1,16,17],[13,1,2,6,2,3],[13,1,2,6,2,3],[13,1,2,6,2,8],[13,1,2,6,2,8],[13,1,2,6,6,13],[13,1,2,6,6,13],[13,1,2,6,6,18],[13,1,2,6,6,18],[13,1,6,11,11,13],[13,1,6,11,11,13],[13,1,6,11,11,17],[13,1,6,11,11,17],[13,1,6,11,16,3],[13,1,6,11,16,3],[13,1,6,11,16,7],[13,1,6,11,16,7],[13,1,6,16,1,13],[13,1,6,16,1,13],[13,1,6,16,1,18],[13,1,6,16,1,18],[13,1,6,16,6,3],[13,1,6,16,6,3],[13,1,6,16,6,8],[13,1,6,16,6,8],[13,5,12,1,2,3],[13,5,12,1,2,3],[13,5,12,1,2,8],[13,5,12,1,2,8],[13,5,12,1,6,13],[13,5,12,1,6,13],[13,5,12,1,6,18],[13,5,12,1,6,18],[13,5,12,5,12,3],[13,5,12,5,12,3],[13,5,12,5,12,7],[13,5,12,5,12,7],[13,5,12,5,16,13],[13,5,12,5,16,13],[13,5,12,5,16,17],[13,5,12,5,16,17],[13,5,16,11,1,13],[13,5,16,11,1,13],[13,5,16,11,1,18],[13,5,16,11,1,18],[13,5,16,11,6,3],[13,5,16,11,6,3],[13,5,16,11,6,8],[13,5,16,11,6,8],[13,5,16,15,11,13],[13,5,16,15,11,13],[13,5,16,15,11,17],[13,5,16,15,11,17],[13,5,16,15,16,3],[13,5,16,15,16,3],[13,5,16,15,16,7],[13,5,16,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo82, memo85]

private theorem memo87 :
    prefixPreimages [7,7,7,11] [] 1 0 0 0 3=[[1,11,11,13],[1,11,11,13],[1,11,11,17],[1,11,11,17],[1,11,16,3],[1,11,16,3],[1,11,16,7],[1,11,16,7],[1,16,1,13],[1,16,1,13],[1,16,1,18],[1,16,1,18],[1,16,6,3],[1,16,6,3],[1,16,6,8],[1,16,6,8]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[1,11,11,13],[1,11,11,13],[1,11,11,17],[1,11,11,17],[1,11,16,3],[1,11,16,3],[1,11,16,7],[1,11,16,7],[1,16,1,13],[1,16,1,13],[1,16,1,18],[1,16,1,18],[1,16,6,3],[1,16,6,3],[1,16,6,8],[1,16,6,8]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo71, memo72]

private theorem memo88 :
    prefixPreimages [7,7,7,11] [] 1 0 0 1 4=[[6,1,12,3],[6,1,12,3],[6,1,12,7],[6,1,12,7],[6,1,16,13],[6,1,16,13],[6,1,16,17],[6,1,16,17],[6,6,2,3],[6,6,2,3],[6,6,2,8],[6,6,2,8],[6,6,6,13],[6,6,6,13],[6,6,6,18],[6,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+4=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[6,1,12,3],[6,1,12,3],[6,1,12,7],[6,1,12,7],[6,1,16,13],[6,1,16,13],[6,1,16,17],[6,1,16,17],[6,6,2,3],[6,6,2,3],[6,6,2,8],[6,6,2,8],[6,6,6,13],[6,6,6,13],[6,6,6,18],[6,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo74, memo75]

private theorem memo89 :
    prefixPreimages [9,7,7,7,11] [] 1 1 1 0 5=[[11,1,11,11,13],[11,1,11,11,13],[11,1,11,11,17],[11,1,11,11,17],[11,1,11,16,3],[11,1,11,16,3],[11,1,11,16,7],[11,1,11,16,7],[11,1,16,1,13],[11,1,16,1,13],[11,1,16,1,18],[11,1,16,1,18],[11,1,16,6,3],[11,1,16,6,3],[11,1,16,6,8],[11,1,16,6,8],[11,6,1,12,3],[11,6,1,12,3],[11,6,1,12,7],[11,6,1,12,7],[11,6,1,16,13],[11,6,1,16,13],[11,6,1,16,17],[11,6,1,16,17],[11,6,6,2,3],[11,6,6,2,3],[11,6,6,2,8],[11,6,6,2,8],[11,6,6,6,13],[11,6,6,6,13],[11,6,6,6,18],[11,6,6,6,18]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,1,11,11,13],[11,1,11,11,13],[11,1,11,11,17],[11,1,11,11,17],[11,1,11,16,3],[11,1,11,16,3],[11,1,11,16,7],[11,1,11,16,7],[11,1,16,1,13],[11,1,16,1,13],[11,1,16,1,18],[11,1,16,1,18],[11,1,16,6,3],[11,1,16,6,3],[11,1,16,6,8],[11,1,16,6,8],[11,6,1,12,3],[11,6,1,12,3],[11,6,1,12,7],[11,6,1,12,7],[11,6,1,16,13],[11,6,1,16,13],[11,6,1,16,17],[11,6,1,16,17],[11,6,6,2,3],[11,6,6,2,3],[11,6,6,2,8],[11,6,6,2,8],[11,6,6,6,13],[11,6,6,6,13],[11,6,6,6,18],[11,6,6,6,18]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo87, memo88]

private theorem memo90 :
    prefixPreimages [7,7,7,11] [] 1 1 1 0 2=[[11,11,1,13],[11,11,1,13],[11,11,1,18],[11,11,1,18],[11,11,6,3],[11,11,6,3],[11,11,6,8],[11,11,6,8],[11,15,11,13],[11,15,11,13],[11,15,11,17],[11,15,11,17],[11,15,16,3],[11,15,16,3],[11,15,16,7],[11,15,16,7]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+2=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[11,11,1,13],[11,11,1,13],[11,11,1,18],[11,11,1,18],[11,11,6,3],[11,11,6,3],[11,11,6,8],[11,11,6,8],[11,15,11,13],[11,15,11,13],[11,15,11,17],[11,15,11,17],[11,15,16,3],[11,15,16,3],[11,15,16,7],[11,15,16,7]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo64, memo65]

private theorem memo91 :
    prefixPreimages [7,7,7,11] [] 1 1 1 1 3=[[16,1,2,3],[16,1,2,3],[16,1,2,8],[16,1,2,8],[16,1,6,13],[16,1,6,13],[16,1,6,18],[16,1,6,18],[16,5,12,3],[16,5,12,3],[16,5,12,7],[16,5,12,7],[16,5,16,13],[16,5,16,13],[16,5,16,17],[16,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+3=7 then
          (prefixPreimages [7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[16,1,2,3],[16,1,2,3],[16,1,2,8],[16,1,2,8],[16,1,6,13],[16,1,6,13],[16,1,6,18],[16,1,6,18],[16,5,12,3],[16,5,12,3],[16,5,12,7],[16,5,12,7],[16,5,16,13],[16,5,16,13],[16,5,16,17],[16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo67, memo68]

private theorem memo92 :
    prefixPreimages [9,7,7,7,11] [] 1 1 1 1 6=[[15,11,11,1,13],[15,11,11,1,13],[15,11,11,1,18],[15,11,11,1,18],[15,11,11,6,3],[15,11,11,6,3],[15,11,11,6,8],[15,11,11,6,8],[15,11,15,11,13],[15,11,15,11,13],[15,11,15,11,17],[15,11,15,11,17],[15,11,15,16,3],[15,11,15,16,3],[15,11,15,16,7],[15,11,15,16,7],[15,16,1,2,3],[15,16,1,2,3],[15,16,1,2,8],[15,16,1,2,8],[15,16,1,6,13],[15,16,1,6,13],[15,16,1,6,18],[15,16,1,6,18],[15,16,5,12,3],[15,16,5,12,3],[15,16,5,12,7],[15,16,5,12,7],[15,16,5,16,13],[15,16,5,16,13],[15,16,5,16,17],[15,16,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=9 then
          (prefixPreimages [7,7,7,11] ([] : List Nat).tail
            ((a+1)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[15,11,11,1,13],[15,11,11,1,13],[15,11,11,1,18],[15,11,11,1,18],[15,11,11,6,3],[15,11,11,6,3],[15,11,11,6,8],[15,11,11,6,8],[15,11,15,11,13],[15,11,15,11,13],[15,11,15,11,17],[15,11,15,11,17],[15,11,15,16,3],[15,11,15,16,3],[15,11,15,16,7],[15,11,15,16,7],[15,16,1,2,3],[15,16,1,2,3],[15,16,1,2,8],[15,16,1,2,8],[15,16,1,6,13],[15,16,1,6,13],[15,16,1,6,18],[15,16,1,6,18],[15,16,5,12,3],[15,16,5,12,3],[15,16,5,12,7],[15,16,5,12,7],[15,16,5,16,13],[15,16,5,16,13],[15,16,5,16,17],[15,16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo90, memo91]

private theorem memo93 :
    prefixPreimages [12,9,7,7,7,11] [] 0 1 1 1 6=[[17,11,1,11,11,13],[17,11,1,11,11,13],[17,11,1,11,11,17],[17,11,1,11,11,17],[17,11,1,11,16,3],[17,11,1,11,16,3],[17,11,1,11,16,7],[17,11,1,11,16,7],[17,11,1,16,1,13],[17,11,1,16,1,13],[17,11,1,16,1,18],[17,11,1,16,1,18],[17,11,1,16,6,3],[17,11,1,16,6,3],[17,11,1,16,6,8],[17,11,1,16,6,8],[17,11,6,1,12,3],[17,11,6,1,12,3],[17,11,6,1,12,7],[17,11,6,1,12,7],[17,11,6,1,16,13],[17,11,6,1,16,13],[17,11,6,1,16,17],[17,11,6,1,16,17],[17,11,6,6,2,3],[17,11,6,6,2,3],[17,11,6,6,2,8],[17,11,6,6,2,8],[17,11,6,6,6,13],[17,11,6,6,6,13],[17,11,6,6,6,18],[17,11,6,6,6,18],[17,15,11,11,1,13],[17,15,11,11,1,13],[17,15,11,11,1,18],[17,15,11,11,1,18],[17,15,11,11,6,3],[17,15,11,11,6,3],[17,15,11,11,6,8],[17,15,11,11,6,8],[17,15,11,15,11,13],[17,15,11,15,11,13],[17,15,11,15,11,17],[17,15,11,15,11,17],[17,15,11,15,16,3],[17,15,11,15,16,3],[17,15,11,15,16,7],[17,15,11,15,16,7],[17,15,16,1,2,3],[17,15,16,1,2,3],[17,15,16,1,2,8],[17,15,16,1,2,8],[17,15,16,1,6,13],[17,15,16,1,6,13],[17,15,16,1,6,18],[17,15,16,1,6,18],[17,15,16,5,12,3],[17,15,16,5,12,3],[17,15,16,5,12,7],[17,15,16,5,12,7],[17,15,16,5,16,13],[17,15,16,5,16,13],[17,15,16,5,16,17],[17,15,16,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[17,11,1,11,11,13],[17,11,1,11,11,13],[17,11,1,11,11,17],[17,11,1,11,11,17],[17,11,1,11,16,3],[17,11,1,11,16,3],[17,11,1,11,16,7],[17,11,1,11,16,7],[17,11,1,16,1,13],[17,11,1,16,1,13],[17,11,1,16,1,18],[17,11,1,16,1,18],[17,11,1,16,6,3],[17,11,1,16,6,3],[17,11,1,16,6,8],[17,11,1,16,6,8],[17,11,6,1,12,3],[17,11,6,1,12,3],[17,11,6,1,12,7],[17,11,6,1,12,7],[17,11,6,1,16,13],[17,11,6,1,16,13],[17,11,6,1,16,17],[17,11,6,1,16,17],[17,11,6,6,2,3],[17,11,6,6,2,3],[17,11,6,6,2,8],[17,11,6,6,2,8],[17,11,6,6,6,13],[17,11,6,6,6,13],[17,11,6,6,6,18],[17,11,6,6,6,18],[17,15,11,11,1,13],[17,15,11,11,1,13],[17,15,11,11,1,18],[17,15,11,11,1,18],[17,15,11,11,6,3],[17,15,11,11,6,3],[17,15,11,11,6,8],[17,15,11,11,6,8],[17,15,11,15,11,13],[17,15,11,15,11,13],[17,15,11,15,11,17],[17,15,11,15,11,17],[17,15,11,15,16,3],[17,15,11,15,16,3],[17,15,11,15,16,7],[17,15,11,15,16,7],[17,15,16,1,2,3],[17,15,16,1,2,3],[17,15,16,1,2,8],[17,15,16,1,2,8],[17,15,16,1,6,13],[17,15,16,1,6,13],[17,15,16,1,6,18],[17,15,16,1,6,18],[17,15,16,5,12,3],[17,15,16,5,12,3],[17,15,16,5,12,7],[17,15,16,5,12,7],[17,15,16,5,16,13],[17,15,16,5,16,13],[17,15,16,5,16,17],[17,15,16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo89, memo92]

private theorem memo94 :
    prefixPreimages [12,12,9,7,7,7,11] [] 0 1 0 1 6=[[7,13,1,2,1,12,3],[7,13,1,2,1,12,3],[7,13,1,2,1,12,7],[7,13,1,2,1,12,7],[7,13,1,2,1,16,13],[7,13,1,2,1,16,13],[7,13,1,2,1,16,17],[7,13,1,2,1,16,17],[7,13,1,2,6,2,3],[7,13,1,2,6,2,3],[7,13,1,2,6,2,8],[7,13,1,2,6,2,8],[7,13,1,2,6,6,13],[7,13,1,2,6,6,13],[7,13,1,2,6,6,18],[7,13,1,2,6,6,18],[7,13,1,6,11,11,13],[7,13,1,6,11,11,13],[7,13,1,6,11,11,17],[7,13,1,6,11,11,17],[7,13,1,6,11,16,3],[7,13,1,6,11,16,3],[7,13,1,6,11,16,7],[7,13,1,6,11,16,7],[7,13,1,6,16,1,13],[7,13,1,6,16,1,13],[7,13,1,6,16,1,18],[7,13,1,6,16,1,18],[7,13,1,6,16,6,3],[7,13,1,6,16,6,3],[7,13,1,6,16,6,8],[7,13,1,6,16,6,8],[7,13,5,12,1,2,3],[7,13,5,12,1,2,3],[7,13,5,12,1,2,8],[7,13,5,12,1,2,8],[7,13,5,12,1,6,13],[7,13,5,12,1,6,13],[7,13,5,12,1,6,18],[7,13,5,12,1,6,18],[7,13,5,12,5,12,3],[7,13,5,12,5,12,3],[7,13,5,12,5,12,7],[7,13,5,12,5,12,7],[7,13,5,12,5,16,13],[7,13,5,12,5,16,13],[7,13,5,12,5,16,17],[7,13,5,12,5,16,17],[7,13,5,16,11,1,13],[7,13,5,16,11,1,13],[7,13,5,16,11,1,18],[7,13,5,16,11,1,18],[7,13,5,16,11,6,3],[7,13,5,16,11,6,3],[7,13,5,16,11,6,8],[7,13,5,16,11,6,8],[7,13,5,16,15,11,13],[7,13,5,16,15,11,13],[7,13,5,16,15,11,17],[7,13,5,16,15,11,17],[7,13,5,16,15,16,3],[7,13,5,16,15,16,3],[7,13,5,16,15,16,7],[7,13,5,16,15,16,7],[7,17,11,1,11,11,13],[7,17,11,1,11,11,13],[7,17,11,1,11,11,17],[7,17,11,1,11,11,17],[7,17,11,1,11,16,3],[7,17,11,1,11,16,3],[7,17,11,1,11,16,7],[7,17,11,1,11,16,7],[7,17,11,1,16,1,13],[7,17,11,1,16,1,13],[7,17,11,1,16,1,18],[7,17,11,1,16,1,18],[7,17,11,1,16,6,3],[7,17,11,1,16,6,3],[7,17,11,1,16,6,8],[7,17,11,1,16,6,8],[7,17,11,6,1,12,3],[7,17,11,6,1,12,3],[7,17,11,6,1,12,7],[7,17,11,6,1,12,7],[7,17,11,6,1,16,13],[7,17,11,6,1,16,13],[7,17,11,6,1,16,17],[7,17,11,6,1,16,17],[7,17,11,6,6,2,3],[7,17,11,6,6,2,3],[7,17,11,6,6,2,8],[7,17,11,6,6,2,8],[7,17,11,6,6,6,13],[7,17,11,6,6,6,13],[7,17,11,6,6,6,18],[7,17,11,6,6,6,18],[7,17,15,11,11,1,13],[7,17,15,11,11,1,13],[7,17,15,11,11,1,18],[7,17,15,11,11,1,18],[7,17,15,11,11,6,3],[7,17,15,11,11,6,3],[7,17,15,11,11,6,8],[7,17,15,11,11,6,8],[7,17,15,11,15,11,13],[7,17,15,11,15,11,13],[7,17,15,11,15,11,17],[7,17,15,11,15,11,17],[7,17,15,11,15,16,3],[7,17,15,11,15,16,3],[7,17,15,11,15,16,7],[7,17,15,11,15,16,7],[7,17,15,16,1,2,3],[7,17,15,16,1,2,3],[7,17,15,16,1,2,8],[7,17,15,16,1,2,8],[7,17,15,16,1,6,13],[7,17,15,16,1,6,13],[7,17,15,16,1,6,18],[7,17,15,16,1,6,18],[7,17,15,16,5,12,3],[7,17,15,16,5,12,3],[7,17,15,16,5,12,7],[7,17,15,16,5,12,7],[7,17,15,16,5,16,13],[7,17,15,16,5,16,13],[7,17,15,16,5,16,17],[7,17,15,16,5,16,17]] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,7,7,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[7,13,1,2,1,12,3],[7,13,1,2,1,12,3],[7,13,1,2,1,12,7],[7,13,1,2,1,12,7],[7,13,1,2,1,16,13],[7,13,1,2,1,16,13],[7,13,1,2,1,16,17],[7,13,1,2,1,16,17],[7,13,1,2,6,2,3],[7,13,1,2,6,2,3],[7,13,1,2,6,2,8],[7,13,1,2,6,2,8],[7,13,1,2,6,6,13],[7,13,1,2,6,6,13],[7,13,1,2,6,6,18],[7,13,1,2,6,6,18],[7,13,1,6,11,11,13],[7,13,1,6,11,11,13],[7,13,1,6,11,11,17],[7,13,1,6,11,11,17],[7,13,1,6,11,16,3],[7,13,1,6,11,16,3],[7,13,1,6,11,16,7],[7,13,1,6,11,16,7],[7,13,1,6,16,1,13],[7,13,1,6,16,1,13],[7,13,1,6,16,1,18],[7,13,1,6,16,1,18],[7,13,1,6,16,6,3],[7,13,1,6,16,6,3],[7,13,1,6,16,6,8],[7,13,1,6,16,6,8],[7,13,5,12,1,2,3],[7,13,5,12,1,2,3],[7,13,5,12,1,2,8],[7,13,5,12,1,2,8],[7,13,5,12,1,6,13],[7,13,5,12,1,6,13],[7,13,5,12,1,6,18],[7,13,5,12,1,6,18],[7,13,5,12,5,12,3],[7,13,5,12,5,12,3],[7,13,5,12,5,12,7],[7,13,5,12,5,12,7],[7,13,5,12,5,16,13],[7,13,5,12,5,16,13],[7,13,5,12,5,16,17],[7,13,5,12,5,16,17],[7,13,5,16,11,1,13],[7,13,5,16,11,1,13],[7,13,5,16,11,1,18],[7,13,5,16,11,1,18],[7,13,5,16,11,6,3],[7,13,5,16,11,6,3],[7,13,5,16,11,6,8],[7,13,5,16,11,6,8],[7,13,5,16,15,11,13],[7,13,5,16,15,11,13],[7,13,5,16,15,11,17],[7,13,5,16,15,11,17],[7,13,5,16,15,16,3],[7,13,5,16,15,16,3],[7,13,5,16,15,16,7],[7,13,5,16,15,16,7],[7,17,11,1,11,11,13],[7,17,11,1,11,11,13],[7,17,11,1,11,11,17],[7,17,11,1,11,11,17],[7,17,11,1,11,16,3],[7,17,11,1,11,16,3],[7,17,11,1,11,16,7],[7,17,11,1,11,16,7],[7,17,11,1,16,1,13],[7,17,11,1,16,1,13],[7,17,11,1,16,1,18],[7,17,11,1,16,1,18],[7,17,11,1,16,6,3],[7,17,11,1,16,6,3],[7,17,11,1,16,6,8],[7,17,11,1,16,6,8],[7,17,11,6,1,12,3],[7,17,11,6,1,12,3],[7,17,11,6,1,12,7],[7,17,11,6,1,12,7],[7,17,11,6,1,16,13],[7,17,11,6,1,16,13],[7,17,11,6,1,16,17],[7,17,11,6,1,16,17],[7,17,11,6,6,2,3],[7,17,11,6,6,2,3],[7,17,11,6,6,2,8],[7,17,11,6,6,2,8],[7,17,11,6,6,6,13],[7,17,11,6,6,6,13],[7,17,11,6,6,6,18],[7,17,11,6,6,6,18],[7,17,15,11,11,1,13],[7,17,15,11,11,1,13],[7,17,15,11,11,1,18],[7,17,15,11,11,1,18],[7,17,15,11,11,6,3],[7,17,15,11,11,6,3],[7,17,15,11,11,6,8],[7,17,15,11,11,6,8],[7,17,15,11,15,11,13],[7,17,15,11,15,11,13],[7,17,15,11,15,11,17],[7,17,15,11,15,11,17],[7,17,15,11,15,16,3],[7,17,15,11,15,16,3],[7,17,15,11,15,16,7],[7,17,15,11,15,16,7],[7,17,15,16,1,2,3],[7,17,15,16,1,2,3],[7,17,15,16,1,2,8],[7,17,15,16,1,2,8],[7,17,15,16,1,6,13],[7,17,15,16,1,6,13],[7,17,15,16,1,6,18],[7,17,15,16,1,6,18],[7,17,15,16,5,12,3],[7,17,15,16,5,12,3],[7,17,15,16,5,12,7],[7,17,15,16,5,12,7],[7,17,15,16,5,16,13],[7,17,15,16,5,16,13],[7,17,15,16,5,16,17],[7,17,15,16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo86, memo93]

private theorem memo95 :
    prefixPreimages [7,12,12,9,7,7,7,11] [7] 1 0 0 1 2=[[7,3,3,1,12,1,2,3],[7,3,3,1,12,1,2,3],[7,3,3,1,12,1,2,8],[7,3,3,1,12,1,2,8],[7,3,3,1,12,1,6,13],[7,3,3,1,12,1,6,13],[7,3,3,1,12,1,6,18],[7,3,3,1,12,1,6,18],[7,3,3,1,12,5,12,3],[7,3,3,1,12,5,12,3],[7,3,3,1,12,5,12,7],[7,3,3,1,12,5,12,7],[7,3,3,1,12,5,16,13],[7,3,3,1,12,5,16,13],[7,3,3,1,12,5,16,17],[7,3,3,1,12,5,16,17],[7,3,3,1,16,11,1,13],[7,3,3,1,16,11,1,13],[7,3,3,1,16,11,1,18],[7,3,3,1,16,11,1,18],[7,3,3,1,16,11,6,3],[7,3,3,1,16,11,6,3],[7,3,3,1,16,11,6,8],[7,3,3,1,16,11,6,8],[7,3,3,1,16,15,11,13],[7,3,3,1,16,15,11,13],[7,3,3,1,16,15,11,17],[7,3,3,1,16,15,11,17],[7,3,3,1,16,15,16,3],[7,3,3,1,16,15,16,3],[7,3,3,1,16,15,16,7],[7,3,3,1,16,15,16,7],[7,3,3,6,2,1,12,3],[7,3,3,6,2,1,12,3],[7,3,3,6,2,1,12,7],[7,3,3,6,2,1,12,7],[7,3,3,6,2,1,16,13],[7,3,3,6,2,1,16,13],[7,3,3,6,2,1,16,17],[7,3,3,6,2,1,16,17],[7,3,3,6,2,6,2,3],[7,3,3,6,2,6,2,3],[7,3,3,6,2,6,2,8],[7,3,3,6,2,6,2,8],[7,3,3,6,2,6,6,13],[7,3,3,6,2,6,6,13],[7,3,3,6,2,6,6,18],[7,3,3,6,2,6,6,18],[7,3,3,6,6,11,11,13],[7,3,3,6,6,11,11,13],[7,3,3,6,6,11,11,17],[7,3,3,6,6,11,11,17],[7,3,3,6,6,11,16,3],[7,3,3,6,6,11,16,3],[7,3,3,6,6,11,16,7],[7,3,3,6,6,11,16,7],[7,3,3,6,6,16,1,13],[7,3,3,6,6,16,1,13],[7,3,3,6,6,16,1,18],[7,3,3,6,6,16,1,18],[7,3,3,6,6,16,6,3],[7,3,3,6,6,16,6,3],[7,3,3,6,6,16,6,8],[7,3,3,6,6,16,6,8],[7,3,7,11,11,11,1,13],[7,3,7,11,11,11,1,13],[7,3,7,11,11,11,1,18],[7,3,7,11,11,11,1,18],[7,3,7,11,11,11,6,3],[7,3,7,11,11,11,6,3],[7,3,7,11,11,11,6,8],[7,3,7,11,11,11,6,8],[7,3,7,11,11,15,11,13],[7,3,7,11,11,15,11,13],[7,3,7,11,11,15,11,17],[7,3,7,11,11,15,11,17],[7,3,7,11,11,15,16,3],[7,3,7,11,11,15,16,3],[7,3,7,11,11,15,16,7],[7,3,7,11,11,15,16,7],[7,3,7,11,16,1,2,3],[7,3,7,11,16,1,2,3],[7,3,7,11,16,1,2,8],[7,3,7,11,16,1,2,8],[7,3,7,11,16,1,6,13],[7,3,7,11,16,1,6,13],[7,3,7,11,16,1,6,18],[7,3,7,11,16,1,6,18],[7,3,7,11,16,5,12,3],[7,3,7,11,16,5,12,3],[7,3,7,11,16,5,12,7],[7,3,7,11,16,5,12,7],[7,3,7,11,16,5,16,13],[7,3,7,11,16,5,16,13],[7,3,7,11,16,5,16,17],[7,3,7,11,16,5,16,17],[7,3,7,16,1,11,11,13],[7,3,7,16,1,11,11,13],[7,3,7,16,1,11,11,17],[7,3,7,16,1,11,11,17],[7,3,7,16,1,11,16,3],[7,3,7,16,1,11,16,3],[7,3,7,16,1,11,16,7],[7,3,7,16,1,11,16,7],[7,3,7,16,1,16,1,13],[7,3,7,16,1,16,1,13],[7,3,7,16,1,16,1,18],[7,3,7,16,1,16,1,18],[7,3,7,16,1,16,6,3],[7,3,7,16,1,16,6,3],[7,3,7,16,1,16,6,8],[7,3,7,16,1,16,6,8],[7,3,7,16,6,1,12,3],[7,3,7,16,6,1,12,3],[7,3,7,16,6,1,12,7],[7,3,7,16,6,1,12,7],[7,3,7,16,6,1,16,13],[7,3,7,16,6,1,16,13],[7,3,7,16,6,1,16,17],[7,3,7,16,6,1,16,17],[7,3,7,16,6,6,2,3],[7,3,7,16,6,6,2,3],[7,3,7,16,6,6,2,8],[7,3,7,16,6,6,2,8],[7,3,7,16,6,6,6,13],[7,3,7,16,6,6,6,13],[7,3,7,16,6,6,6,18],[7,3,7,16,6,6,6,18],[7,7,13,1,2,1,12,3],[7,7,13,1,2,1,12,3],[7,7,13,1,2,1,12,7],[7,7,13,1,2,1,12,7],[7,7,13,1,2,1,16,13],[7,7,13,1,2,1,16,13],[7,7,13,1,2,1,16,17],[7,7,13,1,2,1,16,17],[7,7,13,1,2,6,2,3],[7,7,13,1,2,6,2,3],[7,7,13,1,2,6,2,8],[7,7,13,1,2,6,2,8],[7,7,13,1,2,6,6,13],[7,7,13,1,2,6,6,13],[7,7,13,1,2,6,6,18],[7,7,13,1,2,6,6,18],[7,7,13,1,6,11,11,13],[7,7,13,1,6,11,11,13],[7,7,13,1,6,11,11,17],[7,7,13,1,6,11,11,17],[7,7,13,1,6,11,16,3],[7,7,13,1,6,11,16,3],[7,7,13,1,6,11,16,7],[7,7,13,1,6,11,16,7],[7,7,13,1,6,16,1,13],[7,7,13,1,6,16,1,13],[7,7,13,1,6,16,1,18],[7,7,13,1,6,16,1,18],[7,7,13,1,6,16,6,3],[7,7,13,1,6,16,6,3],[7,7,13,1,6,16,6,8],[7,7,13,1,6,16,6,8],[7,7,13,5,12,1,2,3],[7,7,13,5,12,1,2,3],[7,7,13,5,12,1,2,8],[7,7,13,5,12,1,2,8],[7,7,13,5,12,1,6,13],[7,7,13,5,12,1,6,13],[7,7,13,5,12,1,6,18],[7,7,13,5,12,1,6,18],[7,7,13,5,12,5,12,3],[7,7,13,5,12,5,12,3],[7,7,13,5,12,5,12,7],[7,7,13,5,12,5,12,7],[7,7,13,5,12,5,16,13],[7,7,13,5,12,5,16,13],[7,7,13,5,12,5,16,17],[7,7,13,5,12,5,16,17],[7,7,13,5,16,11,1,13],[7,7,13,5,16,11,1,13],[7,7,13,5,16,11,1,18],[7,7,13,5,16,11,1,18],[7,7,13,5,16,11,6,3],[7,7,13,5,16,11,6,3],[7,7,13,5,16,11,6,8],[7,7,13,5,16,11,6,8],[7,7,13,5,16,15,11,13],[7,7,13,5,16,15,11,13],[7,7,13,5,16,15,11,17],[7,7,13,5,16,15,11,17],[7,7,13,5,16,15,16,3],[7,7,13,5,16,15,16,3],[7,7,13,5,16,15,16,7],[7,7,13,5,16,15,16,7],[7,7,17,11,1,11,11,13],[7,7,17,11,1,11,11,13],[7,7,17,11,1,11,11,17],[7,7,17,11,1,11,11,17],[7,7,17,11,1,11,16,3],[7,7,17,11,1,11,16,3],[7,7,17,11,1,11,16,7],[7,7,17,11,1,11,16,7],[7,7,17,11,1,16,1,13],[7,7,17,11,1,16,1,13],[7,7,17,11,1,16,1,18],[7,7,17,11,1,16,1,18],[7,7,17,11,1,16,6,3],[7,7,17,11,1,16,6,3],[7,7,17,11,1,16,6,8],[7,7,17,11,1,16,6,8],[7,7,17,11,6,1,12,3],[7,7,17,11,6,1,12,3],[7,7,17,11,6,1,12,7],[7,7,17,11,6,1,12,7],[7,7,17,11,6,1,16,13],[7,7,17,11,6,1,16,13],[7,7,17,11,6,1,16,17],[7,7,17,11,6,1,16,17],[7,7,17,11,6,6,2,3],[7,7,17,11,6,6,2,3],[7,7,17,11,6,6,2,8],[7,7,17,11,6,6,2,8],[7,7,17,11,6,6,6,13],[7,7,17,11,6,6,6,13],[7,7,17,11,6,6,6,18],[7,7,17,11,6,6,6,18],[7,7,17,15,11,11,1,13],[7,7,17,15,11,11,1,13],[7,7,17,15,11,11,1,18],[7,7,17,15,11,11,1,18],[7,7,17,15,11,11,6,3],[7,7,17,15,11,11,6,3],[7,7,17,15,11,11,6,8],[7,7,17,15,11,11,6,8],[7,7,17,15,11,15,11,13],[7,7,17,15,11,15,11,13],[7,7,17,15,11,15,11,17],[7,7,17,15,11,15,11,17],[7,7,17,15,11,15,16,3],[7,7,17,15,11,15,16,3],[7,7,17,15,11,15,16,7],[7,7,17,15,11,15,16,7],[7,7,17,15,16,1,2,3],[7,7,17,15,16,1,2,3],[7,7,17,15,16,1,2,8],[7,7,17,15,16,1,2,8],[7,7,17,15,16,1,6,13],[7,7,17,15,16,1,6,13],[7,7,17,15,16,1,6,18],[7,7,17,15,16,1,6,18],[7,7,17,15,16,5,12,3],[7,7,17,15,16,5,12,3],[7,7,17,15,16,5,12,7],[7,7,17,15,16,5,12,7],[7,7,17,15,16,5,16,13],[7,7,17,15,16,5,16,13],[7,7,17,15,16,5,16,17],[7,7,17,15,16,5,16,17]] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,7,7,7,11] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[[7,3,3,1,12,1,2,3],[7,3,3,1,12,1,2,3],[7,3,3,1,12,1,2,8],[7,3,3,1,12,1,2,8],[7,3,3,1,12,1,6,13],[7,3,3,1,12,1,6,13],[7,3,3,1,12,1,6,18],[7,3,3,1,12,1,6,18],[7,3,3,1,12,5,12,3],[7,3,3,1,12,5,12,3],[7,3,3,1,12,5,12,7],[7,3,3,1,12,5,12,7],[7,3,3,1,12,5,16,13],[7,3,3,1,12,5,16,13],[7,3,3,1,12,5,16,17],[7,3,3,1,12,5,16,17],[7,3,3,1,16,11,1,13],[7,3,3,1,16,11,1,13],[7,3,3,1,16,11,1,18],[7,3,3,1,16,11,1,18],[7,3,3,1,16,11,6,3],[7,3,3,1,16,11,6,3],[7,3,3,1,16,11,6,8],[7,3,3,1,16,11,6,8],[7,3,3,1,16,15,11,13],[7,3,3,1,16,15,11,13],[7,3,3,1,16,15,11,17],[7,3,3,1,16,15,11,17],[7,3,3,1,16,15,16,3],[7,3,3,1,16,15,16,3],[7,3,3,1,16,15,16,7],[7,3,3,1,16,15,16,7],[7,3,3,6,2,1,12,3],[7,3,3,6,2,1,12,3],[7,3,3,6,2,1,12,7],[7,3,3,6,2,1,12,7],[7,3,3,6,2,1,16,13],[7,3,3,6,2,1,16,13],[7,3,3,6,2,1,16,17],[7,3,3,6,2,1,16,17],[7,3,3,6,2,6,2,3],[7,3,3,6,2,6,2,3],[7,3,3,6,2,6,2,8],[7,3,3,6,2,6,2,8],[7,3,3,6,2,6,6,13],[7,3,3,6,2,6,6,13],[7,3,3,6,2,6,6,18],[7,3,3,6,2,6,6,18],[7,3,3,6,6,11,11,13],[7,3,3,6,6,11,11,13],[7,3,3,6,6,11,11,17],[7,3,3,6,6,11,11,17],[7,3,3,6,6,11,16,3],[7,3,3,6,6,11,16,3],[7,3,3,6,6,11,16,7],[7,3,3,6,6,11,16,7],[7,3,3,6,6,16,1,13],[7,3,3,6,6,16,1,13],[7,3,3,6,6,16,1,18],[7,3,3,6,6,16,1,18],[7,3,3,6,6,16,6,3],[7,3,3,6,6,16,6,3],[7,3,3,6,6,16,6,8],[7,3,3,6,6,16,6,8],[7,3,7,11,11,11,1,13],[7,3,7,11,11,11,1,13],[7,3,7,11,11,11,1,18],[7,3,7,11,11,11,1,18],[7,3,7,11,11,11,6,3],[7,3,7,11,11,11,6,3],[7,3,7,11,11,11,6,8],[7,3,7,11,11,11,6,8],[7,3,7,11,11,15,11,13],[7,3,7,11,11,15,11,13],[7,3,7,11,11,15,11,17],[7,3,7,11,11,15,11,17],[7,3,7,11,11,15,16,3],[7,3,7,11,11,15,16,3],[7,3,7,11,11,15,16,7],[7,3,7,11,11,15,16,7],[7,3,7,11,16,1,2,3],[7,3,7,11,16,1,2,3],[7,3,7,11,16,1,2,8],[7,3,7,11,16,1,2,8],[7,3,7,11,16,1,6,13],[7,3,7,11,16,1,6,13],[7,3,7,11,16,1,6,18],[7,3,7,11,16,1,6,18],[7,3,7,11,16,5,12,3],[7,3,7,11,16,5,12,3],[7,3,7,11,16,5,12,7],[7,3,7,11,16,5,12,7],[7,3,7,11,16,5,16,13],[7,3,7,11,16,5,16,13],[7,3,7,11,16,5,16,17],[7,3,7,11,16,5,16,17],[7,3,7,16,1,11,11,13],[7,3,7,16,1,11,11,13],[7,3,7,16,1,11,11,17],[7,3,7,16,1,11,11,17],[7,3,7,16,1,11,16,3],[7,3,7,16,1,11,16,3],[7,3,7,16,1,11,16,7],[7,3,7,16,1,11,16,7],[7,3,7,16,1,16,1,13],[7,3,7,16,1,16,1,13],[7,3,7,16,1,16,1,18],[7,3,7,16,1,16,1,18],[7,3,7,16,1,16,6,3],[7,3,7,16,1,16,6,3],[7,3,7,16,1,16,6,8],[7,3,7,16,1,16,6,8],[7,3,7,16,6,1,12,3],[7,3,7,16,6,1,12,3],[7,3,7,16,6,1,12,7],[7,3,7,16,6,1,12,7],[7,3,7,16,6,1,16,13],[7,3,7,16,6,1,16,13],[7,3,7,16,6,1,16,17],[7,3,7,16,6,1,16,17],[7,3,7,16,6,6,2,3],[7,3,7,16,6,6,2,3],[7,3,7,16,6,6,2,8],[7,3,7,16,6,6,2,8],[7,3,7,16,6,6,6,13],[7,3,7,16,6,6,6,13],[7,3,7,16,6,6,6,18],[7,3,7,16,6,6,6,18],[7,7,13,1,2,1,12,3],[7,7,13,1,2,1,12,3],[7,7,13,1,2,1,12,7],[7,7,13,1,2,1,12,7],[7,7,13,1,2,1,16,13],[7,7,13,1,2,1,16,13],[7,7,13,1,2,1,16,17],[7,7,13,1,2,1,16,17],[7,7,13,1,2,6,2,3],[7,7,13,1,2,6,2,3],[7,7,13,1,2,6,2,8],[7,7,13,1,2,6,2,8],[7,7,13,1,2,6,6,13],[7,7,13,1,2,6,6,13],[7,7,13,1,2,6,6,18],[7,7,13,1,2,6,6,18],[7,7,13,1,6,11,11,13],[7,7,13,1,6,11,11,13],[7,7,13,1,6,11,11,17],[7,7,13,1,6,11,11,17],[7,7,13,1,6,11,16,3],[7,7,13,1,6,11,16,3],[7,7,13,1,6,11,16,7],[7,7,13,1,6,11,16,7],[7,7,13,1,6,16,1,13],[7,7,13,1,6,16,1,13],[7,7,13,1,6,16,1,18],[7,7,13,1,6,16,1,18],[7,7,13,1,6,16,6,3],[7,7,13,1,6,16,6,3],[7,7,13,1,6,16,6,8],[7,7,13,1,6,16,6,8],[7,7,13,5,12,1,2,3],[7,7,13,5,12,1,2,3],[7,7,13,5,12,1,2,8],[7,7,13,5,12,1,2,8],[7,7,13,5,12,1,6,13],[7,7,13,5,12,1,6,13],[7,7,13,5,12,1,6,18],[7,7,13,5,12,1,6,18],[7,7,13,5,12,5,12,3],[7,7,13,5,12,5,12,3],[7,7,13,5,12,5,12,7],[7,7,13,5,12,5,12,7],[7,7,13,5,12,5,16,13],[7,7,13,5,12,5,16,13],[7,7,13,5,12,5,16,17],[7,7,13,5,12,5,16,17],[7,7,13,5,16,11,1,13],[7,7,13,5,16,11,1,13],[7,7,13,5,16,11,1,18],[7,7,13,5,16,11,1,18],[7,7,13,5,16,11,6,3],[7,7,13,5,16,11,6,3],[7,7,13,5,16,11,6,8],[7,7,13,5,16,11,6,8],[7,7,13,5,16,15,11,13],[7,7,13,5,16,15,11,13],[7,7,13,5,16,15,11,17],[7,7,13,5,16,15,11,17],[7,7,13,5,16,15,16,3],[7,7,13,5,16,15,16,3],[7,7,13,5,16,15,16,7],[7,7,13,5,16,15,16,7],[7,7,17,11,1,11,11,13],[7,7,17,11,1,11,11,13],[7,7,17,11,1,11,11,17],[7,7,17,11,1,11,11,17],[7,7,17,11,1,11,16,3],[7,7,17,11,1,11,16,3],[7,7,17,11,1,11,16,7],[7,7,17,11,1,11,16,7],[7,7,17,11,1,16,1,13],[7,7,17,11,1,16,1,13],[7,7,17,11,1,16,1,18],[7,7,17,11,1,16,1,18],[7,7,17,11,1,16,6,3],[7,7,17,11,1,16,6,3],[7,7,17,11,1,16,6,8],[7,7,17,11,1,16,6,8],[7,7,17,11,6,1,12,3],[7,7,17,11,6,1,12,3],[7,7,17,11,6,1,12,7],[7,7,17,11,6,1,12,7],[7,7,17,11,6,1,16,13],[7,7,17,11,6,1,16,13],[7,7,17,11,6,1,16,17],[7,7,17,11,6,1,16,17],[7,7,17,11,6,6,2,3],[7,7,17,11,6,6,2,3],[7,7,17,11,6,6,2,8],[7,7,17,11,6,6,2,8],[7,7,17,11,6,6,6,13],[7,7,17,11,6,6,6,13],[7,7,17,11,6,6,6,18],[7,7,17,11,6,6,6,18],[7,7,17,15,11,11,1,13],[7,7,17,15,11,11,1,13],[7,7,17,15,11,11,1,18],[7,7,17,15,11,11,1,18],[7,7,17,15,11,11,6,3],[7,7,17,15,11,11,6,3],[7,7,17,15,11,11,6,8],[7,7,17,15,11,11,6,8],[7,7,17,15,11,15,11,13],[7,7,17,15,11,15,11,13],[7,7,17,15,11,15,11,17],[7,7,17,15,11,15,11,17],[7,7,17,15,11,15,16,3],[7,7,17,15,11,15,16,3],[7,7,17,15,11,15,16,7],[7,7,17,15,11,15,16,7],[7,7,17,15,16,1,2,3],[7,7,17,15,16,1,2,3],[7,7,17,15,16,1,2,8],[7,7,17,15,16,1,2,8],[7,7,17,15,16,1,6,13],[7,7,17,15,16,1,6,13],[7,7,17,15,16,1,6,18],[7,7,17,15,16,1,6,18],[7,7,17,15,16,5,12,3],[7,7,17,15,16,5,12,3],[7,7,17,15,16,5,12,7],[7,7,17,15,16,5,12,7],[7,7,17,15,16,5,16,13],[7,7,17,15,16,5,16,13],[7,7,17,15,16,5,16,17],[7,7,17,15,16,5,16,17]]
  simp only [seedHeads, digitChoices,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero, Nat.zero_add, true_and, false_and, and_true, and_false,
    if_true, if_false, List.nil_append, List.cons_append,
    memo79, memo94]

def lateRows : List (List Nat) := [[7,3,3,1,12,1,2,3],[7,3,3,1,12,1,2,3],[7,3,3,1,12,1,2,8],[7,3,3,1,12,1,2,8],[7,3,3,1,12,1,6,13],[7,3,3,1,12,1,6,13],[7,3,3,1,12,1,6,18],[7,3,3,1,12,1,6,18],[7,3,3,1,12,5,12,3],[7,3,3,1,12,5,12,3],[7,3,3,1,12,5,12,7],[7,3,3,1,12,5,12,7],[7,3,3,1,12,5,16,13],[7,3,3,1,12,5,16,13],[7,3,3,1,12,5,16,17],[7,3,3,1,12,5,16,17],[7,3,3,1,16,11,1,13],[7,3,3,1,16,11,1,13],[7,3,3,1,16,11,1,18],[7,3,3,1,16,11,1,18],[7,3,3,1,16,11,6,3],[7,3,3,1,16,11,6,3],[7,3,3,1,16,11,6,8],[7,3,3,1,16,11,6,8],[7,3,3,1,16,15,11,13],[7,3,3,1,16,15,11,13],[7,3,3,1,16,15,11,17],[7,3,3,1,16,15,11,17],[7,3,3,1,16,15,16,3],[7,3,3,1,16,15,16,3],[7,3,3,1,16,15,16,7],[7,3,3,1,16,15,16,7],[7,3,3,6,2,1,12,3],[7,3,3,6,2,1,12,3],[7,3,3,6,2,1,12,7],[7,3,3,6,2,1,12,7],[7,3,3,6,2,1,16,13],[7,3,3,6,2,1,16,13],[7,3,3,6,2,1,16,17],[7,3,3,6,2,1,16,17],[7,3,3,6,2,6,2,3],[7,3,3,6,2,6,2,3],[7,3,3,6,2,6,2,8],[7,3,3,6,2,6,2,8],[7,3,3,6,2,6,6,13],[7,3,3,6,2,6,6,13],[7,3,3,6,2,6,6,18],[7,3,3,6,2,6,6,18],[7,3,3,6,6,11,11,13],[7,3,3,6,6,11,11,13],[7,3,3,6,6,11,11,17],[7,3,3,6,6,11,11,17],[7,3,3,6,6,11,16,3],[7,3,3,6,6,11,16,3],[7,3,3,6,6,11,16,7],[7,3,3,6,6,11,16,7],[7,3,3,6,6,16,1,13],[7,3,3,6,6,16,1,13],[7,3,3,6,6,16,1,18],[7,3,3,6,6,16,1,18],[7,3,3,6,6,16,6,3],[7,3,3,6,6,16,6,3],[7,3,3,6,6,16,6,8],[7,3,3,6,6,16,6,8],[7,3,7,11,11,11,1,13],[7,3,7,11,11,11,1,13],[7,3,7,11,11,11,1,18],[7,3,7,11,11,11,1,18],[7,3,7,11,11,11,6,3],[7,3,7,11,11,11,6,3],[7,3,7,11,11,11,6,8],[7,3,7,11,11,11,6,8],[7,3,7,11,11,15,11,13],[7,3,7,11,11,15,11,13],[7,3,7,11,11,15,11,17],[7,3,7,11,11,15,11,17],[7,3,7,11,11,15,16,3],[7,3,7,11,11,15,16,3],[7,3,7,11,11,15,16,7],[7,3,7,11,11,15,16,7],[7,3,7,11,16,1,2,3],[7,3,7,11,16,1,2,3],[7,3,7,11,16,1,2,8],[7,3,7,11,16,1,2,8],[7,3,7,11,16,1,6,13],[7,3,7,11,16,1,6,13],[7,3,7,11,16,1,6,18],[7,3,7,11,16,1,6,18],[7,3,7,11,16,5,12,3],[7,3,7,11,16,5,12,3],[7,3,7,11,16,5,12,7],[7,3,7,11,16,5,12,7],[7,3,7,11,16,5,16,13],[7,3,7,11,16,5,16,13],[7,3,7,11,16,5,16,17],[7,3,7,11,16,5,16,17],[7,3,7,16,1,11,11,13],[7,3,7,16,1,11,11,13],[7,3,7,16,1,11,11,17],[7,3,7,16,1,11,11,17],[7,3,7,16,1,11,16,3],[7,3,7,16,1,11,16,3],[7,3,7,16,1,11,16,7],[7,3,7,16,1,11,16,7],[7,3,7,16,1,16,1,13],[7,3,7,16,1,16,1,13],[7,3,7,16,1,16,1,18],[7,3,7,16,1,16,1,18],[7,3,7,16,1,16,6,3],[7,3,7,16,1,16,6,3],[7,3,7,16,1,16,6,8],[7,3,7,16,1,16,6,8],[7,3,7,16,6,1,12,3],[7,3,7,16,6,1,12,3],[7,3,7,16,6,1,12,7],[7,3,7,16,6,1,12,7],[7,3,7,16,6,1,16,13],[7,3,7,16,6,1,16,13],[7,3,7,16,6,1,16,17],[7,3,7,16,6,1,16,17],[7,3,7,16,6,6,2,3],[7,3,7,16,6,6,2,3],[7,3,7,16,6,6,2,8],[7,3,7,16,6,6,2,8],[7,3,7,16,6,6,6,13],[7,3,7,16,6,6,6,13],[7,3,7,16,6,6,6,18],[7,3,7,16,6,6,6,18],[7,7,13,1,2,1,12,3],[7,7,13,1,2,1,12,3],[7,7,13,1,2,1,12,7],[7,7,13,1,2,1,12,7],[7,7,13,1,2,1,16,13],[7,7,13,1,2,1,16,13],[7,7,13,1,2,1,16,17],[7,7,13,1,2,1,16,17],[7,7,13,1,2,6,2,3],[7,7,13,1,2,6,2,3],[7,7,13,1,2,6,2,8],[7,7,13,1,2,6,2,8],[7,7,13,1,2,6,6,13],[7,7,13,1,2,6,6,13],[7,7,13,1,2,6,6,18],[7,7,13,1,2,6,6,18],[7,7,13,1,6,11,11,13],[7,7,13,1,6,11,11,13],[7,7,13,1,6,11,11,17],[7,7,13,1,6,11,11,17],[7,7,13,1,6,11,16,3],[7,7,13,1,6,11,16,3],[7,7,13,1,6,11,16,7],[7,7,13,1,6,11,16,7],[7,7,13,1,6,16,1,13],[7,7,13,1,6,16,1,13],[7,7,13,1,6,16,1,18],[7,7,13,1,6,16,1,18],[7,7,13,1,6,16,6,3],[7,7,13,1,6,16,6,3],[7,7,13,1,6,16,6,8],[7,7,13,1,6,16,6,8],[7,7,13,5,12,1,2,3],[7,7,13,5,12,1,2,3],[7,7,13,5,12,1,2,8],[7,7,13,5,12,1,2,8],[7,7,13,5,12,1,6,13],[7,7,13,5,12,1,6,13],[7,7,13,5,12,1,6,18],[7,7,13,5,12,1,6,18],[7,7,13,5,12,5,12,3],[7,7,13,5,12,5,12,3],[7,7,13,5,12,5,12,7],[7,7,13,5,12,5,12,7],[7,7,13,5,12,5,16,13],[7,7,13,5,12,5,16,13],[7,7,13,5,12,5,16,17],[7,7,13,5,12,5,16,17],[7,7,13,5,16,11,1,13],[7,7,13,5,16,11,1,13],[7,7,13,5,16,11,1,18],[7,7,13,5,16,11,1,18],[7,7,13,5,16,11,6,3],[7,7,13,5,16,11,6,3],[7,7,13,5,16,11,6,8],[7,7,13,5,16,11,6,8],[7,7,13,5,16,15,11,13],[7,7,13,5,16,15,11,13],[7,7,13,5,16,15,11,17],[7,7,13,5,16,15,11,17],[7,7,13,5,16,15,16,3],[7,7,13,5,16,15,16,3],[7,7,13,5,16,15,16,7],[7,7,13,5,16,15,16,7],[7,7,17,11,1,11,11,13],[7,7,17,11,1,11,11,13],[7,7,17,11,1,11,11,17],[7,7,17,11,1,11,11,17],[7,7,17,11,1,11,16,3],[7,7,17,11,1,11,16,3],[7,7,17,11,1,11,16,7],[7,7,17,11,1,11,16,7],[7,7,17,11,1,16,1,13],[7,7,17,11,1,16,1,13],[7,7,17,11,1,16,1,18],[7,7,17,11,1,16,1,18],[7,7,17,11,1,16,6,3],[7,7,17,11,1,16,6,3],[7,7,17,11,1,16,6,8],[7,7,17,11,1,16,6,8],[7,7,17,11,6,1,12,3],[7,7,17,11,6,1,12,3],[7,7,17,11,6,1,12,7],[7,7,17,11,6,1,12,7],[7,7,17,11,6,1,16,13],[7,7,17,11,6,1,16,13],[7,7,17,11,6,1,16,17],[7,7,17,11,6,1,16,17],[7,7,17,11,6,6,2,3],[7,7,17,11,6,6,2,3],[7,7,17,11,6,6,2,8],[7,7,17,11,6,6,2,8],[7,7,17,11,6,6,6,13],[7,7,17,11,6,6,6,13],[7,7,17,11,6,6,6,18],[7,7,17,11,6,6,6,18],[7,7,17,15,11,11,1,13],[7,7,17,15,11,11,1,13],[7,7,17,15,11,11,1,18],[7,7,17,15,11,11,1,18],[7,7,17,15,11,11,6,3],[7,7,17,15,11,11,6,3],[7,7,17,15,11,11,6,8],[7,7,17,15,11,11,6,8],[7,7,17,15,11,15,11,13],[7,7,17,15,11,15,11,13],[7,7,17,15,11,15,11,17],[7,7,17,15,11,15,11,17],[7,7,17,15,11,15,16,3],[7,7,17,15,11,15,16,3],[7,7,17,15,11,15,16,7],[7,7,17,15,11,15,16,7],[7,7,17,15,16,1,2,3],[7,7,17,15,16,1,2,3],[7,7,17,15,16,1,2,8],[7,7,17,15,16,1,2,8],[7,7,17,15,16,1,6,13],[7,7,17,15,16,1,6,13],[7,7,17,15,16,1,6,18],[7,7,17,15,16,1,6,18],[7,7,17,15,16,5,12,3],[7,7,17,15,16,5,12,3],[7,7,17,15,16,5,12,7],[7,7,17,15,16,5,12,7],[7,7,17,15,16,5,16,13],[7,7,17,15,16,5,16,13],[7,7,17,15,16,5,16,17],[7,7,17,15,16,5,16,17]]

theorem late_prefix_preimages :
    prefixPreimages [7,12,12,9,7,7,7,11] [7] 1 0 0 0 1 ++
      prefixPreimages [7,12,12,9,7,7,7,11] [7] 1 0 0 1 2=lateRows := by
  simpa only [memo0, List.nil_append, lateRows] using memo95

#print axioms memo0
#print axioms memo1
#print axioms memo2
#print axioms memo3
#print axioms memo4
#print axioms memo5
#print axioms memo6
#print axioms memo7
#print axioms memo8
#print axioms memo9
#print axioms memo10
#print axioms memo11
#print axioms memo12
#print axioms memo13
#print axioms memo14
#print axioms memo15
#print axioms memo16
#print axioms memo17
#print axioms memo18
#print axioms memo19
#print axioms memo20
#print axioms memo21
#print axioms memo22
#print axioms memo23
#print axioms memo24
#print axioms memo25
#print axioms memo26
#print axioms memo27
#print axioms memo28
#print axioms memo29
#print axioms memo30
#print axioms memo31
#print axioms memo32
#print axioms memo33
#print axioms memo34
#print axioms memo35
#print axioms memo36
#print axioms memo37
#print axioms memo38
#print axioms memo39
#print axioms memo40
#print axioms memo41
#print axioms memo42
#print axioms memo43
#print axioms memo44
#print axioms memo45
#print axioms memo46
#print axioms memo47
#print axioms memo48
#print axioms memo49
#print axioms memo50
#print axioms memo51
#print axioms memo52
#print axioms memo53
#print axioms memo54
#print axioms memo55
#print axioms memo56
#print axioms memo57
#print axioms memo58
#print axioms memo59
#print axioms memo60
#print axioms memo61
#print axioms memo62
#print axioms memo63
#print axioms memo64
#print axioms memo65
#print axioms memo66
#print axioms memo67
#print axioms memo68
#print axioms memo69
#print axioms memo70
#print axioms memo71
#print axioms memo72
#print axioms memo73
#print axioms memo74
#print axioms memo75
#print axioms memo76
#print axioms memo77
#print axioms memo78
#print axioms memo79
#print axioms memo80
#print axioms memo81
#print axioms memo82
#print axioms memo83
#print axioms memo84
#print axioms memo85
#print axioms memo86
#print axioms memo87
#print axioms memo88
#print axioms memo89
#print axioms memo90
#print axioms memo91
#print axioms memo92
#print axioms memo93
#print axioms memo94
#print axioms memo95
#print axioms late_prefix_preimages
end UniformCapLeftTailDynamics.PhaseSixteenTwentyFourHighSevenMemoLate
