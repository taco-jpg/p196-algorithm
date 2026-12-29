import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Exact phase24 nine-cell inverse obstructions for seven low-nine branches.
All original state equalities are justified in Lean; SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.PhaseTwentyFourLowNinePrefixObstruction
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def inv (ys seed : List Nat) (l r p : Nat) : List (List Nat) :=
  prefixPreimages ys seed l 0 r 0 p ++
  prefixPreimages ys seed l 0 r 1 (p+1)

private theorem state0 :
    prefixPreimages [7,12,12,9,5,2,1,3,15] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state28 :
    prefixPreimages [9,5,2,1,3,15] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state53 :
    prefixPreimages [9,5,2,1,3,15] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state54 :
    prefixPreimages [12,9,5,2,1,3,15] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,2,1,3,15] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state28,
    state53]

private theorem state62 :
    prefixPreimages [9,5,2,1,3,15] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state69 :
    prefixPreimages [9,5,2,1,3,15] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state70 :
    prefixPreimages [12,9,5,2,1,3,15] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,2,1,3,15] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state62,
    state69]

private theorem state71 :
    prefixPreimages [12,12,9,5,2,1,3,15] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,2,1,3,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state54,
    state70]

private theorem state74 :
    prefixPreimages [9,5,2,1,3,15] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state77 :
    prefixPreimages [9,5,2,1,3,15] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state78 :
    prefixPreimages [12,9,5,2,1,3,15] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,2,1,3,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state74,
    state77]

private theorem state81 :
    prefixPreimages [9,5,2,1,3,15] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state84 :
    prefixPreimages [9,5,2,1,3,15] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state85 :
    prefixPreimages [12,9,5,2,1,3,15] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,2,1,3,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state81,
    state84]

private theorem state86 :
    prefixPreimages [12,12,9,5,2,1,3,15] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,2,1,3,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state78,
    state85]

private theorem state87 :
    prefixPreimages [7,12,12,9,5,2,1,3,15] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,2,1,3,15] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state71,
    state86]

private theorem state88 :
    prefixPreimages [7,12,12,9,5,2,1,8,0] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state116 :
    prefixPreimages [9,5,2,1,8,0] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state141 :
    prefixPreimages [9,5,2,1,8,0] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state142 :
    prefixPreimages [12,9,5,2,1,8,0] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,0] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state116,
    state141]

private theorem state150 :
    prefixPreimages [9,5,2,1,8,0] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state157 :
    prefixPreimages [9,5,2,1,8,0] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state158 :
    prefixPreimages [12,9,5,2,1,8,0] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,2,1,8,0] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state150,
    state157]

private theorem state159 :
    prefixPreimages [12,12,9,5,2,1,8,0] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,2,1,8,0] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state142,
    state158]

private theorem state162 :
    prefixPreimages [9,5,2,1,8,0] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state165 :
    prefixPreimages [9,5,2,1,8,0] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state166 :
    prefixPreimages [12,9,5,2,1,8,0] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,2,1,8,0] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state162,
    state165]

private theorem state169 :
    prefixPreimages [9,5,2,1,8,0] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state172 :
    prefixPreimages [9,5,2,1,8,0] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state173 :
    prefixPreimages [12,9,5,2,1,8,0] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,0] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state169,
    state172]

private theorem state174 :
    prefixPreimages [12,12,9,5,2,1,8,0] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,2,1,8,0] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state166,
    state173]

private theorem state175 :
    prefixPreimages [7,12,12,9,5,2,1,8,0] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,2,1,8,0] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state159,
    state174]

private theorem state176 :
    prefixPreimages [7,12,12,9,5,2,1,8,1] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state204 :
    prefixPreimages [9,5,2,1,8,1] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state229 :
    prefixPreimages [9,5,2,1,8,1] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state230 :
    prefixPreimages [12,9,5,2,1,8,1] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,1] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state204,
    state229]

private theorem state238 :
    prefixPreimages [9,5,2,1,8,1] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state245 :
    prefixPreimages [9,5,2,1,8,1] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state246 :
    prefixPreimages [12,9,5,2,1,8,1] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,2,1,8,1] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state238,
    state245]

private theorem state247 :
    prefixPreimages [12,12,9,5,2,1,8,1] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,2,1,8,1] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state230,
    state246]

private theorem state250 :
    prefixPreimages [9,5,2,1,8,1] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state253 :
    prefixPreimages [9,5,2,1,8,1] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state254 :
    prefixPreimages [12,9,5,2,1,8,1] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,2,1,8,1] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state250,
    state253]

private theorem state257 :
    prefixPreimages [9,5,2,1,8,1] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state260 :
    prefixPreimages [9,5,2,1,8,1] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state261 :
    prefixPreimages [12,9,5,2,1,8,1] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,1] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state257,
    state260]

private theorem state262 :
    prefixPreimages [12,12,9,5,2,1,8,1] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,2,1,8,1] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state254,
    state261]

private theorem state263 :
    prefixPreimages [7,12,12,9,5,2,1,8,1] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,2,1,8,1] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state247,
    state262]

private theorem state264 :
    prefixPreimages [7,12,12,9,5,2,1,8,4] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state292 :
    prefixPreimages [9,5,2,1,8,4] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state317 :
    prefixPreimages [9,5,2,1,8,4] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state318 :
    prefixPreimages [12,9,5,2,1,8,4] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,4] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state292,
    state317]

private theorem state326 :
    prefixPreimages [9,5,2,1,8,4] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state333 :
    prefixPreimages [9,5,2,1,8,4] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state334 :
    prefixPreimages [12,9,5,2,1,8,4] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,2,1,8,4] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state326,
    state333]

private theorem state335 :
    prefixPreimages [12,12,9,5,2,1,8,4] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,2,1,8,4] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state318,
    state334]

private theorem state338 :
    prefixPreimages [9,5,2,1,8,4] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state341 :
    prefixPreimages [9,5,2,1,8,4] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state342 :
    prefixPreimages [12,9,5,2,1,8,4] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,2,1,8,4] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state338,
    state341]

private theorem state345 :
    prefixPreimages [9,5,2,1,8,4] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state348 :
    prefixPreimages [9,5,2,1,8,4] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state349 :
    prefixPreimages [12,9,5,2,1,8,4] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,4] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state345,
    state348]

private theorem state350 :
    prefixPreimages [12,12,9,5,2,1,8,4] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,2,1,8,4] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state342,
    state349]

private theorem state351 :
    prefixPreimages [7,12,12,9,5,2,1,8,4] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,2,1,8,4] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state335,
    state350]

private theorem state352 :
    prefixPreimages [7,12,12,9,5,2,1,8,5] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state380 :
    prefixPreimages [9,5,2,1,8,5] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state405 :
    prefixPreimages [9,5,2,1,8,5] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state406 :
    prefixPreimages [12,9,5,2,1,8,5] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,5] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state380,
    state405]

private theorem state414 :
    prefixPreimages [9,5,2,1,8,5] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state421 :
    prefixPreimages [9,5,2,1,8,5] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state422 :
    prefixPreimages [12,9,5,2,1,8,5] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,2,1,8,5] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state414,
    state421]

private theorem state423 :
    prefixPreimages [12,12,9,5,2,1,8,5] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,2,1,8,5] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state406,
    state422]

private theorem state426 :
    prefixPreimages [9,5,2,1,8,5] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state429 :
    prefixPreimages [9,5,2,1,8,5] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state430 :
    prefixPreimages [12,9,5,2,1,8,5] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,2,1,8,5] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state426,
    state429]

private theorem state433 :
    prefixPreimages [9,5,2,1,8,5] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state436 :
    prefixPreimages [9,5,2,1,8,5] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state437 :
    prefixPreimages [12,9,5,2,1,8,5] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,2,1,8,5] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state433,
    state436]

private theorem state438 :
    prefixPreimages [12,12,9,5,2,1,8,5] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,2,1,8,5] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state430,
    state437]

private theorem state439 :
    prefixPreimages [7,12,12,9,5,2,1,8,5] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,2,1,8,5] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state423,
    state438]

private theorem state440 :
    prefixPreimages [7,12,12,9,5,6,11,7,11] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state481 :
    prefixPreimages [9,5,6,11,7,11] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state496 :
    prefixPreimages [9,5,6,11,7,11] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state497 :
    prefixPreimages [12,9,5,6,11,7,11] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,6,11,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state481,
    state496]

private theorem state504 :
    prefixPreimages [9,5,6,11,7,11] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state511 :
    prefixPreimages [9,5,6,11,7,11] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state512 :
    prefixPreimages [12,9,5,6,11,7,11] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,6,11,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state504,
    state511]

private theorem state513 :
    prefixPreimages [12,12,9,5,6,11,7,11] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,6,11,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state497,
    state512]

private theorem state516 :
    prefixPreimages [9,5,6,11,7,11] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state519 :
    prefixPreimages [9,5,6,11,7,11] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state520 :
    prefixPreimages [12,9,5,6,11,7,11] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,6,11,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state516,
    state519]

private theorem state523 :
    prefixPreimages [9,5,6,11,7,11] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state526 :
    prefixPreimages [9,5,6,11,7,11] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state527 :
    prefixPreimages [12,9,5,6,11,7,11] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,6,11,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state523,
    state526]

private theorem state528 :
    prefixPreimages [12,12,9,5,6,11,7,11] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,6,11,7,11] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state520,
    state527]

private theorem state529 :
    prefixPreimages [7,12,12,9,5,6,11,7,11] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,6,11,7,11] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state513,
    state528]

private theorem state530 :
    prefixPreimages [7,12,12,9,5,6,11,7,15] [7] 1 0 0 0 1=[] := by
  decide +kernel

private theorem state571 :
    prefixPreimages [9,5,6,11,7,15] [] 0 0 0 0 6=[] := by
  decide +kernel

private theorem state586 :
    prefixPreimages [9,5,6,11,7,15] [] 0 0 0 1 7=[] := by
  decide +kernel

private theorem state587 :
    prefixPreimages [12,9,5,6,11,7,15] [] 0 0 0 0 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+0)%10+6=12 then
          (prefixPreimages [9,5,6,11,7,15] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state571,
    state586]

private theorem state594 :
    prefixPreimages [9,5,6,11,7,15] [] 0 1 1 0 5=[] := by
  decide +kernel

private theorem state601 :
    prefixPreimages [9,5,6,11,7,15] [] 0 1 1 1 6=[] := by
  decide +kernel

private theorem state602 :
    prefixPreimages [12,9,5,6,11,7,15] [] 0 0 0 1 7=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+7=12 then
          (prefixPreimages [9,5,6,11,7,15] ([] : List Nat).tail
            ((a+0)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state594,
    state601]

private theorem state603 :
    prefixPreimages [12,12,9,5,6,11,7,15] [] 0 1 0 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [12,9,5,6,11,7,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state587,
    state602]

private theorem state606 :
    prefixPreimages [9,5,6,11,7,15] [] 1 0 0 0 6=[] := by
  decide +kernel

private theorem state609 :
    prefixPreimages [9,5,6,11,7,15] [] 1 0 0 1 7=[] := by
  decide +kernel

private theorem state610 :
    prefixPreimages [12,9,5,6,11,7,15] [] 0 1 1 0 5=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=0 ∧ (g+1)%10+5=12 then
          (prefixPreimages [9,5,6,11,7,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state606,
    state609]

private theorem state613 :
    prefixPreimages [9,5,6,11,7,15] [] 1 1 1 0 5=[] := by
  decide +kernel

private theorem state616 :
    prefixPreimages [9,5,6,11,7,15] [] 1 1 1 1 6=[] := by
  decide +kernel

private theorem state617 :
    prefixPreimages [12,9,5,6,11,7,15] [] 0 1 1 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=1 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [9,5,6,11,7,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state613,
    state616]

private theorem state618 :
    prefixPreimages [12,12,9,5,6,11,7,15] [] 0 1 0 1 6=[] := by
  change ((seedHeads []).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+0)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+1)%10+6=12 then
          (prefixPreimages [12,9,5,6,11,7,15] ([] : List Nat).tail
            ((a+0)/10) ((g+1)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state610,
    state617]

private theorem state619 :
    prefixPreimages [7,12,12,9,5,6,11,7,15] [7] 1 0 0 1 2=[] := by
  change ((seedHeads [7]).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        let g := (a+1)%10+(a+b)%10
        if (a+b)/10=0 ∧ (g+c)/10=1 ∧ (g+0)%10+2=7 then
          (prefixPreimages [12,12,9,5,6,11,7,15] ([7] : List Nat).tail
            ((a+1)/10) ((g+0)/10) b c ((g+c)%10)).map (a::·)
        else [])=[]
  simp only [seedHeads,
    digitChoices,
    List.flatMap_cons,
    List.flatMap_nil,
    List.map_cons,
    List.map_nil,
    Nat.reduceAdd,
    Nat.reduceDiv,
    Nat.reduceMod,
    Nat.reduceEqDiff, List.tail_nil, List.tail_cons,
    Nat.add_zero,
    Nat.zero_add,
    true_and,
    false_and,
    and_true,
    and_false,
    if_true,
    if_false,
    List.nil_append,
    List.cons_append,
    state603,
    state618]


private theorem empty0 :
    inv [7,12,12,9,5,2,1,3,15] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state0, state87, List.nil_append]

private theorem empty1 :
    inv [7,12,12,9,5,2,1,8,0] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state88, state175, List.nil_append]

private theorem empty2 :
    inv [7,12,12,9,5,2,1,8,1] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state176, state263, List.nil_append]

private theorem empty3 :
    inv [7,12,12,9,5,2,1,8,4] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state264, state351, List.nil_append]

private theorem empty4 :
    inv [7,12,12,9,5,2,1,8,5] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state352, state439, List.nil_append]

private theorem empty5 :
    inv [7,12,12,9,5,6,11,7,11] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state440, state529, List.nil_append]

private theorem empty6 :
    inv [7,12,12,9,5,6,11,7,15] [7] 1 0 1=[] := by
  simp only [inv, Nat.reduceAdd, state530, state619, List.nil_append]

theorem low_one_three_fifteen_empty :
    inv [7,12,12,9,5,2,1,3,15] [7] 1 0 1=[] := by
  exact empty0

theorem low_one_eight_empty (w : Nat) (hw : w=0 ∨ w=1 ∨ w=4 ∨ w=5) :
    inv [7,12,12,9,5,2,1,8,w] [7] 1 0 1=[] := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact empty1
  · exact empty2
  · exact empty3
  · exact empty4

theorem low_eleven_seven_empty (w : Nat) (hw : w=11 ∨ w=15) :
    inv [7,12,12,9,5,6,11,7,w] [7] 1 0 1=[] := by
  rcases hw with rfl | rfl
  · exact empty5
  · exact empty6

#print axioms state0
#print axioms state28
#print axioms state53
#print axioms state54
#print axioms state62
#print axioms state69
#print axioms state70
#print axioms state71
#print axioms state74
#print axioms state77
#print axioms state78
#print axioms state81
#print axioms state84
#print axioms state85
#print axioms state86
#print axioms state87
#print axioms state88
#print axioms state116
#print axioms state141
#print axioms state142
#print axioms state150
#print axioms state157
#print axioms state158
#print axioms state159
#print axioms state162
#print axioms state165
#print axioms state166
#print axioms state169
#print axioms state172
#print axioms state173
#print axioms state174
#print axioms state175
#print axioms state176
#print axioms state204
#print axioms state229
#print axioms state230
#print axioms state238
#print axioms state245
#print axioms state246
#print axioms state247
#print axioms state250
#print axioms state253
#print axioms state254
#print axioms state257
#print axioms state260
#print axioms state261
#print axioms state262
#print axioms state263
#print axioms state264
#print axioms state292
#print axioms state317
#print axioms state318
#print axioms state326
#print axioms state333
#print axioms state334
#print axioms state335
#print axioms state338
#print axioms state341
#print axioms state342
#print axioms state345
#print axioms state348
#print axioms state349
#print axioms state350
#print axioms state351
#print axioms state352
#print axioms state380
#print axioms state405
#print axioms state406
#print axioms state414
#print axioms state421
#print axioms state422
#print axioms state423
#print axioms state426
#print axioms state429
#print axioms state430
#print axioms state433
#print axioms state436
#print axioms state437
#print axioms state438
#print axioms state439
#print axioms state440
#print axioms state481
#print axioms state496
#print axioms state497
#print axioms state504
#print axioms state511
#print axioms state512
#print axioms state513
#print axioms state516
#print axioms state519
#print axioms state520
#print axioms state523
#print axioms state526
#print axioms state527
#print axioms state528
#print axioms state529
#print axioms state530
#print axioms state571
#print axioms state586
#print axioms state587
#print axioms state594
#print axioms state601
#print axioms state602
#print axioms state603
#print axioms state606
#print axioms state609
#print axioms state610
#print axioms state613
#print axioms state616
#print axioms state617
#print axioms state618
#print axioms state619
#print axioms empty0
#print axioms empty1
#print axioms empty2
#print axioms empty3
#print axioms empty4
#print axioms empty5
#print axioms empty6
#print axioms low_one_three_fifteen_empty
#print axioms low_one_eight_empty
#print axioms low_eleven_seven_empty
end UniformCapLeftTailDynamics.PhaseTwentyFourLowNinePrefixObstruction
