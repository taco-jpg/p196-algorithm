import P196.VerticalStack.PrebadgeFixedObservationPart06

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/- The finite checks below concern only the two displayed port words.
The numeric transition implementation is connected to the original
Transition/Terminal relation by the unchanged imported support proofs. -/

private def block_left_2_2_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_2_2_1 : List CausalView := [(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

private theorem block_left_2_2_0_checked :
    sameViews (runViews 2 block_left_2_2_0 prefixGroup_2_2) image_left_2_2_1 = true := by decide

#check block_left_2_2_0_checked

private def block_left_2_2_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_2_2_2 : List CausalView := [(.truncated [6,9]),(.truncated [6,10]),(.truncated [7,9]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4])]

private theorem block_left_2_2_1_checked :
    sameViews (runViews 2 block_left_2_2_1 image_left_2_2_1) image_left_2_2_2 = true := by decide

#check block_left_2_2_1_checked

private def block_left_2_2_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_2_2_3 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4])]

private theorem block_left_2_2_2_checked :
    sameViews (runViews 2 block_left_2_2_2 image_left_2_2_2) image_left_2_2_3 = true := by decide

#check block_left_2_2_2_checked

private def block_left_2_2_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_2_2_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_left_2_2_3_checked :
    sameViews (runViews 2 block_left_2_2_3 image_left_2_2_3) image_left_2_2_4 = true := by decide

#check block_left_2_2_3_checked

private def block_left_2_2_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_2_2_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_left_2_2_4_checked :
    sameViews (runViews 2 block_left_2_2_4 image_left_2_2_4) image_left_2_2_5 = true := by decide

#check block_left_2_2_4_checked

private def block_left_2_2_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_2_2_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_left_2_2_5_checked :
    sameViews (runViews 2 block_left_2_2_5 image_left_2_2_5) image_left_2_2_6 = true := by decide

#check block_left_2_2_5_checked

private def block_left_2_2_6 : List Nat := [11,3,11,2]

private theorem block_left_2_2_6_checked :
    sameViews (runViews 2 block_left_2_2_6 image_left_2_2_6) finalGroup_2_2 = true := by decide

#check block_left_2_2_6_checked

theorem suffix_left_2_2 :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 := by
  have h6 := (sameViews_exact _ _).mp block_left_2_2_6_checked
  have h5 := runViews_chain 2 block_left_2_2_5 [11,3,11,2]
    image_left_2_2_5 image_left_2_2_6 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_5_checked) h6
  have h4 := runViews_chain 2 block_left_2_2_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_4 image_left_2_2_5 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_4_checked) h5
  have h3 := runViews_chain 2 block_left_2_2_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_3 image_left_2_2_4 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_3_checked) h4
  have h2 := runViews_chain 2 block_left_2_2_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_2 image_left_2_2_3 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_2_checked) h3
  have h1 := runViews_chain 2 block_left_2_2_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_1 image_left_2_2_2 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_1_checked) h2
  have h0 := runViews_chain 2 block_left_2_2_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_2 image_left_2_2_1 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_0_checked) h1
  exact h0

#check suffix_left_2_2

private def block_right_2_2_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_2_2_1 : List CausalView := [(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8])]

private theorem block_right_2_2_0_checked :
    sameViews (runViews 2 block_right_2_2_0 prefixGroup_2_2) image_right_2_2_1 = true := by decide

#check block_right_2_2_0_checked

private def block_right_2_2_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_2_2_2 : List CausalView := [(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [4,9]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [10,9]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [12,9]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4])]

private theorem block_right_2_2_1_checked :
    sameViews (runViews 2 block_right_2_2_1 image_right_2_2_1) image_right_2_2_2 = true := by decide

#check block_right_2_2_1_checked

private def block_right_2_2_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_2_2_3 : List CausalView := [(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7])]

private theorem block_right_2_2_2_checked :
    sameViews (runViews 2 block_right_2_2_2 image_right_2_2_2) image_right_2_2_3 = true := by decide

#check block_right_2_2_2_checked

private def block_right_2_2_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_2_2_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_right_2_2_3_checked :
    sameViews (runViews 2 block_right_2_2_3 image_right_2_2_3) image_right_2_2_4 = true := by decide

#check block_right_2_2_3_checked

private def block_right_2_2_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_2_2_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_right_2_2_4_checked :
    sameViews (runViews 2 block_right_2_2_4 image_right_2_2_4) image_right_2_2_5 = true := by decide

#check block_right_2_2_4_checked

private def block_right_2_2_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_2_2_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_right_2_2_5_checked :
    sameViews (runViews 2 block_right_2_2_5 image_right_2_2_5) image_right_2_2_6 = true := by decide

#check block_right_2_2_5_checked

private def block_right_2_2_6 : List Nat := [11,3,11,2]

private theorem block_right_2_2_6_checked :
    sameViews (runViews 2 block_right_2_2_6 image_right_2_2_6) finalGroup_2_2 = true := by decide

#check block_right_2_2_6_checked

theorem suffix_right_2_2 :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 := by
  have h6 := (sameViews_exact _ _).mp block_right_2_2_6_checked
  have h5 := runViews_chain 2 block_right_2_2_5 [11,3,11,2]
    image_right_2_2_5 image_right_2_2_6 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_5_checked) h6
  have h4 := runViews_chain 2 block_right_2_2_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_4 image_right_2_2_5 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_4_checked) h5
  have h3 := runViews_chain 2 block_right_2_2_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_3 image_right_2_2_4 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_3_checked) h4
  have h2 := runViews_chain 2 block_right_2_2_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_2 image_right_2_2_3 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_2_checked) h3
  have h1 := runViews_chain 2 block_right_2_2_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_1 image_right_2_2_2 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_1_checked) h2
  have h0 := runViews_chain 2 block_right_2_2_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_2 image_right_2_2_1 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_0_checked) h1
  exact h0

#check suffix_right_2_2

private def block_left_2_3_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_2_3_1 : List CausalView := [(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

private theorem block_left_2_3_0_checked :
    sameViews (runViews 2 block_left_2_3_0 prefixGroup_2_3) image_left_2_3_1 = true := by decide

#check block_left_2_3_0_checked

private def block_left_2_3_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_2_3_2 : List CausalView := [(.truncated [6,9]),(.truncated [6,10]),(.truncated [7,9]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4])]

private theorem block_left_2_3_1_checked :
    sameViews (runViews 2 block_left_2_3_1 image_left_2_3_1) image_left_2_3_2 = true := by decide

#check block_left_2_3_1_checked

private def block_left_2_3_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_2_3_3 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4])]

private theorem block_left_2_3_2_checked :
    sameViews (runViews 2 block_left_2_3_2 image_left_2_3_2) image_left_2_3_3 = true := by decide

#check block_left_2_3_2_checked

private def block_left_2_3_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_2_3_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_left_2_3_3_checked :
    sameViews (runViews 2 block_left_2_3_3 image_left_2_3_3) image_left_2_3_4 = true := by decide

#check block_left_2_3_3_checked

private def block_left_2_3_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_2_3_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_left_2_3_4_checked :
    sameViews (runViews 2 block_left_2_3_4 image_left_2_3_4) image_left_2_3_5 = true := by decide

#check block_left_2_3_4_checked

private def block_left_2_3_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_2_3_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_left_2_3_5_checked :
    sameViews (runViews 2 block_left_2_3_5 image_left_2_3_5) image_left_2_3_6 = true := by decide

#check block_left_2_3_5_checked

private def block_left_2_3_6 : List Nat := [11,3,11,2]

private theorem block_left_2_3_6_checked :
    sameViews (runViews 2 block_left_2_3_6 image_left_2_3_6) finalGroup_2_3 = true := by decide

#check block_left_2_3_6_checked

theorem suffix_left_2_3 :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 := by
  have h6 := (sameViews_exact _ _).mp block_left_2_3_6_checked
  have h5 := runViews_chain 2 block_left_2_3_5 [11,3,11,2]
    image_left_2_3_5 image_left_2_3_6 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_5_checked) h6
  have h4 := runViews_chain 2 block_left_2_3_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_4 image_left_2_3_5 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_4_checked) h5
  have h3 := runViews_chain 2 block_left_2_3_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_3 image_left_2_3_4 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_3_checked) h4
  have h2 := runViews_chain 2 block_left_2_3_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_2 image_left_2_3_3 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_2_checked) h3
  have h1 := runViews_chain 2 block_left_2_3_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_1 image_left_2_3_2 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_1_checked) h2
  have h0 := runViews_chain 2 block_left_2_3_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_3 image_left_2_3_1 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_0_checked) h1
  exact h0

#check suffix_left_2_3

private def block_right_2_3_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_2_3_1 : List CausalView := [(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8])]

private theorem block_right_2_3_0_checked :
    sameViews (runViews 2 block_right_2_3_0 prefixGroup_2_3) image_right_2_3_1 = true := by decide

#check block_right_2_3_0_checked

private def block_right_2_3_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_2_3_2 : List CausalView := [(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [4,9]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [10,9]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [12,9]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4])]

private theorem block_right_2_3_1_checked :
    sameViews (runViews 2 block_right_2_3_1 image_right_2_3_1) image_right_2_3_2 = true := by decide

#check block_right_2_3_1_checked

private def block_right_2_3_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_2_3_3 : List CausalView := [(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7])]

private theorem block_right_2_3_2_checked :
    sameViews (runViews 2 block_right_2_3_2 image_right_2_3_2) image_right_2_3_3 = true := by decide

#check block_right_2_3_2_checked

private def block_right_2_3_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_2_3_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_right_2_3_3_checked :
    sameViews (runViews 2 block_right_2_3_3 image_right_2_3_3) image_right_2_3_4 = true := by decide

#check block_right_2_3_3_checked

private def block_right_2_3_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_2_3_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_right_2_3_4_checked :
    sameViews (runViews 2 block_right_2_3_4 image_right_2_3_4) image_right_2_3_5 = true := by decide

#check block_right_2_3_4_checked

private def block_right_2_3_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_2_3_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_right_2_3_5_checked :
    sameViews (runViews 2 block_right_2_3_5 image_right_2_3_5) image_right_2_3_6 = true := by decide

#check block_right_2_3_5_checked

private def block_right_2_3_6 : List Nat := [11,3,11,2]

private theorem block_right_2_3_6_checked :
    sameViews (runViews 2 block_right_2_3_6 image_right_2_3_6) finalGroup_2_3 = true := by decide

#check block_right_2_3_6_checked

theorem suffix_right_2_3 :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 := by
  have h6 := (sameViews_exact _ _).mp block_right_2_3_6_checked
  have h5 := runViews_chain 2 block_right_2_3_5 [11,3,11,2]
    image_right_2_3_5 image_right_2_3_6 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_5_checked) h6
  have h4 := runViews_chain 2 block_right_2_3_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_4 image_right_2_3_5 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_4_checked) h5
  have h3 := runViews_chain 2 block_right_2_3_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_3 image_right_2_3_4 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_3_checked) h4
  have h2 := runViews_chain 2 block_right_2_3_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_2 image_right_2_3_3 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_2_checked) h3
  have h1 := runViews_chain 2 block_right_2_3_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_1 image_right_2_3_2 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_1_checked) h2
  have h0 := runViews_chain 2 block_right_2_3_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_3 image_right_2_3_1 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_0_checked) h1
  exact h0

#check suffix_right_2_3

end Fusion196.VerticalStack.PrebadgeMacroCorrelation
