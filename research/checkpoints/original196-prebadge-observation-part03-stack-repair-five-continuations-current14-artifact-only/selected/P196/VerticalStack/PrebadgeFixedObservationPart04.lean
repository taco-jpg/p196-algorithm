import P196.VerticalStack.PrebadgeFixedObservationPart03

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/- The finite checks below concern only the two displayed port words.
The numeric transition implementation is connected to the original
Transition/Terminal relation by the unchanged imported support proofs. -/

private def block_left_0_0_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_0_0_1 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_0_checked :
    sameViews (runViews 0 block_left_0_0_0 prefixGroup_0_0) image_left_0_0_1 = true := by decide

#check block_left_0_0_0_checked

private def block_left_0_0_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_0_0_2 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_1_checked :
    sameViews (runViews 0 block_left_0_0_1 image_left_0_0_1) image_left_0_0_2 = true := by decide

#check block_left_0_0_1_checked

private def block_left_0_0_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_0_0_3 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_2_checked :
    sameViews (runViews 0 block_left_0_0_2 image_left_0_0_2) image_left_0_0_3 = true := by decide

#check block_left_0_0_2_checked

private def block_left_0_0_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_0_0_4 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_3_checked :
    sameViews (runViews 0 block_left_0_0_3 image_left_0_0_3) image_left_0_0_4 = true := by decide

#check block_left_0_0_3_checked

private def block_left_0_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_0_0_5 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_4_checked :
    sameViews (runViews 0 block_left_0_0_4 image_left_0_0_4) image_left_0_0_5 = true := by decide

#check block_left_0_0_4_checked

private def block_left_0_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_0_0_6 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_5_checked :
    sameViews (runViews 0 block_left_0_0_5 image_left_0_0_5) image_left_0_0_6 = true := by decide

#check block_left_0_0_5_checked

private def block_left_0_0_6 : List Nat := [11,3,11,2]

private theorem block_left_0_0_6_checked :
    sameViews (runViews 0 block_left_0_0_6 image_left_0_0_6) finalGroup_0_0 = true := by decide

#check block_left_0_0_6_checked

theorem suffix_left_0_0 :
    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 := by
  have h6 := (sameViews_exact _ _).mp block_left_0_0_6_checked
  have h5 := runViews_chain 0 block_left_0_0_5 [11,3,11,2]
    image_left_0_0_5 image_left_0_0_6 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_5_checked) h6
  have h4 := runViews_chain 0 block_left_0_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_4 image_left_0_0_5 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_4_checked) h5
  have h3 := runViews_chain 0 block_left_0_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_3 image_left_0_0_4 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_3_checked) h4
  have h2 := runViews_chain 0 block_left_0_0_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_2 image_left_0_0_3 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_2_checked) h3
  have h1 := runViews_chain 0 block_left_0_0_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_1 image_left_0_0_2 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_1_checked) h2
  have h0 := runViews_chain 0 block_left_0_0_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_0 image_left_0_0_1 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_0_checked) h1
  exact h0

#check suffix_left_0_0

private def block_right_0_0_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_0_0_1 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_0_checked :
    sameViews (runViews 0 block_right_0_0_0 prefixGroup_0_0) image_right_0_0_1 = true := by decide

#check block_right_0_0_0_checked

private def block_right_0_0_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_0_0_2 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_1_checked :
    sameViews (runViews 0 block_right_0_0_1 image_right_0_0_1) image_right_0_0_2 = true := by decide

#check block_right_0_0_1_checked

private def block_right_0_0_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_0_0_3 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_2_checked :
    sameViews (runViews 0 block_right_0_0_2 image_right_0_0_2) image_right_0_0_3 = true := by decide

#check block_right_0_0_2_checked

private def block_right_0_0_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_0_0_4 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_3_checked :
    sameViews (runViews 0 block_right_0_0_3 image_right_0_0_3) image_right_0_0_4 = true := by decide

#check block_right_0_0_3_checked

private def block_right_0_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_0_0_5 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_4_checked :
    sameViews (runViews 0 block_right_0_0_4 image_right_0_0_4) image_right_0_0_5 = true := by decide

#check block_right_0_0_4_checked

private def block_right_0_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_0_0_6 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_5_checked :
    sameViews (runViews 0 block_right_0_0_5 image_right_0_0_5) image_right_0_0_6 = true := by decide

#check block_right_0_0_5_checked

private def block_right_0_0_6 : List Nat := [11,3,11,2]

private theorem block_right_0_0_6_checked :
    sameViews (runViews 0 block_right_0_0_6 image_right_0_0_6) finalGroup_0_0 = true := by decide

#check block_right_0_0_6_checked

theorem suffix_right_0_0 :
    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 := by
  have h6 := (sameViews_exact _ _).mp block_right_0_0_6_checked
  have h5 := runViews_chain 0 block_right_0_0_5 [11,3,11,2]
    image_right_0_0_5 image_right_0_0_6 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_5_checked) h6
  have h4 := runViews_chain 0 block_right_0_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_4 image_right_0_0_5 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_4_checked) h5
  have h3 := runViews_chain 0 block_right_0_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_3 image_right_0_0_4 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_3_checked) h4
  have h2 := runViews_chain 0 block_right_0_0_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_2 image_right_0_0_3 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_2_checked) h3
  have h1 := runViews_chain 0 block_right_0_0_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_1 image_right_0_0_2 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_1_checked) h2
  have h0 := runViews_chain 0 block_right_0_0_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_0 image_right_0_0_1 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_0_checked) h1
  exact h0

#check suffix_right_0_0

private def block_left_0_1_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_0_1_1 : List CausalView := []

private theorem block_left_0_1_0_checked :
    sameViews (runViews 0 block_left_0_1_0 prefixGroup_0_1) image_left_0_1_1 = true := by decide

#check block_left_0_1_0_checked

private def block_left_0_1_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_0_1_2 : List CausalView := []

private theorem block_left_0_1_1_checked :
    sameViews (runViews 0 block_left_0_1_1 image_left_0_1_1) image_left_0_1_2 = true := by decide

#check block_left_0_1_1_checked

private def block_left_0_1_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_0_1_3 : List CausalView := []

private theorem block_left_0_1_2_checked :
    sameViews (runViews 0 block_left_0_1_2 image_left_0_1_2) image_left_0_1_3 = true := by decide

#check block_left_0_1_2_checked

private def block_left_0_1_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_0_1_4 : List CausalView := []

private theorem block_left_0_1_3_checked :
    sameViews (runViews 0 block_left_0_1_3 image_left_0_1_3) image_left_0_1_4 = true := by decide

#check block_left_0_1_3_checked

private def block_left_0_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_0_1_5 : List CausalView := []

private theorem block_left_0_1_4_checked :
    sameViews (runViews 0 block_left_0_1_4 image_left_0_1_4) image_left_0_1_5 = true := by decide

#check block_left_0_1_4_checked

private def block_left_0_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_0_1_6 : List CausalView := []

private theorem block_left_0_1_5_checked :
    sameViews (runViews 0 block_left_0_1_5 image_left_0_1_5) image_left_0_1_6 = true := by decide

#check block_left_0_1_5_checked

private def block_left_0_1_6 : List Nat := [11,3,11,2]

private theorem block_left_0_1_6_checked :
    sameViews (runViews 0 block_left_0_1_6 image_left_0_1_6) finalGroup_0_1 = true := by decide

#check block_left_0_1_6_checked

theorem suffix_left_0_1 :
    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 := by
  have h6 := (sameViews_exact _ _).mp block_left_0_1_6_checked
  have h5 := runViews_chain 0 block_left_0_1_5 [11,3,11,2]
    image_left_0_1_5 image_left_0_1_6 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_5_checked) h6
  have h4 := runViews_chain 0 block_left_0_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_4 image_left_0_1_5 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_4_checked) h5
  have h3 := runViews_chain 0 block_left_0_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_3 image_left_0_1_4 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_3_checked) h4
  have h2 := runViews_chain 0 block_left_0_1_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_2 image_left_0_1_3 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_2_checked) h3
  have h1 := runViews_chain 0 block_left_0_1_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_1 image_left_0_1_2 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_1_checked) h2
  have h0 := runViews_chain 0 block_left_0_1_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_1 image_left_0_1_1 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_0_checked) h1
  exact h0

#check suffix_left_0_1

private def block_right_0_1_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_0_1_1 : List CausalView := []

private theorem block_right_0_1_0_checked :
    sameViews (runViews 0 block_right_0_1_0 prefixGroup_0_1) image_right_0_1_1 = true := by decide

#check block_right_0_1_0_checked

private def block_right_0_1_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_0_1_2 : List CausalView := []

private theorem block_right_0_1_1_checked :
    sameViews (runViews 0 block_right_0_1_1 image_right_0_1_1) image_right_0_1_2 = true := by decide

#check block_right_0_1_1_checked

private def block_right_0_1_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_0_1_3 : List CausalView := []

private theorem block_right_0_1_2_checked :
    sameViews (runViews 0 block_right_0_1_2 image_right_0_1_2) image_right_0_1_3 = true := by decide

#check block_right_0_1_2_checked

private def block_right_0_1_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_0_1_4 : List CausalView := []

private theorem block_right_0_1_3_checked :
    sameViews (runViews 0 block_right_0_1_3 image_right_0_1_3) image_right_0_1_4 = true := by decide

#check block_right_0_1_3_checked

private def block_right_0_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_0_1_5 : List CausalView := []

private theorem block_right_0_1_4_checked :
    sameViews (runViews 0 block_right_0_1_4 image_right_0_1_4) image_right_0_1_5 = true := by decide

#check block_right_0_1_4_checked

private def block_right_0_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_0_1_6 : List CausalView := []

private theorem block_right_0_1_5_checked :
    sameViews (runViews 0 block_right_0_1_5 image_right_0_1_5) image_right_0_1_6 = true := by decide

#check block_right_0_1_5_checked

private def block_right_0_1_6 : List Nat := [11,3,11,2]

private theorem block_right_0_1_6_checked :
    sameViews (runViews 0 block_right_0_1_6 image_right_0_1_6) finalGroup_0_1 = true := by decide

#check block_right_0_1_6_checked

theorem suffix_right_0_1 :
    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 := by
  have h6 := (sameViews_exact _ _).mp block_right_0_1_6_checked
  have h5 := runViews_chain 0 block_right_0_1_5 [11,3,11,2]
    image_right_0_1_5 image_right_0_1_6 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_5_checked) h6
  have h4 := runViews_chain 0 block_right_0_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_4 image_right_0_1_5 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_4_checked) h5
  have h3 := runViews_chain 0 block_right_0_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_3 image_right_0_1_4 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_3_checked) h4
  have h2 := runViews_chain 0 block_right_0_1_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_2 image_right_0_1_3 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_2_checked) h3
  have h1 := runViews_chain 0 block_right_0_1_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_1 image_right_0_1_2 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_1_checked) h2
  have h0 := runViews_chain 0 block_right_0_1_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_1 image_right_0_1_1 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_0_checked) h1
  exact h0

#check suffix_right_0_1

end Fusion196.VerticalStack.PrebadgeMacroCorrelation
