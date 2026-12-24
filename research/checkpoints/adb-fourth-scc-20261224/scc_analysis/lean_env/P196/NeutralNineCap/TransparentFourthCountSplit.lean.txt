import P196.NeutralNineCap.TransparentFourthCountRow00
import P196.NeutralNineCap.TransparentFourthCountRow01
import P196.NeutralNineCap.TransparentFourthCountRow02
import P196.NeutralNineCap.TransparentFourthCountRow03
import P196.NeutralNineCap.TransparentFourthCountRow04
import P196.NeutralNineCap.TransparentFourthCountRow05
import P196.NeutralNineCap.TransparentFourthCountRow06
import P196.NeutralNineCap.TransparentFourthCountRow07
import P196.NeutralNineCap.TransparentFourthCountRow08
import P196.NeutralNineCap.TransparentFourthCountRow09
import P196.NeutralNineCap.TransparentFourthCountRow10
import P196.NeutralNineCap.TransparentFourthCountRow11
import P196.NeutralNineCap.TransparentFourthCountRow12
import P196.NeutralNineCap.TransparentFourthCountRow13
import P196.NeutralNineCap.TransparentFourthCountRow14
import P196.NeutralNineCap.TransparentFourthCountRow15
import P196.NeutralNineCap.TransparentFourthCountRow16
import P196.NeutralNineCap.TransparentFourthCountRow17
import P196.NeutralNineCap.TransparentFourthCountRow18
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem fourth_counts : (List.range 19 |>.map countRow).sum = 1005 := by
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18] <;> decide
#print axioms fourth_counts
end NeutralNineCap.TransparentFourthCountSplit
