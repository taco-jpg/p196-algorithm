import P196.FixedTraceK4Cut.Check00Row00
import P196.FixedTraceK4Cut.Check00Row01
import P196.FixedTraceK4Cut.Check00Row02
import P196.FixedTraceK4Cut.Check00Row03
import P196.FixedTraceK4Cut.Check00Row04
import P196.FixedTraceK4Cut.Check00Row05
import P196.FixedTraceK4Cut.Check00Row06
import P196.FixedTraceK4Cut.Check00Row07
import P196.FixedTraceK4Cut.Check00Row08
import P196.FixedTraceK4Cut.Check00Row09
import P196.FixedTraceK4Cut.Check00Row10
import P196.FixedTraceK4Cut.Check00Row11
import P196.FixedTraceK4Cut.Check00Row12
import P196.FixedTraceK4Cut.Check00Row13
import P196.FixedTraceK4Cut.Check00Row14
import P196.FixedTraceK4Cut.Check00Row15
import P196.FixedTraceK4Cut.Check00Row16
import P196.FixedTraceK4Cut.Check00Row17
import P196.FixedTraceK4Cut.Check00Row18

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem rows_checked (row : Fin 19) : rowB 0 row.val=true := by
  have hr := row.isLt
  have h : row.val=0 ∨ row.val=1 ∨ row.val=2 ∨ row.val=3 ∨ row.val=4 ∨ row.val=5 ∨ row.val=6 ∨ row.val=7 ∨ row.val=8 ∨ row.val=9 ∨ row.val=10 ∨ row.val=11 ∨ row.val=12 ∨ row.val=13 ∨ row.val=14 ∨ row.val=15 ∨ row.val=16 ∨ row.val=17 ∨ row.val=18 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using checked_00_row_00
  · simpa only [h] using checked_00_row_01
  · simpa only [h] using checked_00_row_02
  · simpa only [h] using checked_00_row_03
  · simpa only [h] using checked_00_row_04
  · simpa only [h] using checked_00_row_05
  · simpa only [h] using checked_00_row_06
  · simpa only [h] using checked_00_row_07
  · simpa only [h] using checked_00_row_08
  · simpa only [h] using checked_00_row_09
  · simpa only [h] using checked_00_row_10
  · simpa only [h] using checked_00_row_11
  · simpa only [h] using checked_00_row_12
  · simpa only [h] using checked_00_row_13
  · simpa only [h] using checked_00_row_14
  · simpa only [h] using checked_00_row_15
  · simpa only [h] using checked_00_row_16
  · simpa only [h] using checked_00_row_17
  · simpa only [h] using checked_00_row_18

theorem checked_00 : stageB parameters masks 0=true :=
  rowsB_sound 0 rows_checked

#print axioms checked_00
end N76FixedTraceK4Cut
