import P196.NeutralNineCap.EightBulkRawBatchD7A0
import P196.NeutralNineCap.EightBulkRawBatchD7A1
import P196.NeutralNineCap.EightBulkRawBatchD7A2
import P196.NeutralNineCap.EightBulkRawBatchD7A3

/-! Exact union of four independently checked saved raw-slot intervals.
The original1024-row monolithic attempt remains failed history. No literal
normalization checks or already accepted proof leaves are repeated here. -/
namespace NeutralNineCap.EightBulkRawBatchD7A

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkRawCachePilot

set_option autoImplicit false
set_option Elab.async false

def rows : List SavedCase :=
  EightBulkRawBatchD7A0.rows++EightBulkRawBatchD7A1.rows++
    EightBulkRawBatchD7A2.rows++EightBulkRawBatchD7A3.rows

theorem rows_count : rows.length=1024 := by
  simp only [rows,List.length_append,EightBulkRawBatchD7A0.rows_count,
    EightBulkRawBatchD7A1.rows_count,EightBulkRawBatchD7A2.rows_count,
    EightBulkRawBatchD7A3.rows_count]

theorem rows_slots : rows.map SavedCase.slot=List.range' 4 1024 := by
  simp only [rows,List.map_append,EightBulkRawBatchD7A0.rows_slots,
    EightBulkRawBatchD7A1.rows_slots,EightBulkRawBatchD7A2.rows_slots,
    EightBulkRawBatchD7A3.rows_slots,List.append_assoc]
  have h23 : List.range' 516 256++List.range' 772 256=List.range' 516 512 :=
    List.range'_append_1 (s:=516) (m:=256) (n:=256)
  have h123 : List.range' 260 256++List.range' 516 512=List.range' 260 768 :=
    List.range'_append_1 (s:=260) (m:=256) (n:=512)
  have h0123 : List.range' 4 256++List.range' 260 768=List.range' 4 1024 :=
    List.range'_append_1 (s:=4) (m:=256) (n:=768)
  rw [h23,h123,h0123]

theorem rows_exact (c : SavedCase) (hc : c∈rows) :
    prefixFrame (rightFrameAt c.t.val) (word c.t.val++c.cells) c.inlet=c.expected := by
  have h012_3 :
      c∈EightBulkRawBatchD7A0.rows++EightBulkRawBatchD7A1.rows++
        EightBulkRawBatchD7A2.rows ∨ c∈EightBulkRawBatchD7A3.rows :=
    List.mem_append.mp hc
  rcases h012_3 with h012|h3
  · have h01_2 :
        c∈EightBulkRawBatchD7A0.rows++EightBulkRawBatchD7A1.rows ∨
          c∈EightBulkRawBatchD7A2.rows := List.mem_append.mp h012
    rcases h01_2 with h01|h2
    · have h0_1 : c∈EightBulkRawBatchD7A0.rows ∨
          c∈EightBulkRawBatchD7A1.rows := List.mem_append.mp h01
      rcases h0_1 with h0|h1
      · exact EightBulkRawBatchD7A0.rows_exact c h0
      · exact EightBulkRawBatchD7A1.rows_exact c h1
    · exact EightBulkRawBatchD7A2.rows_exact c h2
  · exact EightBulkRawBatchD7A3.rows_exact c h3

#print axioms rows_count
#print axioms rows_slots
#print axioms rows_exact
end NeutralNineCap.EightBulkRawBatchD7A
