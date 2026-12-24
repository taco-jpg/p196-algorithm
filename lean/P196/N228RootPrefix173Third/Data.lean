import P196.N228RootPrefix173Third.Rows00
import P196.N228RootPrefix173Third.Rows01
import P196.N228RootPrefix173Third.Rows02
import P196.N228RootPrefix173Third.Rows03
import P196.N228RootPrefix173Third.Rows04
import P196.N228RootPrefix173Third.Rows05
import P196.N228RootPrefix173Third.Rows06
import P196.N228RootPrefix173Third.Rows07
import P196.N228RootPrefix173Third.Rows08
import P196.N228RootPrefix173Third.Rows09
import P196.N228RootPrefix173Third.Rows10
import P196.N228RootPrefix173Third.Rows11
import P196.N228RootPrefix173Third.Rows12
import P196.N228RootPrefix173Third.Rows13
import P196.N228RootPrefix173Third.Rows14
import P196.N228RootPrefix173Third.Rows15
import P196.N228RootPrefix173Third.Rows16
import P196.N228RootPrefix173Third.Rows17
import P196.N228RootPrefix173Third.Rows18

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem third_pair_checked : ∀ c d : Fin 19,
    c.val ∈ rejectedThirds → (c.val,d.val) ∈ rejectedPairs := by
  intro c d
  have hbound := c.isLt
  have hcases : c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 ∨ c.val=16 ∨ c.val=17 ∨ c.val=18 := by omega
  rcases hcases with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · simpa only [hcase] using (third_pair_checked_row00 d)
  · simpa only [hcase] using (third_pair_checked_row01 d)
  · simpa only [hcase] using (third_pair_checked_row02 d)
  · simpa only [hcase] using (third_pair_checked_row03 d)
  · simpa only [hcase] using (third_pair_checked_row04 d)
  · simpa only [hcase] using (third_pair_checked_row05 d)
  · simpa only [hcase] using (third_pair_checked_row06 d)
  · simpa only [hcase] using (third_pair_checked_row07 d)
  · simpa only [hcase] using (third_pair_checked_row08 d)
  · simpa only [hcase] using (third_pair_checked_row09 d)
  · simpa only [hcase] using (third_pair_checked_row10 d)
  · simpa only [hcase] using (third_pair_checked_row11 d)
  · simpa only [hcase] using (third_pair_checked_row12 d)
  · simpa only [hcase] using (third_pair_checked_row13 d)
  · simpa only [hcase] using (third_pair_checked_row14 d)
  · simpa only [hcase] using (third_pair_checked_row15 d)
  · simpa only [hcase] using (third_pair_checked_row16 d)
  · simpa only [hcase] using (third_pair_checked_row17 d)
  · simpa only [hcase] using (third_pair_checked_row18 d)

theorem pair_partition_checked : ∀ c d : Fin 19,
    c.val ≠ 0 → (c.val,d.val) ∉ allowedPairs →
    (c.val,d.val) ∈ rejectedPairs := by
  intro c d
  have hbound := c.isLt
  have hcases : c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 ∨ c.val=6 ∨ c.val=7 ∨ c.val=8 ∨ c.val=9 ∨ c.val=10 ∨ c.val=11 ∨ c.val=12 ∨ c.val=13 ∨ c.val=14 ∨ c.val=15 ∨ c.val=16 ∨ c.val=17 ∨ c.val=18 := by omega
  rcases hcases with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · simpa only [hcase] using (pair_partition_checked_row00 d)
  · simpa only [hcase] using (pair_partition_checked_row01 d)
  · simpa only [hcase] using (pair_partition_checked_row02 d)
  · simpa only [hcase] using (pair_partition_checked_row03 d)
  · simpa only [hcase] using (pair_partition_checked_row04 d)
  · simpa only [hcase] using (pair_partition_checked_row05 d)
  · simpa only [hcase] using (pair_partition_checked_row06 d)
  · simpa only [hcase] using (pair_partition_checked_row07 d)
  · simpa only [hcase] using (pair_partition_checked_row08 d)
  · simpa only [hcase] using (pair_partition_checked_row09 d)
  · simpa only [hcase] using (pair_partition_checked_row10 d)
  · simpa only [hcase] using (pair_partition_checked_row11 d)
  · simpa only [hcase] using (pair_partition_checked_row12 d)
  · simpa only [hcase] using (pair_partition_checked_row13 d)
  · simpa only [hcase] using (pair_partition_checked_row14 d)
  · simpa only [hcase] using (pair_partition_checked_row15 d)
  · simpa only [hcase] using (pair_partition_checked_row16 d)
  · simpa only [hcase] using (pair_partition_checked_row17 d)
  · simpa only [hcase] using (pair_partition_checked_row18 d)

#print axioms third_pair_checked
#print axioms pair_partition_checked
end N228RootPrefix173Third
