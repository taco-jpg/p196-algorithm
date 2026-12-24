import P196.UniformCapLeftTailCompleteness.SupportBlocks.B00
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B01
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B02
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B03
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B04
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B05
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B06
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B07
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B08
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B09
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B10
import P196.UniformCapLeftTailCompleteness.SupportBlocks.B11

/-! The twelve disjoint nineteen-phase certificates cover exactly 0..227. -/
namespace UniformCapLeftTailCompleteness
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem all_checked (r : Fin 2) (t : Fin 228) :
    allCheck r.val t.val = true := by
  have ht : t.val < 228 := t.isLt
  by_cases h0 : t.val < 19
  · have hk : t.val - 0 < 19 := by omega
    have he : 19 * 0 + (t.val - 0) = t.val := by omega
    have hc := support_block00_checked r ⟨t.val - 0, hk⟩
    simpa only [he] using hc
  by_cases h1 : t.val < 38
  · have hk : t.val - 19 < 19 := by omega
    have he : 19 * 1 + (t.val - 19) = t.val := by omega
    have hc := support_block01_checked r ⟨t.val - 19, hk⟩
    simpa only [he] using hc
  by_cases h2 : t.val < 57
  · have hk : t.val - 38 < 19 := by omega
    have he : 19 * 2 + (t.val - 38) = t.val := by omega
    have hc := support_block02_checked r ⟨t.val - 38, hk⟩
    simpa only [he] using hc
  by_cases h3 : t.val < 76
  · have hk : t.val - 57 < 19 := by omega
    have he : 19 * 3 + (t.val - 57) = t.val := by omega
    have hc := support_block03_checked r ⟨t.val - 57, hk⟩
    simpa only [he] using hc
  by_cases h4 : t.val < 95
  · have hk : t.val - 76 < 19 := by omega
    have he : 19 * 4 + (t.val - 76) = t.val := by omega
    have hc := support_block04_checked r ⟨t.val - 76, hk⟩
    simpa only [he] using hc
  by_cases h5 : t.val < 114
  · have hk : t.val - 95 < 19 := by omega
    have he : 19 * 5 + (t.val - 95) = t.val := by omega
    have hc := support_block05_checked r ⟨t.val - 95, hk⟩
    simpa only [he] using hc
  by_cases h6 : t.val < 133
  · have hk : t.val - 114 < 19 := by omega
    have he : 19 * 6 + (t.val - 114) = t.val := by omega
    have hc := support_block06_checked r ⟨t.val - 114, hk⟩
    simpa only [he] using hc
  by_cases h7 : t.val < 152
  · have hk : t.val - 133 < 19 := by omega
    have he : 19 * 7 + (t.val - 133) = t.val := by omega
    have hc := support_block07_checked r ⟨t.val - 133, hk⟩
    simpa only [he] using hc
  by_cases h8 : t.val < 171
  · have hk : t.val - 152 < 19 := by omega
    have he : 19 * 8 + (t.val - 152) = t.val := by omega
    have hc := support_block08_checked r ⟨t.val - 152, hk⟩
    simpa only [he] using hc
  by_cases h9 : t.val < 190
  · have hk : t.val - 171 < 19 := by omega
    have he : 19 * 9 + (t.val - 171) = t.val := by omega
    have hc := support_block09_checked r ⟨t.val - 171, hk⟩
    simpa only [he] using hc
  by_cases h10 : t.val < 209
  · have hk : t.val - 190 < 19 := by omega
    have he : 19 * 10 + (t.val - 190) = t.val := by omega
    have hc := support_block10_checked r ⟨t.val - 190, hk⟩
    simpa only [he] using hc
  have hk : t.val - 209 < 19 := by omega
  have he : 19 * 11 + (t.val - 209) = t.val := by omega
  have hc := support_block11_checked r ⟨t.val - 209, hk⟩
  simpa only [he] using hc

#print axioms all_checked
end UniformCapLeftTailCompleteness
