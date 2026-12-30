import P196.Boundaries.Seam76.ArbitraryWidthCharge.Frame00
import P196.Boundaries.Seam76.ArbitraryWidthCharge.Frame19
import P196.Boundaries.Seam76.ArbitraryWidthCharge.Frame38
import P196.Boundaries.Seam76.ArbitraryWidthCharge.Frame57

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem all_table_fields (t : Fin 76) : TableFields t := by
  have ht := t.isLt
  by_cases h0 : t.val<19
  · have hh := fields_00 ⟨t.val,h0⟩
    simpa using hh
  by_cases h1 : t.val<38
  · have hh := fields_19 ⟨t.val-19,by omega⟩
    have he : t.val-19+19=t.val := by omega
    simpa only [he] using hh
  by_cases h2 : t.val<57
  · have hh := fields_38 ⟨t.val-38,by omega⟩
    have he : t.val-38+38=t.val := by omega
    simpa only [he] using hh
  · have hh := fields_57 ⟨t.val-57,by omega⟩
    have he : t.val-57+57=t.val := by omega
    simpa only [he] using hh

theorem offset_reduce (f : LiteralFrame) (n l h : Nat) :
    offset f n l h=offset f (n%2) l h := by
  have he : paritySign n=paritySign (n%2) := by
    simp only [paritySign_mod,Nat.mod_mod]
  unfold offset
  rw [he]

/-- Original-equivalent charge transport with arbitrary source width. -/
theorem table_charge (t : Fin 76) (Q Z : List Nat)
    (h : Accept (tableFrame t) Q Z) :
    alternatingSum Z%11 =
      (coefficient t*alternatingSum Q+frameOffset t Q.length)%11 := by
  let f := tableFrame t
  let l := exitCarry Q f.lowIn
  let r := exitCarry Q.reverse f.highIn
  have hf := all_table_fields t
  have hl : l≤1 := exit_bound Q f.lowIn hf.1 h.1
  have hr : r≤1 := exit_bound Q.reverse f.highIn hf.2.1
    (by simpa [bounded] using h.1)
  have hp := hf.2.2 ⟨Q.length%2,Nat.mod_lt _ (by decide)⟩ ⟨l,by omega⟩ ⟨r,by omega⟩
  have hgL : lowGuard f l=true := h.2.2.2
  have hgH : highGuard f r=true := h.2.1
  have hk := hp.2 hgL hgH
  have hc := frame_charge f Q Z h hp.1
  change alternatingSum Z%11=(slope f r*alternatingSum Q+offset f Q.length l r)%11 at hc
  rw [offset_reduce, hk.1, hk.2] at hc
  simpa only [frameOffset,Nat.mod_mod] using hc



end N76LiteralBridge.AlternatingCharge
