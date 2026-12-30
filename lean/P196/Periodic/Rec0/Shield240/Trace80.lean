import P196.Periodic.Rec0.Shield240.TraceBlock00
import P196.Periodic.Rec0.Shield240.TraceBlock01
import P196.Periodic.Rec0.Shield240.TraceBlock02
import P196.Periodic.Rec0.Shield240.TraceBlock03
import P196.Periodic.Rec0.Shield240.TraceBlock04
import P196.Periodic.Rec0.Shield240.TraceBlock05
import P196.Periodic.Rec0.Shield240.TraceBlock06
import P196.Periodic.Rec0.Shield240.TraceBlock07
import P196.Periodic.Rec0.Shield240.TraceBlock08
import P196.Periodic.Rec0.Shield240.TraceBlock09

namespace P8SharpShield240
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

private theorem guard80 :
    (cap (phaseIter 0 80) ++ tile (phaseIter 0 80)).IsPrefix (row 80) := by
  decide +kernel

theorem trace_edges : ∀ n : Fin 80,
    P8SharpShield.PrefixStep
      (row ⟨n.val, by omega⟩) (row ⟨n.val + 1, by omega⟩) := by
  intro n
  by_cases h0 : n.val < 8
  · have he : 0 + (n.val - 0) = n.val := by omega
    simpa only [he] using edges00 ⟨n.val - 0, by omega⟩
  by_cases h1 : n.val < 16
  · have he : 8 + (n.val - 8) = n.val := by omega
    simpa only [he] using edges01 ⟨n.val - 8, by omega⟩
  by_cases h2 : n.val < 24
  · have he : 16 + (n.val - 16) = n.val := by omega
    simpa only [he] using edges02 ⟨n.val - 16, by omega⟩
  by_cases h3 : n.val < 32
  · have he : 24 + (n.val - 24) = n.val := by omega
    simpa only [he] using edges03 ⟨n.val - 24, by omega⟩
  by_cases h4 : n.val < 40
  · have he : 32 + (n.val - 32) = n.val := by omega
    simpa only [he] using edges04 ⟨n.val - 32, by omega⟩
  by_cases h5 : n.val < 48
  · have he : 40 + (n.val - 40) = n.val := by omega
    simpa only [he] using edges05 ⟨n.val - 40, by omega⟩
  by_cases h6 : n.val < 56
  · have he : 48 + (n.val - 48) = n.val := by omega
    simpa only [he] using edges06 ⟨n.val - 48, by omega⟩
  by_cases h7 : n.val < 64
  · have he : 56 + (n.val - 56) = n.val := by omega
    simpa only [he] using edges07 ⟨n.val - 56, by omega⟩
  by_cases h8 : n.val < 72
  · have he : 64 + (n.val - 64) = n.val := by omega
    simpa only [he] using edges08 ⟨n.val - 64, by omega⟩
  have he : 72 + (n.val - 72) = n.val := by omega
  simpa only [he] using edges09 ⟨n.val - 72, by omega⟩

theorem trace_guards : ∀ n : Fin 81,
    (cap (phaseIter 0 n.val) ++ tile (phaseIter 0 n.val)).IsPrefix
      (row n) := by
  intro n
  by_cases h0 : n.val < 8
  · have he : 0 + (n.val - 0) = n.val := by omega
    simpa only [he] using guards00 ⟨n.val - 0, by omega⟩
  by_cases h1 : n.val < 16
  · have he : 8 + (n.val - 8) = n.val := by omega
    simpa only [he] using guards01 ⟨n.val - 8, by omega⟩
  by_cases h2 : n.val < 24
  · have he : 16 + (n.val - 16) = n.val := by omega
    simpa only [he] using guards02 ⟨n.val - 16, by omega⟩
  by_cases h3 : n.val < 32
  · have he : 24 + (n.val - 24) = n.val := by omega
    simpa only [he] using guards03 ⟨n.val - 24, by omega⟩
  by_cases h4 : n.val < 40
  · have he : 32 + (n.val - 32) = n.val := by omega
    simpa only [he] using guards04 ⟨n.val - 32, by omega⟩
  by_cases h5 : n.val < 48
  · have he : 40 + (n.val - 40) = n.val := by omega
    simpa only [he] using guards05 ⟨n.val - 40, by omega⟩
  by_cases h6 : n.val < 56
  · have he : 48 + (n.val - 48) = n.val := by omega
    simpa only [he] using guards06 ⟨n.val - 48, by omega⟩
  by_cases h7 : n.val < 64
  · have he : 56 + (n.val - 56) = n.val := by omega
    simpa only [he] using guards07 ⟨n.val - 56, by omega⟩
  by_cases h8 : n.val < 72
  · have he : 64 + (n.val - 64) = n.val := by omega
    simpa only [he] using guards08 ⟨n.val - 64, by omega⟩
  by_cases h9 : n.val < 80
  · have he : 72 + (n.val - 72) = n.val := by omega
    simpa only [he] using guards09 ⟨n.val - 72, by omega⟩
  have he : n = 80 := Fin.ext (by omega)
  subst n
  exact guard80

end P8SharpShield240
