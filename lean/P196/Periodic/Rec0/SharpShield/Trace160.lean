import P196.Periodic.Rec0.SharpShield.TraceBlock00
import P196.Periodic.Rec0.SharpShield.TraceBlock01
import P196.Periodic.Rec0.SharpShield.TraceBlock02
import P196.Periodic.Rec0.SharpShield.TraceBlock03
import P196.Periodic.Rec0.SharpShield.TraceBlock04
import P196.Periodic.Rec0.SharpShield.TraceBlock05
import P196.Periodic.Rec0.SharpShield.TraceBlock06
import P196.Periodic.Rec0.SharpShield.TraceBlock07
import P196.Periodic.Rec0.SharpShield.TraceBlock08
import P196.Periodic.Rec0.SharpShield.TraceBlock09
import P196.Periodic.Rec0.SharpShield.TraceBlock10
import P196.Periodic.Rec0.SharpShield.TraceBlock11
import P196.Periodic.Rec0.SharpShield.TraceBlock12
import P196.Periodic.Rec0.SharpShield.TraceBlock13
import P196.Periodic.Rec0.SharpShield.TraceBlock14
import P196.Periodic.Rec0.SharpShield.TraceBlock15
import P196.Periodic.Rec0.SharpShield.TraceBlock16
import P196.Periodic.Rec0.SharpShield.TraceBlock17
import P196.Periodic.Rec0.SharpShield.TraceBlock18
import P196.Periodic.Rec0.SharpShield.TraceBlock19

/-! The exact 160-step, eight-tile reference shield. The finite certificates are
checked in small modules and assembled here without recomputing the full trace. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

private theorem guard160 :
    (cap (phaseIter 0 160) ++ tile (phaseIter 0 160)).IsPrefix (row 160) := by
  decide +kernel

private theorem bound160 : ∀ v ∈ row 160, v ≤ 18 := by decide +kernel

theorem trace_edges : ∀ n : Fin 160,
    PrefixStep (row ⟨n.val, by omega⟩) (row ⟨n.val + 1, by omega⟩) := by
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
  by_cases h9 : n.val < 80
  · have he : 72 + (n.val - 72) = n.val := by omega
    simpa only [he] using edges09 ⟨n.val - 72, by omega⟩
  by_cases h10 : n.val < 88
  · have he : 80 + (n.val - 80) = n.val := by omega
    simpa only [he] using edges10 ⟨n.val - 80, by omega⟩
  by_cases h11 : n.val < 96
  · have he : 88 + (n.val - 88) = n.val := by omega
    simpa only [he] using edges11 ⟨n.val - 88, by omega⟩
  by_cases h12 : n.val < 104
  · have he : 96 + (n.val - 96) = n.val := by omega
    simpa only [he] using edges12 ⟨n.val - 96, by omega⟩
  by_cases h13 : n.val < 112
  · have he : 104 + (n.val - 104) = n.val := by omega
    simpa only [he] using edges13 ⟨n.val - 104, by omega⟩
  by_cases h14 : n.val < 120
  · have he : 112 + (n.val - 112) = n.val := by omega
    simpa only [he] using edges14 ⟨n.val - 112, by omega⟩
  by_cases h15 : n.val < 128
  · have he : 120 + (n.val - 120) = n.val := by omega
    simpa only [he] using edges15 ⟨n.val - 120, by omega⟩
  by_cases h16 : n.val < 136
  · have he : 128 + (n.val - 128) = n.val := by omega
    simpa only [he] using edges16 ⟨n.val - 128, by omega⟩
  by_cases h17 : n.val < 144
  · have he : 136 + (n.val - 136) = n.val := by omega
    simpa only [he] using edges17 ⟨n.val - 136, by omega⟩
  by_cases h18 : n.val < 152
  · have he : 144 + (n.val - 144) = n.val := by omega
    simpa only [he] using edges18 ⟨n.val - 144, by omega⟩
  have he : 152 + (n.val - 152) = n.val := by omega
  simpa only [he] using edges19 ⟨n.val - 152, by omega⟩

theorem trace_guards : ∀ n : Fin 161,
    (cap (phaseIter 0 n.val) ++ tile (phaseIter 0 n.val)).IsPrefix (row n) := by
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
  by_cases h10 : n.val < 88
  · have he : 80 + (n.val - 80) = n.val := by omega
    simpa only [he] using guards10 ⟨n.val - 80, by omega⟩
  by_cases h11 : n.val < 96
  · have he : 88 + (n.val - 88) = n.val := by omega
    simpa only [he] using guards11 ⟨n.val - 88, by omega⟩
  by_cases h12 : n.val < 104
  · have he : 96 + (n.val - 96) = n.val := by omega
    simpa only [he] using guards12 ⟨n.val - 96, by omega⟩
  by_cases h13 : n.val < 112
  · have he : 104 + (n.val - 104) = n.val := by omega
    simpa only [he] using guards13 ⟨n.val - 104, by omega⟩
  by_cases h14 : n.val < 120
  · have he : 112 + (n.val - 112) = n.val := by omega
    simpa only [he] using guards14 ⟨n.val - 112, by omega⟩
  by_cases h15 : n.val < 128
  · have he : 120 + (n.val - 120) = n.val := by omega
    simpa only [he] using guards15 ⟨n.val - 120, by omega⟩
  by_cases h16 : n.val < 136
  · have he : 128 + (n.val - 128) = n.val := by omega
    simpa only [he] using guards16 ⟨n.val - 128, by omega⟩
  by_cases h17 : n.val < 144
  · have he : 136 + (n.val - 136) = n.val := by omega
    simpa only [he] using guards17 ⟨n.val - 136, by omega⟩
  by_cases h18 : n.val < 152
  · have he : 144 + (n.val - 144) = n.val := by omega
    simpa only [he] using guards18 ⟨n.val - 144, by omega⟩
  by_cases h19 : n.val < 160
  · have he : 152 + (n.val - 152) = n.val := by omega
    simpa only [he] using guards19 ⟨n.val - 152, by omega⟩
  have he : n = 160 := Fin.ext (by omega)
  subst n
  exact guard160

theorem trace_bounds : ∀ n : Fin 161, ∀ v ∈ row n, v ≤ 18 := by
  intro n
  by_cases h0 : n.val < 8
  · have he : 0 + (n.val - 0) = n.val := by omega
    simpa only [he] using bounds00 ⟨n.val - 0, by omega⟩
  by_cases h1 : n.val < 16
  · have he : 8 + (n.val - 8) = n.val := by omega
    simpa only [he] using bounds01 ⟨n.val - 8, by omega⟩
  by_cases h2 : n.val < 24
  · have he : 16 + (n.val - 16) = n.val := by omega
    simpa only [he] using bounds02 ⟨n.val - 16, by omega⟩
  by_cases h3 : n.val < 32
  · have he : 24 + (n.val - 24) = n.val := by omega
    simpa only [he] using bounds03 ⟨n.val - 24, by omega⟩
  by_cases h4 : n.val < 40
  · have he : 32 + (n.val - 32) = n.val := by omega
    simpa only [he] using bounds04 ⟨n.val - 32, by omega⟩
  by_cases h5 : n.val < 48
  · have he : 40 + (n.val - 40) = n.val := by omega
    simpa only [he] using bounds05 ⟨n.val - 40, by omega⟩
  by_cases h6 : n.val < 56
  · have he : 48 + (n.val - 48) = n.val := by omega
    simpa only [he] using bounds06 ⟨n.val - 48, by omega⟩
  by_cases h7 : n.val < 64
  · have he : 56 + (n.val - 56) = n.val := by omega
    simpa only [he] using bounds07 ⟨n.val - 56, by omega⟩
  by_cases h8 : n.val < 72
  · have he : 64 + (n.val - 64) = n.val := by omega
    simpa only [he] using bounds08 ⟨n.val - 64, by omega⟩
  by_cases h9 : n.val < 80
  · have he : 72 + (n.val - 72) = n.val := by omega
    simpa only [he] using bounds09 ⟨n.val - 72, by omega⟩
  by_cases h10 : n.val < 88
  · have he : 80 + (n.val - 80) = n.val := by omega
    simpa only [he] using bounds10 ⟨n.val - 80, by omega⟩
  by_cases h11 : n.val < 96
  · have he : 88 + (n.val - 88) = n.val := by omega
    simpa only [he] using bounds11 ⟨n.val - 88, by omega⟩
  by_cases h12 : n.val < 104
  · have he : 96 + (n.val - 96) = n.val := by omega
    simpa only [he] using bounds12 ⟨n.val - 96, by omega⟩
  by_cases h13 : n.val < 112
  · have he : 104 + (n.val - 104) = n.val := by omega
    simpa only [he] using bounds13 ⟨n.val - 104, by omega⟩
  by_cases h14 : n.val < 120
  · have he : 112 + (n.val - 112) = n.val := by omega
    simpa only [he] using bounds14 ⟨n.val - 112, by omega⟩
  by_cases h15 : n.val < 128
  · have he : 120 + (n.val - 120) = n.val := by omega
    simpa only [he] using bounds15 ⟨n.val - 120, by omega⟩
  by_cases h16 : n.val < 136
  · have he : 128 + (n.val - 128) = n.val := by omega
    simpa only [he] using bounds16 ⟨n.val - 128, by omega⟩
  by_cases h17 : n.val < 144
  · have he : 136 + (n.val - 136) = n.val := by omega
    simpa only [he] using bounds17 ⟨n.val - 136, by omega⟩
  by_cases h18 : n.val < 152
  · have he : 144 + (n.val - 144) = n.val := by omega
    simpa only [he] using bounds18 ⟨n.val - 144, by omega⟩
  by_cases h19 : n.val < 160
  · have he : 152 + (n.val - 152) = n.val := by omega
    simpa only [he] using bounds19 ⟨n.val - 152, by omega⟩
  have he : n = 160 := Fin.ext (by omega)
  subst n
  exact bound160

end P8SharpShield
