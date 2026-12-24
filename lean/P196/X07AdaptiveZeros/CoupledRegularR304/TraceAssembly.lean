import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk0
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk1
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk2
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk3
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk4
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk5
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk6
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk7
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk8
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk9
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk10
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk11
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk12
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk13
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk14
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk15
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk16
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk17
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk18
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk19
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk20
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk21
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk22
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk23
import P196.X07AdaptiveZeros.CoupledRegularR304.TraceChecks.Chunk24
import P196.X07AdaptiveZeros.CoupledRegularR304.Transport

/-! Exact finite assembly. Its module name is not a prefix of any numerical leaf. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily
set_option Elab.async false
set_option maxHeartbeats 8000000
attribute [local irreducible] row

theorem trace_steps (t : Nat) (ht : t<490) :
    TraceStep (row t) (row (t+1)) := by
  by_cases h0 : t<20
  · have hp := trace_chunk_0 ⟨t-0,by omega⟩
    change TraceStep (row (0+(t-0))) (row (0+(t-0)+1)) at hp
    have he : 0+(t-0)=t := by omega
    simpa only [he] using hp
  by_cases h1 : t<40
  · have hp := trace_chunk_1 ⟨t-20,by omega⟩
    change TraceStep (row (20+(t-20))) (row (20+(t-20)+1)) at hp
    have he : 20+(t-20)=t := by omega
    simpa only [he] using hp
  by_cases h2 : t<60
  · have hp := trace_chunk_2 ⟨t-40,by omega⟩
    change TraceStep (row (40+(t-40))) (row (40+(t-40)+1)) at hp
    have he : 40+(t-40)=t := by omega
    simpa only [he] using hp
  by_cases h3 : t<80
  · have hp := trace_chunk_3 ⟨t-60,by omega⟩
    change TraceStep (row (60+(t-60))) (row (60+(t-60)+1)) at hp
    have he : 60+(t-60)=t := by omega
    simpa only [he] using hp
  by_cases h4 : t<100
  · have hp := trace_chunk_4 ⟨t-80,by omega⟩
    change TraceStep (row (80+(t-80))) (row (80+(t-80)+1)) at hp
    have he : 80+(t-80)=t := by omega
    simpa only [he] using hp
  by_cases h5 : t<120
  · have hp := trace_chunk_5 ⟨t-100,by omega⟩
    change TraceStep (row (100+(t-100))) (row (100+(t-100)+1)) at hp
    have he : 100+(t-100)=t := by omega
    simpa only [he] using hp
  by_cases h6 : t<140
  · have hp := trace_chunk_6 ⟨t-120,by omega⟩
    change TraceStep (row (120+(t-120))) (row (120+(t-120)+1)) at hp
    have he : 120+(t-120)=t := by omega
    simpa only [he] using hp
  by_cases h7 : t<160
  · have hp := trace_chunk_7 ⟨t-140,by omega⟩
    change TraceStep (row (140+(t-140))) (row (140+(t-140)+1)) at hp
    have he : 140+(t-140)=t := by omega
    simpa only [he] using hp
  by_cases h8 : t<180
  · have hp := trace_chunk_8 ⟨t-160,by omega⟩
    change TraceStep (row (160+(t-160))) (row (160+(t-160)+1)) at hp
    have he : 160+(t-160)=t := by omega
    simpa only [he] using hp
  by_cases h9 : t<200
  · have hp := trace_chunk_9 ⟨t-180,by omega⟩
    change TraceStep (row (180+(t-180))) (row (180+(t-180)+1)) at hp
    have he : 180+(t-180)=t := by omega
    simpa only [he] using hp
  by_cases h10 : t<220
  · have hp := trace_chunk_10 ⟨t-200,by omega⟩
    change TraceStep (row (200+(t-200))) (row (200+(t-200)+1)) at hp
    have he : 200+(t-200)=t := by omega
    simpa only [he] using hp
  by_cases h11 : t<240
  · have hp := trace_chunk_11 ⟨t-220,by omega⟩
    change TraceStep (row (220+(t-220))) (row (220+(t-220)+1)) at hp
    have he : 220+(t-220)=t := by omega
    simpa only [he] using hp
  by_cases h12 : t<260
  · have hp := trace_chunk_12 ⟨t-240,by omega⟩
    change TraceStep (row (240+(t-240))) (row (240+(t-240)+1)) at hp
    have he : 240+(t-240)=t := by omega
    simpa only [he] using hp
  by_cases h13 : t<280
  · have hp := trace_chunk_13 ⟨t-260,by omega⟩
    change TraceStep (row (260+(t-260))) (row (260+(t-260)+1)) at hp
    have he : 260+(t-260)=t := by omega
    simpa only [he] using hp
  by_cases h14 : t<300
  · have hp := trace_chunk_14 ⟨t-280,by omega⟩
    change TraceStep (row (280+(t-280))) (row (280+(t-280)+1)) at hp
    have he : 280+(t-280)=t := by omega
    simpa only [he] using hp
  by_cases h15 : t<320
  · have hp := trace_chunk_15 ⟨t-300,by omega⟩
    change TraceStep (row (300+(t-300))) (row (300+(t-300)+1)) at hp
    have he : 300+(t-300)=t := by omega
    simpa only [he] using hp
  by_cases h16 : t<340
  · have hp := trace_chunk_16 ⟨t-320,by omega⟩
    change TraceStep (row (320+(t-320))) (row (320+(t-320)+1)) at hp
    have he : 320+(t-320)=t := by omega
    simpa only [he] using hp
  by_cases h17 : t<360
  · have hp := trace_chunk_17 ⟨t-340,by omega⟩
    change TraceStep (row (340+(t-340))) (row (340+(t-340)+1)) at hp
    have he : 340+(t-340)=t := by omega
    simpa only [he] using hp
  by_cases h18 : t<380
  · have hp := trace_chunk_18 ⟨t-360,by omega⟩
    change TraceStep (row (360+(t-360))) (row (360+(t-360)+1)) at hp
    have he : 360+(t-360)=t := by omega
    simpa only [he] using hp
  by_cases h19 : t<400
  · have hp := trace_chunk_19 ⟨t-380,by omega⟩
    change TraceStep (row (380+(t-380))) (row (380+(t-380)+1)) at hp
    have he : 380+(t-380)=t := by omega
    simpa only [he] using hp
  by_cases h20 : t<420
  · have hp := trace_chunk_20 ⟨t-400,by omega⟩
    change TraceStep (row (400+(t-400))) (row (400+(t-400)+1)) at hp
    have he : 400+(t-400)=t := by omega
    simpa only [he] using hp
  by_cases h21 : t<440
  · have hp := trace_chunk_21 ⟨t-420,by omega⟩
    change TraceStep (row (420+(t-420))) (row (420+(t-420)+1)) at hp
    have he : 420+(t-420)=t := by omega
    simpa only [he] using hp
  by_cases h22 : t<460
  · have hp := trace_chunk_22 ⟨t-440,by omega⟩
    change TraceStep (row (440+(t-440))) (row (440+(t-440)+1)) at hp
    have he : 440+(t-440)=t := by omega
    simpa only [he] using hp
  by_cases h23 : t<480
  · have hp := trace_chunk_23 ⟨t-460,by omega⟩
    change TraceStep (row (460+(t-460))) (row (460+(t-460)+1)) at hp
    have he : 460+(t-460)=t := by omega
    simpa only [he] using hp
  have hp := trace_chunk_24 ⟨t-480,by omega⟩
  change TraceStep (row (480+(t-480))) (row (480+(t-480)+1)) at hp
  have he : 480+(t-480)=t := by omega
  simpa only [he] using hp

theorem recorded_regular_values (t : Nat) (ht : t≤490) :
    Lychrel196.orbit (val 10 (W 10 304)) (16+t)=(row t).n :=
  actual_regular_values trace_steps t ht

theorem recorded_model_representation (t : Nat) (ht : t≤490) :
    (model t).1=(row t).width ∧
      ∃ d, Canonical (row t).n d (row t).width ∧
        ∀ i, i<(row t).width →
          columnSum d (row t).width i=(model t).2 i :=
  model_representation trace_steps t ht

theorem recorded_model_gap (t : Nat) (ht : t≤490) :
    regularGap 304 t=(row t).gap :=
  model_gap trace_steps t ht

theorem recorded_model_carry (t k : Nat)
    (ht : t<490) (hk : k≤(row t).width) :
    carry (model t).2 k=numericCarry (row t) (row (t+1)) k :=
  model_carry trace_steps t k ht hk

#print axioms trace_steps
#print axioms recorded_regular_values
#print axioms recorded_model_representation
#print axioms recorded_model_gap
#print axioms recorded_model_carry
end X07AdaptiveZeros.CoupledRegularR304
