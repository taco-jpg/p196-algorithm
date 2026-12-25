import P196.UniformSixRelaxationProbe.FiniteTenRowProductSuccessorCoverage
import P196.UniformSixRelaxationProbe.StationaryGraphCertificateCore
import P196.UniformSixRelaxationProbe.StationaryTripleRankData

/-! Exact source split of original e38160f7. No data values or closed proof bodies were regenerated. Native acceptance remains pending. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev BaseId := Fin 159
abbrev ParentId := Fin 2957
abbrev ProductId := Fin 2961
abbrev PackedState := FiniteFourteenStateEightWordMonitor.PackedState
abbrev Observation := FiniteFourteenStateEightWordMonitor.Observation

structure Boundary where
  phase : Fin 6
  w : Fin 19
  z : Fin 19
  x : Fin 19
  b : Fin 2

def originalIdData : Array Nat := #[80,81,98,99,1524,1525,1866,1867,2968,2969,3310,3311,4412,4413,4564,4754,4755,6008,6731,6749,6921,8022,8023,8364,8365,8382,8383,9808,9809,9826,9827,11062,11063,11252,11253,11270,11271,11422,11423,12866,12867,13802,14524,15247,15322,16766,18211,18523,18856,19655,20042,20453,20841,21174,21896,22619,22694,24063,24138,25583,27604,27605,27946,27947,27964,27965,29049,29391,30644,30645,30986,30987,31214,31215,31556,31557,33532,33533,33874,33875,34445,37142,37143,37484,37485,37712,37713,37730,37731,40030,40031,40048,40049,43808,44409,44530,44940,45131,45662,45975,46385,46574,46697,47107,47296,48140,50071,50458,51180,53347,54069,59024,59025,59042,59043,60144,60145,60486,60487,61589,62445,63888,63889,65198,65199,65540,65541,66054,66055,66642,66643,66984,66985,67498,67499,69181,69903,70625,72068,72421,72790,73143,73512,73865,73941,74234,74663,75195,75489,75678,75840,76211,76933,77655,77731,78453,79174,79820,81340]
def boundaryData : Array Boundary := #[
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨9,by decide⟩,⟨16,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨10,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨11,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨1,by decide⟩,⟨16,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨2,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨11,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨13,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨14,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩,
  ⟨⟨5,by decide⟩,⟨17,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
]
structure HistoryRow where
  a0 : BaseId
  a1 : BaseId
  a2 : BaseId
  a3 : BaseId
  a4 : BaseId


#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.originalIdData
#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.boundaryData

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage
