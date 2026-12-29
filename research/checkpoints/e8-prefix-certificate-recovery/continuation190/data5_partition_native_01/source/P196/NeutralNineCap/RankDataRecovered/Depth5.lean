import P196.PackedRankData
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank000
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank001
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank002
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank003
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank004
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank005
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank006
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank007
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank008
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank009
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank010
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank011
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank012
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank013
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank014
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank015
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank016
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank017
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank018
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank019
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank020
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank021
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank022
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank023
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank024
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank025
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank026
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank027
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank028
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank029
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank030
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank031
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep000
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep001
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep002
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep003
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep004
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep005
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep006
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep007
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept000
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept001
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept002
import P196.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept003

/-! Recovered saved rank literals, not a graph certificate.
Complete successors must be checked using the production guarded rank.
Intermediate retained lookup inverses remain separate obligations. -/
namespace NeutralNineCap.RankDataRecovered.Depth5
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

def n : Nat := 382470
def k : Nat := 36945

def rankPages : Pages :=
  (.split 11931 (.split 5972 (.split 2971 (.split 1489 (.split 740 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank000.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank001.pages) (.split 2230 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank002.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank003.pages)) (.split 4490 (.split 3749 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank004.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank005.pages) (.split 5231 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank006.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank007.pages))) (.split 8961 (.split 7453 (.split 6712 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank008.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank009.pages) (.split 8220 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank010.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank011.pages)) (.split 10442 (.split 9701 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank012.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank013.pages) (.split 11190 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank014.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank015.pages)))) (.split 17947 (.split 14935 (.split 13454 (.split 12679 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank016.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank017.pages) (.split 14194 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank018.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank019.pages)) (.split 16427 (.split 15685 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank020.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank021.pages) (.split 17168 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank022.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank023.pages))) (.split 20910 (.split 19428 (.split 18687 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank024.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank025.pages) (.split 20169 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank026.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank027.pages)) (.split 22412 (.split 21650 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank028.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank029.pages) (.split 23164 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank030.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Rank031.pages)))))

def rawRank (i : Fin n) : Nat := read 21 rankPages i.val / 2
def rawOut (i : Fin n) : Bool := decide (read 21 rankPages i.val % 2 = 0)

def keepPages : Pages :=
  (.split 12823 (.split 6272 (.split 3701 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep000.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep001.pages) (.split 9276 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep002.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep003.pages)) (.split 18154 (.split 15115 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep004.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep005.pages) (.split 21060 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep006.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Keep007.pages)))

def keptPages : Pages :=
  (.split 1155 (.split 577 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept000.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept001.pages) (.split 1732 _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept002.pages _root_.NeutralNineCap.RankDataRecovered.Depth5PartitionV1.Kept003.pages))

def kept (j : Fin k) : Fin n :=
  ⟨read 20 keptPages j.val % n, Nat.mod_lt _ (by decide)⟩

def candidateLookup (i : Fin n) : Option (Fin k) :=
  let a := read 16 keepPages i.val
  if h : 0 < a ∧ a ≤ k then some ⟨a-1, by omega⟩ else none

end NeutralNineCap.RankDataRecovered.Depth5
