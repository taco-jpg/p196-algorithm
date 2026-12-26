import P196.PackedRankData
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank000
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank001
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank002
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank003
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank004
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank005
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank006
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank007
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank008
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank009
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank010
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank011
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank012
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank013
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank014
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank015
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep000
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep001
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep002
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep003
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept000
import P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept001

/-! Recovered saved rank literals, not a graph certificate.
Complete successors must be checked using the production guarded rank.
Intermediate retained lookup inverses remain separate obligations. -/
namespace NeutralNineCap.RankDataRecovered.Depth4
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

def n : Nat := 237443
def k : Nat := 20130

def rankPages : Pages :=
  (.split 7412 (.split 3703 (.split 1842 (.split 919 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank000.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank001.pages) (.split 2761 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank002.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank003.pages)) (.split 5546 (.split 4626 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank004.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank005.pages) (.split 6492 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank006.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank007.pages))) (.split 11114 (.split 9271 (.split 8331 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank008.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank009.pages) (.split 10194 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank010.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank011.pages)) (.split 12984 (.split 12064 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank012.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank013.pages) (.split 13903 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank014.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank015.pages))))

def rawRank (i : Fin n) : Nat := read 21 rankPages i.val / 2
def rawOut (i : Fin n) : Bool := decide (read 21 rankPages i.val % 2 = 0)

def keepPages : Pages :=
  (.split 7387 (.split 3587 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep000.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep001.pages) (.split 10873 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep002.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep003.pages))

def keptPages : Pages :=
  (.split 629 _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept000.pages _root_.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept001.pages)

def kept (j : Fin k) : Fin n :=
  ⟨read 20 keptPages j.val % n, Nat.mod_lt _ (by decide)⟩

def candidateLookup (i : Fin n) : Option (Fin k) :=
  let a := read 16 keepPages i.val
  if h : 0 < a ∧ a ≤ k then some ⟨a-1, by omega⟩ else none

end NeutralNineCap.RankDataRecovered.Depth4
