import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row00
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row01
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row02
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row03
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row04
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row05
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row06
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row07
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row08
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row09
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row10
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row11
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row12
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row13
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row14
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row15
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row16
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row17
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row18
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row19
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row20
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row21
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row22
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row23
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row24
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row25
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row26
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row27
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row28
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row29
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row30
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row31
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row32
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row33
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row34
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row35
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row36
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row37
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row38
import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Row39

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def anchors : List P := [[],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[13],[15],[16],[17],[18],[1,7],[2,2],[4,4],[6,10],[8,9],[9,16],[10,6],[13,0],[1,7,11],[2,2,6],[4,4,13],[5,10,7],[6,10,4],[7,16,14],[8,9,7],[15,8,15],[16,18,14],[4,4,13,9],[7,16,14,6],[8,9,7,0],[8,9,9,15],[16,18,14,1],[17,9,9,10],[6,14,14,10,11,16],[17,9,9,10,9,8]]
theorem separated {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) : List.Pairwise (sep M) anchors := by
  unfold anchors
  refine List.pairwise_cons.mpr ⟨row0 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row1 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row2 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row3 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row4 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row5 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row6 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row7 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row8 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row9 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row10 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row11 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row12 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row13 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row14 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row15 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row16 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row17 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row18 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row19 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row20 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row21 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row22 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row23 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row24 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row25 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row26 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row27 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row28 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row29 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row30 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row31 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row32 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row33 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row34 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row35 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row36 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row37 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row38 M hc hs hseed, ?_⟩
  refine List.pairwise_cons.mpr ⟨row39 M hc hs hseed, ?_⟩
  exact List.pairwise_singleton _ _
theorem any_actual196_invariant_needs_41_states {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) : 41 ≤ N :=
  size_bound M anchors (separated M hc hs hseed)
#print axioms any_actual196_invariant_needs_41_states

end Fusion196
