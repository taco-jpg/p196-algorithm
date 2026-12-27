import P196.NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

/-!
SOURCE ONLY, UNCOMPILED.

This finite continuation preserves the complete FourEdge relation and
the exact bounded state encoding. The four residue-four entry codes
have no alternating four/five path of five edges. Symbolic induction
turns the finite coverage certificates into an arbitrary-length bound.

The residue-one conclusion is different: the twelve displayed states
form a complete abstract terminal word, with nine alternating one/eight
edges followed by one/four. The initial code 12517 belongs to the exact
fourteen-code residue-one set. This is an abstract local path only.
No actual rows, Accept witness, returning history, interval occurrence,
or implication of P196 is supplied by that finite witness.

The provider source and all actual analytic source bytes are unchanged.
The independent direct checker verifies complete successor rows for
all residue-four layers and every displayed witness edge.
-/
namespace NeutralNineCap.EightBulkMarginTwoEvenCertificates

open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- All four correlated initial codes retained by the residue-four arm. -/
def fourSeeds : List Nat := [2464,2740,2593,2869]

/-- All fourteen correlated initial codes retained by the residue-one arm. -/
def oneSeeds : List Nat :=
  [2464,2740,2593,2869,12209,12517,7920,8049,7539,7847,
    2528,2804,2657,2933]

/-- Exact frontiers; index five and every larger index are empty. -/
private def fourLayer : Nat → List Nat
  | 0 => fourSeeds
  | 1 =>
    [
      4,16,133,145,324,336,453,465,6278,6290,6598,6610,9926,9938,
      10246,10258,16460,16472,16589,16601,16780,16792,16909,16921,20108,20120,20237,20249,
      20428,20440,20557,20569,26382,26394,26702,26714,30030,30042,30350,30362,48644,48656,
      48773,48785,48964,48976,49093,49105,54918,54930,55238,55250,58566,58578,58886,58898,
      65100,65112,65229,65241,65420,65432,65549,65561,68748,68760,68877,68889,69068,69080,
      69197,69209,75022,75034,75342,75354,78670,78682,78990,79002
  ]
  | 2 =>
    [
      645,657,788,832,965,977,1108,1152,6919,6931,7239,7251,10567,10579,
      10887,10899,20685,20697,20828,20872,21005,21017,21148,21192,24333,24345,24476,24520,
      24653,24665,24796,24840,25817,26165,26209,26340,26352,26485,26529,26660,26672,28249,
      28597,28641,28772,28784,28917,28961,29092,29104,29465,29813,29857,29988,30000,30133,
      30177,30308,30320,30607,30619,30927,30939,31897,32245,32289,32420,32432,32565,32609,
      32740,32752,34255,34267,34575,34587,36087,36131,36407,36451,38519,38563,38839,38883,
      39735,39779,40055,40099,42167,42211,42487,42531,49285,49297,49428,49472,49605,49617,
      49748,49792,55559,55571,55879,55891,59207,59219,59527,59539,69325,69337,69468,69512,
      69645,69657,69788,69832,72973,72985,73116,73160,73293,73305,73436,73480,74457,74805,
      74849,74980,74992,75125,75169,75300,75312,76889,77237,77281,77412,77424,77557,77601,
      77732,77744,78105,78453,78497,78628,78640,78773,78817,78948,78960,79247,79259,79567,
      79579,80537,80885,80929,81060,81072,81205,81249,81380,81392,82895,82907,83215,83227,
      84727,84771,85047,85091,87159,87203,87479,87523,88375,88419,88695,88739,90807,90851,
      91127,91171
  ]
  | 3 =>
    [
      1311,1355,1486,1631,1675,1806,3743,3787,3918,4063,4107,4238,4959,5003,
      5134,5279,5323,5454,6685,6729,7005,7049,7391,7435,7566,7711,7755,7886,
      9117,9161,9437,9481,10333,10377,10653,10697,12765,12809,13085,13129,20775,20787,
      20918,20962,21095,21107,21238,21282,23207,23219,23350,23394,23527,23539,23670,23714,
      24423,24435,24566,24610,24743,24755,24886,24930,26161,26481,26855,26867,26998,27042,
      27175,27187,27318,27362,28593,28913,29809,30129,32241,32561,40879,40891,41022,41199,
      41211,41342,43311,43323,43454,43631,43643,43774,44527,44539,44670,44847,44859,44990,
      49951,49995,50126,50271,50315,50446,52383,52427,52558,52703,52747,52878,53599,53643,
      53774,53919,53963,54094,55325,55369,55645,55689,56031,56075,56206,56351,56395,56526,
      57757,57801,58077,58121,58973,59017,59293,59337,61405,61449,61725,61769,69415,69427,
      69558,69602,69735,69747,69878,69922,71847,71859,71990,72034,72167,72179,72310,72354,
      73063,73075,73206,73250,73383,73395,73526,73570,74801,75121,75495,75507,75638,75682,
      75815,75827,75958,76002,77233,77553,78449,78769,80881,81201,89519,89531,89662,89839,
      89851,89982,91951,91963,92094,92271,92283,92414
  ]
  | 4 =>
    [
      1430,1438,1474,1482,1750,1758,1794,1802,3862,3870,3906,3914,4182,4190,
      4226,4234,5078,5086,5122,5130,5398,5406,5442,5450,7510,7518,7554,7562,
      7830,7838,7874,7882,9382,9394,9702,9714,10598,10610,10918,10930,13030,13042,
      13350,13362,21534,21578,21854,23966,24010,24286,25182,25226,25502,27614,27658,27934,
      33070,33082,33390,33402,34286,34298,34606,34618,36718,36730,37038,37050,50070,50078,
      50114,50122,50390,50398,50434,50442,52502,52510,52546,52554,52822,52830,52866,52874,
      53718,53726,53762,53770,54038,54046,54082,54090,56150,56158,56194,56202,56470,56478,
      56514,56522,58022,58034,58342,58354,59238,59250,59558,59570,61670,61682,61990,62002,
      70174,70218,70494,72606,72650,72926,73822,73866,74142,76254,76298,76574,81710,81722,
      82030,82042,82926,82938,83246,83258,85358,85370,85678,85690
  ]
  | _ => []

private def stepCovered (xs ys : List Nat) (d : Nat) : Bool :=
  xs.all (fun u =>
    (successorStates (decodeState u) d).all
      (fun t => decide (encodeState t∈ys)))

private theorem four_layer_step_0 :
    stepCovered (fourLayer 0) (fourLayer 1) 4=true := by
  decide

private theorem four_layer_step_1 :
    stepCovered (fourLayer 1) (fourLayer 2) 5=true := by
  decide

private theorem four_layer_step_2 :
    stepCovered (fourLayer 2) (fourLayer 3) 4=true := by
  decide

private theorem four_layer_step_3 :
    stepCovered (fourLayer 3) (fourLayer 4) 5=true := by
  decide

private theorem four_layer_step_4 :
    stepCovered (fourLayer 4) (fourLayer 5) 4=true := by
  decide

private theorem four_layer_step (i : Nat) (hi : i<5) :
    stepCovered (fourLayer i) (fourLayer (i+1))
      (if i%2=0 then 4 else 5)=true := by
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact four_layer_step_0
  · exact four_layer_step_1
  · exact four_layer_step_2
  · exact four_layer_step_3
  · exact four_layer_step_4

private theorem covered_step
    (xs ys : List Nat) (d : Nat) (s t : FourEdgeState)
    (hc : stepCovered xs ys d=true)
    (hs : FourEdgeBounded s) (ht : FourEdgeBounded t)
    (hm : encodeState s∈xs) (he : FourEdgeStep s t d) :
    encodeState t∈ys := by
  unfold stepCovered at hc
  have row := List.all_eq_true.mp hc (encodeState s) hm
  have hnext : t∈successorStates (decodeState (encodeState s)) d := by
    rw [decodeState_encodeState s hs]
    exact bounded_step_mem_successorStates s t d ht he
  exact of_decide_eq_true (List.all_eq_true.mp row t hnext)

private theorem four_path_layer
    (m : Nat) (f : Nat → FourEdgeState)
    (hseed : f 0∈fourSeeds.map decodeState)
    (hb : ∀ i, i≤m → FourEdgeBounded (f i))
    (hs : ∀ i, i<m → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 4 else 5)) :
    ∀ i, i≤5 → i≤m → encodeState (f i)∈fourLayer i := by
  intro i
  induction i with
  | zero =>
      intro _hi _hm
      rcases List.mem_map.mp hseed with ⟨u,hu,heq⟩
      have hcases : u=2464 ∨ u=2740 ∨ u=2593 ∨ u=2869 := by
        simpa [fourSeeds] using hu
      have hbound : u<92416 := by omega
      change encodeState (f 0)∈fourSeeds
      rw [←heq,encodeState_decodeState u hbound]
      exact hu
  | succ i ih =>
      intro hi hm
      have hi' : i<5 := by omega
      have hm' : i<m := by omega
      exact covered_step (fourLayer i) (fourLayer (i+1))
        (if i%2=0 then 4 else 5) (f i) (f (i+1))
        (four_layer_step i hi') (hb i (by omega)) (hb (i+1) hm)
        (ih (by omega) (by omega)) (hs i hm')

/-- Every bounded path from the exact residue-four seed set has at most
four alternating edges. The bound applies to an arbitrary natural length. -/
theorem four_seed_alternating_length_le_four
    (m : Nat) (f : Nat → FourEdgeState)
    (hseed : f 0∈fourSeeds.map decodeState)
    (hb : ∀ i, i≤m → FourEdgeBounded (f i))
    (hs : ∀ i, i<m → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 4 else 5)) :
    m≤4 := by
  by_contra hm
  have hbad := four_path_layer m f hseed hb hs 5 (by omega) (by omega)
  simpa [fourLayer] using hbad

/-- Exact conditional even-interval graph contract. The terminal suffix
is retained explicitly, although the alternating prefix already fails. -/
theorem even_four_interval_word_impossible
    (n : Nat) (hn : 3≤n) (heven : n%2=0)
    (f : Nat → FourEdgeState)
    (hseed : f 0∈fourSeeds.map decodeState)
    (hb : ∀ i, i≤n+3 → FourEdgeBounded (f i))
    (hs : ∀ i, i<n+1 → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 4 else 5))
    (_hthree : FourEdgeStep (f (n+1)) (f (n+2)) 3)
    (_hfour : FourEdgeStep (f (n+2)) (f (n+3)) 4)
    (_hend : terminalState (f (n+3))) : False := by
  have hb' : ∀ i, i≤n+1 → FourEdgeBounded (f i) := by
    intro i hi
    exact hb i (by omega)
  have hbound := four_seed_alternating_length_le_four (n+1) f hseed hb' hs
  omega

/-- Complete abstract path codes, including the intermediate suffix state. -/
def oneWitnessCode : Nat → Nat
  | 0 => 12517
  | 1 => 15135
  | 2 => 25115
  | 3 => 35126
  | 4 => 44520
  | 5 => 10084
  | 6 => 14940
  | 7 => 10456
  | 8 => 44577
  | 9 => 14886
  | 10 => 5188
  | 11 => 19788
  | _ => 0

def oneWitnessState (i : Nat) : FourEdgeState :=
  decodeState (oneWitnessCode i)

/-- An explicit n=8, width=13 local graph witness. It has all ten
coordinates, all state bounds, nine alternating edges, both suffix
edges and the exact terminal predicate. It asserts no actual return. -/
theorem one_abstract_terminal_word :
    oneWitnessState 0∈oneSeeds.map decodeState ∧
    (∀ i, i≤11 → FourEdgeBounded (oneWitnessState i)) ∧
    (∀ i, i<9 → FourEdgeStep (oneWitnessState i) (oneWitnessState (i+1))
      (if i%2=0 then 1 else 8)) ∧
    FourEdgeStep (oneWitnessState 9) (oneWitnessState 10) 1 ∧
    FourEdgeStep (oneWitnessState 10) (oneWitnessState 11) 4 ∧
    terminalState (oneWitnessState 11) := by
  refine ⟨by decide,?_,?_,by decide,by decide,by decide⟩
  · intro i hi
    have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end NeutralNineCap.EightBulkMarginTwoEvenCertificates

#print axioms NeutralNineCap.EightBulkMarginTwoEvenCertificates.four_seed_alternating_length_le_four
#print axioms NeutralNineCap.EightBulkMarginTwoEvenCertificates.even_four_interval_word_impossible
#print axioms NeutralNineCap.EightBulkMarginTwoEvenCertificates.one_abstract_terminal_word
