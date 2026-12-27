import P196.NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

/-!
SOURCE ONLY, UNCOMPILED.

This certificate starts at the residual state with code 7393, independently
of the old full-cap seed 72025. Every transition uses the complete imported
FourEdgeStep relation. The label prefix alternates 5,4, starting with 5;
the two final labels are 3,4. All endpoint states are explicitly bounded.

The explicit frontiers become empty after eleven alternating edges. Each
shorter even frontier is checked against every 3,4 suffix and the exact
imported terminalState predicate. Generic induction therefore handles an
arbitrary prefix length, not a bounded collection of possible cap widths.

These are conditional finite-path statements. No occurrence, actual-return
attachment, compilation result, or accepted proof is asserted here.
-/
namespace NeutralNineCap.EightBulkMarginTwoResidualCertificates

open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The exact residual tuple, with all eight scan bits retained. -/
def residualSeed : FourEdgeState := ⟨1,1,0,1,1,0,0,0,0,1⟩

/-- Complete explicit frontiers for alternating labels starting with 5.
Index eleven and every larger index are empty. -/
private def layer : Nat → List Nat
  | 0 =>
    [7393]
  | 1 =>
    [263,275,583,48903,48915,49223]
  | 2 =>
    [16515,16658,16835,16978,20163,20306,20483,20626,40159,40203,40334,40346,40479,40523,
     40654,40666,43807,43851,43982,43994,44127,44171,44302,44314,65155,65298,65475,65618,
     68803,68946,69123,69266,88799,88843,88974,88986,89119,89163,89294,89306]
  | 3 =>
    [30694,31014,33126,33446,34342,34662,36774,37094,46489,79334,79654,81766,82086,82982,
     83302,85414,85734]
  | 4 =>
    [6117,6260,6437,6580,8549,8692,8869,9012,9765,9908,10085,10228,12197,12340,12517,12660,
     54757,54900,55077,55220,57189,57332,57509,57652,58405,58548,58725,58868,60837,60980,
     61157,61300]
  | 5 =>
    [21276,21320,21596,21640,23708,23752,24028,24072,24924,24968,25244,25288,27356,27400,
     27676,27720,69916,69960,70236,70280,72348,72392,72668,72712,73564,73608,73884,73928,
     75996,76040,76316,76360]
  | 6 =>
    [16476,16605,16796,16925,18908,19037,19228,19357,20124,20253,20444,20573,20708,20720,
     20837,20849,21028,21040,21157,21169,22556,22685,22876,23005,23140,23152,23269,23281,
     23460,23472,23589,23601,24356,24368,24485,24497,24676,24688,24805,24817,26788,26800,
     26917,26929,27108,27120,27237,27249,40812,40941,41132,41261,43244,43373,43564,43693,
     44460,44589,44780,44909,65116,65245,65436,65565,67548,67677,67868,67997,68764,68893,
     69084,69213,69348,69360,69477,69489,69668,69680,69797,69809,71196,71325,71516,71645,
     71780,71792,71909,71921,72100,72112,72229,72241,72996,73008,73125,73137,73316,73328,
     73445,73457,75428,75440,75557,75569,75748,75760,75877,75889,89452,89581,89772,89901,
     91884,92013,92204,92333]
  | 7 =>
    [9,140,152,285,329,460,472,2441,2572,2584,2717,2761,2892,2904,6239,6283,6559,6603,8671,
     8715,8991,9035,9887,9931,10207,10251,12319,12363,12639,12683,28092,28136,28269,28281,
     28412,28456,28589,29308,29352,29485,29497,29628,29672,29805,31740,31784,31917,31929,
     32060,32104,32237,37871,37883,38191,38203,39087,39099,39407,39419,41519,41531,41839,
     41851,47433,47564,47576,47709,47753,47884,47896,48649,48780,48792,48925,48969,49100,
     49112,51081,51212,51224,51357,51401,51532,51544,54879,54923,55199,55243,57311,57355,
     57631,57675,58527,58571,58847,58891,60959,61003,61279,61323,76732,76776,76909,76921,
     77052,77096,77229,77948,77992,78125,78137,78268,78312,78445,80380,80424,80557,80569,
     80700,80744,80877,86511,86523,86831,86843,87727,87739,88047,88059,90159,90171,90479,90491]
  | 8 =>
    [653,665,973,985,1351,1363,1494,1671,1683,3085,3097,3405,3417,3783,3795,3926,4103,4115,
     4999,5011,5142,5319,5331,6725,6737,7045,7057,7431,7443,7574,7751,7763,9157,9169,9477,
     9489,10373,10385,10693,10705,21455,21467,21775,21787,23887,23899,24207,24219,25103,25115,
     25423,25435,27535,27547,27855,27867,30413,30425,30733,30745,32845,32857,33165,33177,
     34061,34073,34381,34393,46351,46363,46671,46683,48077,48089,48397,48409,49293,49305,
     49613,49625,49991,50003,50134,50311,50323,51725,51737,52045,52057,52423,52435,52566,
     52743,52755,53639,53651,53782,53959,53971,55365,55377,55685,55697,56071,56083,56214,
     56391,56403,57797,57809,58117,58129,59013,59025,59333,59345,70095,70107,70415,70427,
     72527,72539,72847,72859,73743,73755,74063,74075,76175,76187,76495,76507,79053,79065,
     79373,79385,81485,81497,81805,81817,82701,82713,83021,83033]
  | 9 =>
    [2054,2066,2374,2386,4486,4498,4806,4818,5702,5714,6022,6034,8134,8146,8454,8466,11652,
     11781,11972,12101,14084,14213,14404,14533,15300,15429,15620,15749,17732,17861,18052,
     18181,25742,25754,26062,26074,28174,28186,28494,28506,29390,29402,29710,29722,31222,
     31266,31542,31586,31822,31834,32142,32154,33654,33698,33974,34018,34870,34914,35190,
     35234,37302,37346,37622,37666,50694,50706,51014,51026,53126,53138,53446,53458,54342,
     54354,54662,54674,56774,56786,57094,57106,60292,60421,60612,60741,62724,62853,63044,
     63173,63940,64069,64260,64389,66372,66501,66692,66821,74382,74394,74702,74714,76814,
     76826,77134,77146,78030,78042,78350,78362,79862,79906,80182,80226,80462,80474,80782,
     80794,82294,82338,82614,82658,83510,83554,83830,83874,85942,85986,86262,86306]
  | 10 =>
    [6360,8792,10008,12440,45928,55000,57432,58648,61080]
  | _ => []

/-- Coverage uses the imported full successor enumeration. -/
private def stepCovered (xs ys : List Nat) (d : Nat) : Bool :=
  xs.all (fun u =>
    (successorStates (decodeState u) d).all
      (fun t => decide (encodeState t∈ys)))

private theorem layer_step_0 :
    stepCovered (layer 0) (layer 1) 5=true := by
  decide

private theorem layer_step_1 :
    stepCovered (layer 1) (layer 2) 4=true := by
  decide

private theorem layer_step_2 :
    stepCovered (layer 2) (layer 3) 5=true := by
  decide

private theorem layer_step_3 :
    stepCovered (layer 3) (layer 4) 4=true := by
  decide

private theorem layer_step_4 :
    stepCovered (layer 4) (layer 5) 5=true := by
  decide

private theorem layer_step_5 :
    stepCovered (layer 5) (layer 6) 4=true := by
  decide

private theorem layer_step_6 :
    stepCovered (layer 6) (layer 7) 5=true := by
  decide

private theorem layer_step_7 :
    stepCovered (layer 7) (layer 8) 4=true := by
  decide

private theorem layer_step_8 :
    stepCovered (layer 8) (layer 9) 5=true := by
  decide

private theorem layer_step_9 :
    stepCovered (layer 9) (layer 10) 4=true := by
  decide

private theorem layer_step_10 :
    stepCovered (layer 10) (layer 11) 5=true := by
  decide

private theorem layer_step (i : Nat) (hi : i<11) :
    stepCovered (layer i) (layer (i+1))
      (if i%2=0 then 5 else 4)=true := by
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact layer_step_0
  · exact layer_step_1
  · exact layer_step_2
  · exact layer_step_3
  · exact layer_step_4
  · exact layer_step_5
  · exact layer_step_6
  · exact layer_step_7
  · exact layer_step_8
  · exact layer_step_9
  · exact layer_step_10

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

private theorem path_layer
    (m : Nat) (f : Nat → FourEdgeState)
    (hseed : f 0=residualSeed)
    (hb : ∀ i, i≤m → FourEdgeBounded (f i))
    (hs : ∀ i, i<m → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 5 else 4)) :
    ∀ i, i≤11 → i≤m → encodeState (f i)∈layer i := by
  intro i
  induction i with
  | zero =>
      intro _hi _hm
      simp [hseed,residualSeed,encodeState,layer]
  | succ i ih =>
      intro hi hm
      have hi' : i<11 := by omega
      have hm' : i<m := by omega
      exact covered_step (layer i) (layer (i+1))
        (if i%2=0 then 5 else 4) (f i) (f (i+1))
        (layer_step i hi') (hb i (by omega)) (hb (i+1) hm)
        (ih (by omega) (by omega)) (hs i hm')

/-- No bounded alternating 5,4 path from this exact residual state has
eleven edges. No terminal predicate or actual-history premise is needed. -/
theorem residual_five_four_length_le_ten
    (m : Nat) (f : Nat → FourEdgeState)
    (hseed : f 0=residualSeed)
    (hb : ∀ i, i≤m → FourEdgeBounded (f i))
    (hs : ∀ i, i<m → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 5 else 4)) :
    m≤10 := by
  by_contra hm
  have hbad := path_layer m f hseed hb hs 11 (by omega) (by omega)
  simpa [layer] using hbad

/-- Every enumerated 3,4 suffix is checked against the unchanged terminal
predicate. The intermediate and terminal states are not suppressed. -/
private def noTerminalSuffix (xs : List Nat) : Bool :=
  xs.all (fun u =>
    (successorStates (decodeState u) 3).all (fun v =>
      (successorStates v 4).all (fun w =>
        decide (¬terminalState w))))

private theorem layer_suffix_0 :
    noTerminalSuffix (layer 0)=true := by
  decide

private theorem layer_suffix_2 :
    noTerminalSuffix (layer 2)=true := by
  decide

private theorem layer_suffix_4 :
    noTerminalSuffix (layer 4)=true := by
  decide

private theorem layer_suffix_6 :
    noTerminalSuffix (layer 6)=true := by
  decide

private theorem layer_suffix_8 :
    noTerminalSuffix (layer 8)=true := by
  decide

private theorem layer_suffix_10 :
    noTerminalSuffix (layer 10)=true := by
  decide

private theorem layer_suffix (i : Nat) (hi : i≤10) (he : i%2=0) :
    noTerminalSuffix (layer i)=true := by
  have hcases : i=0 ∨ i=2 ∨ i=4 ∨ i=6 ∨ i=8 ∨ i=10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact layer_suffix_0
  · exact layer_suffix_2
  · exact layer_suffix_4
  · exact layer_suffix_6
  · exact layer_suffix_8
  · exact layer_suffix_10

private theorem checked_suffix_excluded
    (xs : List Nat) (s t u : FourEdgeState)
    (hc : noTerminalSuffix xs=true)
    (hs : FourEdgeBounded s) (ht : FourEdgeBounded t)
    (hu : FourEdgeBounded u) (hm : encodeState s∈xs)
    (hthree : FourEdgeStep s t 3) (hfour : FourEdgeStep t u 4)
    (hend : terminalState u) : False := by
  unfold noTerminalSuffix at hc
  have row := List.all_eq_true.mp hc (encodeState s) hm
  have hnext : t∈successorStates (decodeState (encodeState s)) 3 := by
    rw [decodeState_encodeState s hs]
    exact bounded_step_mem_successorStates s t 3 ht hthree
  have middle := List.all_eq_true.mp row t hnext
  have hlast := bounded_step_mem_successorStates t u 4 hu hfour
  have hnot : ¬terminalState u :=
    of_decide_eq_true (List.all_eq_true.mp middle u hlast)
  exact hnot hend

private theorem even_prefix_suffix_excluded
    (m : Nat) (f : Nat → FourEdgeState) (heven : m%2=0)
    (hseed : f 0=residualSeed)
    (hb : ∀ i, i≤m+2 → FourEdgeBounded (f i))
    (hs : ∀ i, i<m → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 5 else 4))
    (hthree : FourEdgeStep (f m) (f (m+1)) 3)
    (hfour : FourEdgeStep (f (m+1)) (f (m+2)) 4)
    (hend : terminalState (f (m+2))) : False := by
  have hb' : ∀ i, i≤m → FourEdgeBounded (f i) := by
    intro i hi
    exact hb i (by omega)
  have hm := residual_five_four_length_le_ten m f hseed hb' hs
  have hmem := path_layer m f hseed hb' hs m (by omega) (by omega)
  exact checked_suffix_excluded (layer m) (f m) (f (m+1)) (f (m+2))
    (layer_suffix m hm heven) (hb m (by omega))
    (hb (m+1) (by omega)) (hb (m+2) (by omega))
    hmem hthree hfour hend

/-- The arbitrary odd-length residual interval contract: n+1 alternating
edges followed by labels3,4 cannot end in the exact RIGHT predicate.
The statement retains n>=3, all state bounds, the exact seed, and every
edge. It does not derive those hypotheses from an actual return. -/
theorem residual_odd_interval_path_impossible
    (n : Nat) (_hn : 3≤n) (hodd : n%2=1)
    (f : Nat → FourEdgeState)
    (hseed : f 0=residualSeed)
    (hb : ∀ i, i≤n+3 → FourEdgeBounded (f i))
    (hs : ∀ i, i<n+1 → FourEdgeStep (f i) (f (i+1))
      (if i%2=0 then 5 else 4))
    (hthree : FourEdgeStep (f (n+1)) (f (n+2)) 3)
    (hfour : FourEdgeStep (f (n+2)) (f (n+3)) 4)
    (hend : terminalState (f (n+3))) : False := by
  have heven : (n+1)%2=0 := by omega
  have hb' : ∀ i, i≤(n+1)+2 → FourEdgeBounded (f i) := by
    intro i hi
    exact hb i (by omega)
  have hthree' : FourEdgeStep (f (n+1)) (f ((n+1)+1)) 3 := by
    simpa only [Nat.add_assoc] using hthree
  have hfour' : FourEdgeStep (f ((n+1)+1)) (f ((n+1)+2)) 4 := by
    simpa only [Nat.add_assoc] using hfour
  have hend' : terminalState (f ((n+1)+2)) := by
    simpa only [Nat.add_assoc] using hend
  exact even_prefix_suffix_excluded (n+1) f heven hseed hb' hs
    hthree' hfour' hend'

end NeutralNineCap.EightBulkMarginTwoResidualCertificates

#print axioms NeutralNineCap.EightBulkMarginTwoResidualCertificates.residual_five_four_length_le_ten
#print axioms NeutralNineCap.EightBulkMarginTwoResidualCertificates.residual_odd_interval_path_impossible
