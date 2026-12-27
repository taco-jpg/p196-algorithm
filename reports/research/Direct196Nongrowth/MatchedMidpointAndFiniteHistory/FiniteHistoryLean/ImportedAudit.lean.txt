import P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness

example :
    0 < 1002004003009699159949359 ∧ 0 < 1030004003009699159942959 ∧
    1002004003009699159949359 ≠ 1030004003009699159942959 ∧
    1002004003009699159949359 ≠ 196 ∧ 1030004003009699159942959 ≠ 196 ∧
    (orbit 1002004003009699159949359 0 = 1002004003009699159949359 ∧
      orbit 1002004003009699159949359 1 = 10541503522978702163951360 ∧
      orbit 1002004003009699159949359 2 = 16857439643766624694465861 ∧
      orbit 1002004003009699159949359 3 = 33713889286433359387941722 ∧
      orbit 1002004003009699159949359 4 = 56428867681766827686773455 ∧
      orbit 1002004003009699159949359 5 = 111866636354633546363655920 ∧
      orbit 1002004003009699159949359 6 = 141422999999970000000324031 ∧
      orbit 1002004003009699159949359 7 = 271846000000049999999548172 ∧
      orbit 1002004003009699159949359 8 = 543691999999990000000196344 ∧
      orbit 1002004003009699159949359 9 = 987383000000089999999392689 ∧
      orbit 1002004003009699159949359 10 = 1973677000000069999999776478 ∧
      orbit 1002004003009699159949359 11 = 10720456999999670000007540269 ∧
      orbit 1002004003009699159949359 12 = 106925027000007369999972942970) ∧
    (orbit 1030004003009699159942959 0 = 1030004003009699159942959 ∧
      orbit 1030004003009699159942959 1 = 10622503522978702163943260 ∧
      orbit 1030004003009699159942959 2 = 16857439643766624694465861 ∧
      orbit 1030004003009699159942959 3 = 33713889286433359387941722 ∧
      orbit 1030004003009699159942959 4 = 56428867681766827686773455 ∧
      orbit 1030004003009699159942959 5 = 111866636354633546363655920 ∧
      orbit 1030004003009699159942959 6 = 141422999999970000000324031 ∧
      orbit 1030004003009699159942959 7 = 271846000000049999999548172 ∧
      orbit 1030004003009699159942959 8 = 543691999999990000000196344 ∧
      orbit 1030004003009699159942959 9 = 987383000000089999999392689 ∧
      orbit 1030004003009699159942959 10 = 1973677000000069999999776478 ∧
      orbit 1030004003009699159942959 11 = 10720456999999670000007540269 ∧
      orbit 1030004003009699159942959 12 = 106925027000007369999972942970) ∧
    orbit 1002004003009699159949359 2 = orbit 1030004003009699159942959 2 ∧
    orbit 1002004003009699159949359 12 = orbit 1030004003009699159942959 12 := two_positive_twelve_step_histories

example :
    (Canonical 1002004003009699159949359 digitsX0 25 ∧
    Admissible 25 qX0 ∧
    (List.range 25).map qX0 = [10,5,3,11,4,9,13,5,1,12,9,6,18,6,9,12,1,5,13,9,4,11,3,5,10] ∧
    (List.range 26).map (carry qX0) = [0,1,0,0,1,0,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,1,0,0,1] ∧
    (List.range 26).map (fun i => backCarry qX0 25 i) = [1,0,0,1,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,1,0,0,1,0]) ∧
    (Canonical 10541503522978702163951360 digitsW0 26 ∧
    Admissible 26 qW0 ∧
    (List.range 26).map qW0 = [1,6,8,5,6,14,3,9,6,4,2,16,15,15,16,2,4,6,9,3,14,6,5,8,6,1] ∧
    (List.range 27).map (carry qW0) = [0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 27).map (fun i => backCarry qW0 26 i) = [0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,0]) ∧
    (Canonical 16857439643766624694465861 digitsV 26 ∧
    Admissible 26 qV ∧
    (List.range 26).map qV = [2,12,16,10,13,8,7,18,12,8,5,13,12,12,13,5,8,12,18,7,8,13,10,16,12,2] ∧
    (List.range 27).map (carry qV) = [0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0] ∧
    (List.range 27).map (fun i => backCarry qV 26 i) = [0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,0,0]) ∧
    (Canonical 33713889286433359387941722 digitsS 26 ∧
    Admissible 26 qS ∧
    (List.range 26).map qS = [5,5,14,2,7,17,15,17,5,17,11,7,6,6,7,11,17,5,17,15,17,7,2,14,5,5] ∧
    (List.range 27).map (carry qS) = [0,0,0,1,0,0,1,1,1,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,0,0] ∧
    (List.range 27).map (fun i => backCarry qS 26 i) = [0,0,1,0,0,1,1,1,0,1,1,0,0,0,0,1,1,0,1,1,1,0,0,1,0,0,0]) ∧
    (Canonical 56428867681766827686773455 digitsM 26 ∧
    Admissible 26 qM ∧
    (List.range 26).map qM = [10,11,8,5,15,15,12,15,12,15,3,15,12,12,15,3,15,12,15,12,15,15,5,8,11,10] ∧
    (List.range 27).map (carry qM) = [0,1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1] ∧
    (List.range 27).map (fun i => backCarry qM 26 i) = [1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,0,0,1,1,0]) ∧
    (Canonical 111866636354633546363655920 digitsK 27 ∧
    Admissible 27 qK ∧
    (List.range 27).map qK = [1,3,10,13,11,12,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,12,11,13,10,3,1] ∧
    (List.range 28).map (carry qK) = [0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,0,0] ∧
    (List.range 28).map (fun i => backCarry qK 27 i) = [0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0]) ∧
    (Canonical 141422999999970000000324031 digitsJ 27 ∧
    Admissible 27 qJ ∧
    (List.range 27).map qJ = [2,7,1,8,4,5,9,9,9,9,9,9,9,14,9,9,9,9,9,9,9,5,4,8,1,7,2] ∧
    (List.range 28).map (carry qJ) = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0] ∧
    (List.range 28).map (fun i => backCarry qJ 27 i) = [0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) ∧
    (Canonical 271846000000049999999548172 digitsC 27 ∧
    Admissible 27 qC ∧
    (List.range 27).map qC = [4,14,2,16,8,11,9,9,9,9,9,9,9,8,9,9,9,9,9,9,9,11,8,16,2,14,4] ∧
    (List.range 28).map (carry qC) = [0,0,1,0,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,0,1,0] ∧
    (List.range 28).map (fun i => backCarry qC 27 i) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,0,0]) ∧
    (Canonical 543691999999990000000196344 digitsB 27 ∧
    Admissible 27 qB ∧
    (List.range 27).map qB = [9,8,6,12,18,2,9,9,9,9,9,9,9,18,9,9,9,9,9,9,9,2,18,12,6,8,9] ∧
    (List.range 28).map (carry qB) = [0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,0,0] ∧
    (List.range 28).map (fun i => backCarry qB 27 i) = [0,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0]) ∧
    (Canonical 987383000000089999999392689 digitsF 27 ∧
    Admissible 27 qF ∧
    (List.range 27).map qF = [18,16,13,5,17,6,9,9,9,9,9,9,9,16,9,9,9,9,9,9,9,6,17,5,13,16,18] ∧
    (List.range 28).map (carry qF) = [0,1,1,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,0,1,1,1] ∧
    (List.range 28).map (fun i => backCarry qF 27 i) = [1,1,1,0,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,1,1,1,0]) ∧
    (Canonical 1973677000000069999999776478 digitsA 28 ∧
    Admissible 28 qA ∧
    (List.range 28).map qA = [9,16,11,9,13,14,16,9,9,9,9,9,9,6,6,9,9,9,9,9,9,16,14,13,9,11,16,9] ∧
    (List.range 29).map (carry qA) = [0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1] ∧
    (List.range 29).map (fun i => backCarry qA 28 i) = [1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0]) ∧
    (Canonical 10720456999999670000007540269 digitsE 29 ∧
    Admissible 29 qE ∧
    (List.range 29).map qE = [10,6,9,2,4,9,12,6,9,9,9,9,9,16,12,16,9,9,9,9,9,6,12,9,4,2,9,6,10] ∧
    (List.range 30).map (carry qE) = [0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,1,1,0,0,0,0,1] ∧
    (List.range 30).map (fun i => backCarry qE 29 i) = [1,0,0,0,0,1,1,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0]) ∧
    (Canonical 106925027000007369999972942970 digitsD 30 ∧
    Admissible 30 qD ∧
    (List.range 30).map qD = [1,7,15,11,6,14,2,9,16,9,9,9,9,6,10,10,6,9,9,9,9,16,9,2,14,6,11,15,7,1] ∧
    (List.range 31).map (carry qD) = [0,0,0,1,1,0,1,0,0,1,1,1,1,1,0,1,1,0,0,0,0,0,1,1,0,1,0,1,1,0,0] ∧
    (List.range 31).map (fun i => backCarry qD 30 i) = [0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,1,0,1,1,1,1,1,0,0,1,0,1,1,0,0,0]) ∧
    (Canonical 1030004003009699159942959 digitsX1 25 ∧
    Admissible 25 qX1 ∧
    (List.range 25).map qX1 = [10,5,12,2,4,9,13,5,1,12,9,6,18,6,9,12,1,5,13,9,4,2,12,5,10] ∧
    (List.range 26).map (carry qX1) = [0,1,0,1,0,0,0,1,0,0,1,1,0,1,0,0,1,0,0,1,1,0,0,1,0,1] ∧
    (List.range 26).map (fun i => backCarry qX1 25 i) = [1,0,1,0,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,0,1,0,1,0]) ∧
    (Canonical 10622503522978702163943260 digitsW1 26 ∧
    Admissible 26 qW1 ∧
    (List.range 26).map qW1 = [1,6,8,5,6,14,3,9,6,4,2,16,15,15,16,2,4,6,9,3,14,6,5,8,6,1] ∧
    (List.range 27).map (carry qW1) = [0,0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0] ∧
    (List.range 27).map (fun i => backCarry qW1 26 i) = [0,0,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,0]) := complete_thirteen_row_realization

example :
    (List.range 6).map qX0 = [10,5,3,11,4,9] ∧
    (List.range 6).map qX1 = [10,5,12,2,4,9] ∧
    (List.range 6).map qW0 = [1,6,8,5,6,14] ∧
    (List.range 6).map qV = [2,12,16,10,13,8] ∧
    (List.range 6).map qS = [5,5,14,2,7,17] ∧
    (List.range 6).map qM = [10,11,8,5,15,15] ∧
    (List.range 7).map qK = [1,3,10,13,11,12,9] ∧
    (List.range 7).map qJ = [2,7,1,8,4,5,9] ∧
    (List.range 7).map qC = [4,14,2,16,8,11,9] ∧
    (List.range 7).map qB = [9,8,6,12,18,2,9] ∧
    (List.range 7).map qF = [18,16,13,5,17,6,9] ∧
    (List.range 12).map qD = [1,7,15,11,6,14,2,9,16,9,9,9] ∧
    [carry qX0 25,carry qW0 26,carry qV 26,carry qS 26,carry qM 26,carry qK 27,carry qJ 27,carry qC 27,carry qB 27,carry qF 27,carry qA 28,carry qE 29] = [1,0,0,0,1,0,0,0,0,1,1,1] ∧
    carry qX1 25 = 1 ∧
    qM 6 = 12 ∧
    qM 7 = 15 ∧
    qF 5 = 6 ∧
    qK 5 = 12 ∧
    qD 5 = 14 ∧
    (∀ i, 7 ≤ i → i < 13 → qK i = 9) ∧
    qK 13 ≠ 9 ∧
    qK 13 = 6 ∧
    qJ 13 = 14 ∧
    qC 13 = 8 ∧
    qB 13 = 18 ∧
    qF 13 = 16 ∧
    2*13 = 26 ∧
    13 < 26-5 := retained_group_three_center_first_exit

#check @P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness.two_positive_twelve_step_histories
#print axioms P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness.two_positive_twelve_step_histories
#check @P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness.complete_thirteen_row_realization
#print axioms P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness.complete_thirteen_row_realization
#check @P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness.retained_group_three_center_first_exit
#print axioms P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness.retained_group_three_center_first_exit
