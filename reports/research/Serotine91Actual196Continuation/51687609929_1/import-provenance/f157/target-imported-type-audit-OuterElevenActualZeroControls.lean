import P196.Actual196NongrowthAdjacency.OuterElevenActualZeroControls

open Lychrel196 DecimalDigits
open P196.Actual196NongrowthAdjacency.OuterElevenActualZeroControls

example :
    (List.range 8).map (fun j => orbit 196 (9 + j)) =
      [10755470, 18211171, 35322452, 60744805, 111589511, 227574622, 454050344, 897100798] ∧
    (
      Canonical (orbit 196 (9 + 0)) (digits (orbit 196 (9 + 0))) 8 ∧
      Canonical (orbit 196 (9 + 1)) (digits (orbit 196 (9 + 1))) 8 ∧
      Canonical (orbit 196 (9 + 2)) (digits (orbit 196 (9 + 2))) 8 ∧
      Canonical (orbit 196 (9 + 3)) (digits (orbit 196 (9 + 3))) 8 ∧
      Canonical (orbit 196 (9 + 4)) (digits (orbit 196 (9 + 4))) 9 ∧
      Canonical (orbit 196 (9 + 5)) (digits (orbit 196 (9 + 5))) 9 ∧
      Canonical (orbit 196 (9 + 6)) (digits (orbit 196 (9 + 6))) 9 ∧
      Canonical (orbit 196 (9 + 7)) (digits (orbit 196 (9 + 7))) 9) ∧
    [
      carry (columnSum (digits (orbit 196 (9 + 0))) 8) 8,
      carry (columnSum (digits (orbit 196 (9 + 1))) 8) 8,
      carry (columnSum (digits (orbit 196 (9 + 2))) 8) 8,
      carry (columnSum (digits (orbit 196 (9 + 3))) 8) 8,
      carry (columnSum (digits (orbit 196 (9 + 4))) 9) 9,
      carry (columnSum (digits (orbit 196 (9 + 5))) 9) 9,
      carry (columnSum (digits (orbit 196 (9 + 6))) 9) 9] = [0, 0, 0, 1, 0, 0, 0] ∧
    (List.range 4).map (columnSum (digits (orbit 196 (9 + 0))) 8) =
      [1, 7, 11, 10] ∧
    (List.range 4).map (columnSum (digits (orbit 196 (9 + 3))) 8) =
      [11, 0, 15, 8] ∧
    (List.range 4).map (columnSum (digits (orbit 196 (9 + 6))) 9) =
      [8, 9, 7, 0] ∧
    (∀ i : Nat, i < 4 → columnSum (digits (orbit 196 (9 + 6))) 9 i ≤ 9) ∧
    ¬ Palindrome (orbit 196 (9 + 7)) ∧
    (∀ j : Nat, j < 8 →
      orbit 196 (9 + j) % 3 ≠ 0 ∧ orbit 196 (9 + j) % 11 = 0) := actual196_second_zero_at_9

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenActualZeroControls.actual196_second_zero_at_9

example :
    (List.range 8).map (fun j => orbit 196 (422 + j)) =
      [1074134825755280586944808767973564989271642663501375122429942297525626004066919496984709398050049803917380784018671399526525803248933121573215366246063099355478866819448586171557529531370, 1805494083306997445393995456719104892878069298625126335828365382781885935835024367821902487450558742992277733215275405791783725748175337304269028707792994009276544903945436997132813846071, 3511977265624993790887089913448109885855147508249163671546840656653860981560147745544894966001106585083565367420660801673656561386460673519537958316575978028453090897880884993166618791152, 6023955432238988671775070816996318681611286105608317432193672313217622062220395381198700822012113280068020844831312692357223121872912437138966015732161867046896290705761858987432246582305, 11056811854586887253450141743982726363223661212306634774386453526445155024351779861407301645124215560146932680761535294624346254636824784277031032553323735183892471411533627885754592175511, 22613941400345759886961559173820880095559184225383883517250098790787804277868488485371408196366370170517349578476877349778808790105172527937352249185560097912827185516968906754300404040522, 45117981800691520873923117346642859102117378450757856044400208571675598655735976079742915303732739350934708066963754590657518579110444066775704497381119106715664381033937802508600818972144, 89245963601372041747856135693294619293235757891515622088801406153251208201472942160486820697456469702859505134917510280215136159310888132651409984752239302540328752166875605028201637943298] ∧
    (
      Canonical (orbit 196 (422 + 0)) (digits (orbit 196 (422 + 0))) 187 ∧
      Canonical (orbit 196 (422 + 1)) (digits (orbit 196 (422 + 1))) 187 ∧
      Canonical (orbit 196 (422 + 2)) (digits (orbit 196 (422 + 2))) 187 ∧
      Canonical (orbit 196 (422 + 3)) (digits (orbit 196 (422 + 3))) 187 ∧
      Canonical (orbit 196 (422 + 4)) (digits (orbit 196 (422 + 4))) 188 ∧
      Canonical (orbit 196 (422 + 5)) (digits (orbit 196 (422 + 5))) 188 ∧
      Canonical (orbit 196 (422 + 6)) (digits (orbit 196 (422 + 6))) 188 ∧
      Canonical (orbit 196 (422 + 7)) (digits (orbit 196 (422 + 7))) 188) ∧
    [
      carry (columnSum (digits (orbit 196 (422 + 0))) 187) 187,
      carry (columnSum (digits (orbit 196 (422 + 1))) 187) 187,
      carry (columnSum (digits (orbit 196 (422 + 2))) 187) 187,
      carry (columnSum (digits (orbit 196 (422 + 3))) 187) 187,
      carry (columnSum (digits (orbit 196 (422 + 4))) 188) 188,
      carry (columnSum (digits (orbit 196 (422 + 5))) 188) 188,
      carry (columnSum (digits (orbit 196 (422 + 6))) 188) 188] = [0, 0, 0, 1, 0, 0, 0] ∧
    (List.range 4).map (columnSum (digits (orbit 196 (422 + 0))) 187) =
      [1, 7, 10, 5] ∧
    (List.range 4).map (columnSum (digits (orbit 196 (422 + 3))) 187) =
      [11, 0, 5, 5] ∧
    (List.range 4).map (columnSum (digits (orbit 196 (422 + 6))) 188) =
      [8, 9, 2, 3] ∧
    (∀ i : Nat, i < 4 → columnSum (digits (orbit 196 (422 + 6))) 188 i ≤ 9) ∧
    ¬ Palindrome (orbit 196 (422 + 7)) ∧
    (∀ j : Nat, j < 8 →
      orbit 196 (422 + j) % 3 ≠ 0 ∧ orbit 196 (422 + j) % 11 = 0) := actual196_second_zero_at_422

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenActualZeroControls.actual196_second_zero_at_422

