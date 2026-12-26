import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part010

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_044 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1325 : H 5 4 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1336 : L 13 3 ∈ ([1] : List Nat))
    (h1338 : A 13 4 ∈ ([9,10,11,14,15,16] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat))
    (h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat))
    (h1345 : A 12 4 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat))
    (h1349 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1364 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h1367 : A 6 4 ∈ ([17] : List Nat))
    (h1368 : H 6 4 ∈ ([1] : List Nat))
    (h1369 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1370 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h1371 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h1373 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat))
    (h1377 : A 2 3 ∈ ([5] : List Nat))
    (h1378 : H 2 3 ∈ ([0] : List Nat))
    (h1379 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat))
    (h1383 : A 0 4 ∈ ([12] : List Nat))
    (h1384 : A 1 4 ∈ ([2,3,4,7,8,9] : List Nat))
    (h1385 : A 0 5 ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat))
    (h1386 : H 1 4 ∈ ([0] : List Nat))
    (h1387 : L 4 2 ∈ ([0] : List Nat)) : False := by
  have h1388 : A 4 3 ∈ ([2,3] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_233 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h455 (by simpa only [he] using h1387)
    exact hs
  have h1389 : A 4 3 ∈ ([3] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_234 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h401 h1387 h1388 h424 (by simpa only [he] using h405)
    exact hs
  have h1390 : H 4 3 ∈ ([0] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h1389 h424
    simpa only [he] using hs
  have h1391 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_236 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1389 h495 h1390 (by simpa only [he] using h497)
    exact hs
  have h1392 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_237 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1391 h1364 (by simpa only [he] using h1363)
    exact hs
  have h1393 : A 3 3 ∈ ([11] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_238 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h1389)
    exact hs
  have h1394 : L 3 3 ∈ ([0] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_239 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h1389)
    exact hs
  have h1395 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_240 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h494 h453 (by simpa only [he] using h1391)
    exact hs
  have h1396 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_241 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1329 (by simpa only [he] using h1392)
    exact hs
  have h1397 : A 2 4 ∈ ([5,6,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_242 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h1379 h1378 (by simpa only [he] using h1393)
    exact hs
  have h1398 : A 3 4 ∈ ([3,8] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_243 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h1395 (by simpa only [he] using h1394)
    exact hs
  have h1399 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_244 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1397 (by simpa only [he] using h1398)
    exact hs
  have h1400 : A 3 4 ∈ ([8] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_245 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h1397 (by simpa only [he] using h1398)
    simpa only [he] using hs
  have h1401 : H 3 4 ∈ ([0] : List Nat) := by
    have he : H 3 4 = (((A 3 4)+(H 3 3))/10) := r.high 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_246 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1400 h453
    simpa only [he] using hs
  have h1402 : A 4 4 ∈ ([17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1400 h453 (by simpa only [he] using h1391)
    simpa only [he] using hs
  have h1403 : A 3 5 ∈ ([0,4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_247 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h1399 (by simpa only [he] using h1396)
    simpa only [he] using hs
  have h1404 : A 1 4 ∈ ([2,3,7,8] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_248 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1384 h480 (by simpa only [he] using h1397)
    exact hs
  have h1405 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_249 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h1386 (by simpa only [he] using h1399)
    exact hs
  have h1406 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h1402
    simpa only [he] using hs
  have h1407 : A 4 4 ∈ ([17] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_250 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1389 h1406 h1402 h1390 (by simpa only [he] using h497)
    exact hs
  have h1408 : H 4 4 ∈ ([1] : List Nat) := by
    have he : H 4 4 = (((A 4 4)+(H 4 3))/10) := r.high 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_217 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h1407 h1390
    simpa only [he] using hs
  have h1409 : A 4 5 ∈ ([0,9,10] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_251 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h1407 h1392 h1408 (by simpa only [he] using h1363)
    exact hs
  have h1410 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_252 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1383 h1385 h492 (by simpa only [he] using h1404)
    exact hs
  have h1411 : L 3 4 ∈ ([0] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h1400 h453 (by simpa only [he] using h1407)
    exact hs
  have h1412 : A 3 5 ∈ ([0,4,5,9] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_253 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h1403 (by simpa only [he] using h1411)
    exact hs
  have h1413 : H 3 5 ∈ ([0] : List Nat) := by
    have he : H 3 5 = (((A 3 5)+(H 3 4))/10) := r.high 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_254 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1412 h1401
    simpa only [he] using hs
  have cases44 : L 10 2=0 ∨ L 10 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h208
  rcases cases44 with hc44_0 | hc44_1
  ·
    have h1414 : L 10 2 ∈ ([0] : List Nat) := by simpa using hc44_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_045 A L H r h228 h240 h260 h378 h381 h436 h438 h461 h1314 h1315 h1316 h1317 h1319 h1322 h1326 h1327 h1343 h1344 h1348 h1371 h1414
  ·
    have h1498 : L 10 2 ∈ ([1] : List Nat) := by simpa using hc44_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_048 A L H r h49 h240 h260 h328 h378 h381 h436 h438 h445 h461 h471 h473 h480 h492 h511 h1289 h1298 h1299 h1300 h1301 h1302 h1314 h1315 h1316 h1317 h1319 h1325 h1326 h1327 h1333 h1336 h1338 h1343 h1344 h1345 h1348 h1349 h1363 h1367 h1368 h1369 h1370 h1371 h1373 h1377 h1378 h1383 h1386 h1393 h1397 h1399 h1400 h1401 h1404 h1405 h1407 h1408 h1409 h1410 h1411 h1412 h1413 h1498

theorem node_185 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h1377 : A 2 3 ∈ ([5] : List Nat))
    (h1378 : H 2 3 ∈ ([0] : List Nat))
    (h1379 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat))
    (h3851 : L 4 2 ∈ ([1] : List Nat)) : False := by
  have h3852 : A 4 3 ∈ ([12] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_316 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h455 (by simpa only [he] using h3851)
    exact hs
  have h3853 : H 4 3 ∈ ([1] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_066 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h3852 h424
    simpa only [he] using hs
  have h3854 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_317 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h3852 h495 h3853 (by simpa only [he] using h497)
    exact hs
  have h3856 : A 3 3 ∈ ([15] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_318 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h3852)
    exact hs
  have h3857 : L 3 3 ∈ ([1] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_319 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h454 h423 (by simpa only [he] using h3852)
    exact hs
  have h3858 : A 3 4 ∈ ([3,8,13,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_240 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h494 h453 (by simpa only [he] using h3854)
    exact hs
  have h3860 : L 2 3 ∈ ([1] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_320 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h1379 h1378 (by simpa only [he] using h3856)
    exact hs
  have h3861 : A 2 4 ∈ ([9] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_321 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h1379 h1378 (by simpa only [he] using h3856)
    exact hs
  have h3862 : A 3 4 ∈ ([13,18] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_322 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h3858 (by simpa only [he] using h3857)
    exact hs
  have h3863 : L 2 4 ∈ ([0] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_323 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3861 (by simpa only [he] using h3862)
    exact hs
  have h3866 : False := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h3861 h3863 (by simpa only [he] using h3860)
    exact hs
  exact h3866

theorem node_043 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1325 : H 5 4 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1336 : L 13 3 ∈ ([1] : List Nat))
    (h1338 : A 13 4 ∈ ([9,10,11,14,15,16] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat))
    (h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat))
    (h1345 : A 12 4 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat))
    (h1349 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1364 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h1367 : A 6 4 ∈ ([17] : List Nat))
    (h1368 : H 6 4 ∈ ([1] : List Nat))
    (h1369 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1370 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h1371 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h1373 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat))
    (h1375 : L 2 2 ∈ ([0] : List Nat)) : False := by
  have h1376 : A 2 3 ∈ ([4,5] : List Nat) := by
    have he : L 2 2 = (((A 2 3)+(L 2 3))/10) := r.low 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_222 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h422 (by simpa only [he] using h1375)
    exact hs
  have h1377 : A 2 3 ∈ ([5] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_223 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h1375 h1376 h421 (by simpa only [he] using h402)
    exact hs
  have h1378 : H 2 3 ∈ ([0] : List Nat) := by
    have he : H 2 3 = (((A 2 3)+(H 2 2))/10) := r.high 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_224 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h1377 h421
    simpa only [he] using hs
  have h1379 : A 2 4 ∈ ([4,5,6,9,14,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_225 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h1377 h482 h1378 (by simpa only [he] using h454)
    exact hs
  have h1380 : A 1 3 ∈ ([2] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_226 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h1377)
    exact hs
  have h1381 : L 1 3 ∈ ([0] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_227 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h1377)
    exact hs
  have h1382 : A 1 4 ∈ ([2,3,4,7,8,9,12,13,14,17] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_228 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h493 h480 (by simpa only [he] using h1379)
    exact hs
  have h1383 : A 0 4 ∈ ([12] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_229 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h477 h478 h491 h489 (by simpa only [he] using h1380)
    exact hs
  have h1384 : A 1 4 ∈ ([2,3,4,7,8,9] : List Nat) := by
    have he : L 1 3 = (((A 1 4)+(L 1 4))/10) := r.low 1 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_230 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h1382 (by simpa only [he] using h1381)
    exact hs
  have h1385 : A 0 5 ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_231 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h1383 h492 (by simpa only [he] using h1384)
    exact hs
  have h1386 : H 1 4 ∈ ([0] : List Nat) := by
    have he : H 1 4 = (((A 1 4)+(H 1 3))/10) := r.high 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_232 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h1384 h480
    simpa only [he] using hs
  have cases43 : L 4 2=0 ∨ L 4 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h88
  rcases cases43 with hc43_0 | hc43_1
  ·
    have h1387 : L 4 2 ∈ ([0] : List Nat) := by simpa using hc43_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_044 A L H r h49 h208 h228 h240 h260 h328 h378 h381 h401 h405 h423 h424 h436 h438 h445 h453 h454 h455 h461 h471 h473 h480 h492 h494 h495 h497 h511 h1289 h1298 h1299 h1300 h1301 h1302 h1314 h1315 h1316 h1317 h1319 h1322 h1325 h1326 h1327 h1329 h1333 h1336 h1338 h1343 h1344 h1345 h1348 h1349 h1363 h1364 h1367 h1368 h1369 h1370 h1371 h1373 h1377 h1378 h1379 h1383 h1384 h1385 h1386 h1387
  ·
    have h3851 : L 4 2 ∈ ([1] : List Nat) := by simpa using hc43_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_185 A L H r h423 h424 h453 h454 h455 h494 h495 h497 h1377 h1378 h1379 h3851

theorem node_186 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat))
    (h1364 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat))
    (h3867 : L 2 2 ∈ ([1] : List Nat)) : False := by
  have h3868 : A 2 3 ∈ ([14,15] : List Nat) := by
    have he : L 2 2 = (((A 2 3)+(L 2 3))/10) := r.low 2 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_324 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ h422 (by simpa only [he] using h3867)
    exact hs
  have h3869 : A 2 3 ∈ ([14] : List Nat) := by
    have he : A 3 2 = (((A 2 2)+(L 2 2))%10+((A 2 3)+(H 2 2))%10) := r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_325 ⟨A 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).1)⟩ ⟨L 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1)⟩ ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h397 h3867 h3868 h421 (by simpa only [he] using h402)
    exact hs
  have h3870 : H 2 3 ∈ ([1] : List Nat) := by
    have he : H 2 3 = (((A 2 3)+(H 2 2))/10) := r.high 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_326 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨H 2 2,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.2)⟩ h3869 h421
    simpa only [he] using hs
  have h3871 : A 2 4 ∈ ([4,5,6,14,15,16] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_327 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3869 h482 h3870 (by simpa only [he] using h454)
    exact hs
  have h3872 : A 3 3 ∈ ([10,11] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_328 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3869 h482 h3870 (by simpa only [he] using h454)
    simpa only [he] using hs
  have h3873 : A 3 4 ∈ ([4,7,8,9,12,13,14] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_329 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3871 (by simpa only [he] using h494)
    simpa only [he] using hs
  have h3874 : A 4 3 ∈ ([2,3] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_330 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h3872 h423 (by simpa only [he] using h455)
    simpa only [he] using hs
  have h3875 : L 4 2 ∈ ([0] : List Nat) := by
    have he : L 4 2 = (((A 4 3)+(L 4 3))/10) := r.low 4 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_331 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ h3874
    simpa only [he] using hs
  have h3876 : A 4 3 ∈ ([3] : List Nat) := by
    have he : A 5 2 = (((A 4 2)+(L 4 2))%10+((A 4 3)+(H 4 2))%10) := r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_234 ⟨A 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).1)⟩ ⟨L 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1)⟩ ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h401 h3875 h3874 h424 (by simpa only [he] using h405)
    exact hs
  have h3877 : H 4 3 ∈ ([0] : List Nat) := by
    have he : H 4 3 = (((A 4 3)+(H 4 2))/10) := r.high 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨H 4 2,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.2)⟩ h3876 h424
    simpa only [he] using hs
  have h3878 : A 4 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_236 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h3876 h495 h3877 (by simpa only [he] using h497)
    exact hs
  have h3879 : A 4 5 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_237 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h3878 h1364 (by simpa only [he] using h1363)
    exact hs
  have h3880 : A 1 3 ∈ ([6] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_332 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h3869)
    exact hs
  have h3881 : L 1 3 ∈ ([1] : List Nat) := by
    have he : A 2 3 = (((A 1 3)+(L 1 3))%10+((A 1 3)+(H 1 2))%10) := r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_333 ⟨A 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).1)⟩ ⟨L 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.1)⟩ ⟨H 1 2,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 2).2.2)⟩ h450 h418 (by simpa only [he] using h3869)
    exact hs
  have h3882 : A 1 4 ∈ ([2,3,7,8,12,13,17] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_334 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h493 h480 (by simpa only [he] using h3871)
    exact hs
  have h3883 : A 3 3 ∈ ([11] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_335 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h3872 h423 (by simpa only [he] using h3876)
    exact hs
  have h3884 : L 3 3 ∈ ([0] : List Nat) := by
    have he : A 4 3 = (((A 3 3)+(L 3 3))%10+((A 3 3)+(H 3 2))%10) := r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_336 ⟨A 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).1)⟩ ⟨L 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.1)⟩ ⟨H 3 2,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 2).2.2)⟩ h3872 h423 (by simpa only [he] using h3876)
    exact hs
  have h3885 : A 3 4 ∈ ([8,13] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_337 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h3873 h453 (by simpa only [he] using h3878)
    exact hs
  have h3886 : A 3 5 ∈ ([0,4,5,9,10,14,15] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_241 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h1329 (by simpa only [he] using h3879)
    exact hs
  have h3887 : A 0 4 ∈ ([16] : List Nat) := by
    have he : A 1 3 = (((A 0 3)+(L 0 3))%10+((A 0 4)+(H 0 3))%10) := r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_338 ⟨A 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).1)⟩ ⟨L 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.1)⟩ ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨H 0 3,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 3).2.2)⟩ h477 h478 h491 h489 (by simpa only [he] using h3880)
    exact hs
  have h3888 : A 1 4 ∈ ([12,13,17] : List Nat) := by
    have he : L 1 3 = (((A 1 4)+(L 1 4))/10) := r.low 1 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_339 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ h3882 (by simpa only [he] using h3881)
    exact hs
  have h3889 : A 0 5 ∈ ([4,5,6,14,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_340 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h3887 h492 (by simpa only [he] using h3888)
    exact hs
  have h3890 : A 1 4 ∈ ([12,13] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_341 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h3887 h492 (by simpa only [he] using h3888)
    simpa only [he] using hs
  have h3891 : H 1 4 ∈ ([1] : List Nat) := by
    have he : H 1 4 = (((A 1 4)+(H 1 3))/10) := r.high 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_342 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h3890 h480
    simpa only [he] using hs
  have h3892 : A 2 4 ∈ ([4,5,6] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_343 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h3890 h480 (by simpa only [he] using h3871)
    simpa only [he] using hs
  have h3893 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_344 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3869 h3892 h3870 (by simpa only [he] using h3883)
    exact hs
  have h3894 : A 3 4 ∈ ([8] : List Nat) := by
    have he : L 3 3 = (((A 3 4)+(L 3 4))/10) := r.low 3 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_345 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ h3885 (by simpa only [he] using h3884)
    exact hs
  have h3895 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_346 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3893 (by simpa only [he] using h3894)
    exact hs
  have h3897 : A 4 4 ∈ ([17,18] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h3894 h453 (by simpa only [he] using h3878)
    simpa only [he] using hs
  have h3898 : A 3 5 ∈ ([0,4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_247 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3895 (by simpa only [he] using h3886)
    simpa only [he] using hs
  have h3899 : A 1 5 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_347 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3889
    simpa only [he] using hs
  have h3900 : A 1 5 ∈ ([4,5,6,9,10,11,14,15,16] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_348 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3899 h3891 (by simpa only [he] using h3895)
    exact hs
  have h3901 : L 2 3 ∈ ([0] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_349 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h3893
    simpa only [he] using hs
  have h3902 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_350 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3893 h3870
    simpa only [he] using hs
  have h3903 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_351 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h3869 h3901 h3893 h3870 (by simpa only [he] using h3883)
    exact hs
  have h3904 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3903 h3895 h3902 (by simpa only [he] using h3894)
    exact hs
  have h3905 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h3897
    simpa only [he] using hs
  have h3906 : A 4 4 ∈ ([17] : List Nat) := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_250 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h3876 h3905 h3897 h3877 (by simpa only [he] using h497)
    exact hs
  have h3909 : A 3 5 ∈ ([4,5,9,10] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_352 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3904 (by simpa only [he] using h3898)
    simpa only [he] using hs
  have h3910 : A 1 5 ∈ ([5,10,15] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_353 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3900 h3891 (by simpa only [he] using h3904)
    exact hs
  have h3911 : A 1 4 ∈ ([13] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_354 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h3890 h480 (by simpa only [he] using h3903)
    exact hs
  have h3912 : L 1 4 ∈ ([0] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_355 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h3890 h480 (by simpa only [he] using h3903)
    exact hs
  have h3913 : L 3 4 ∈ ([0] : List Nat) := by
    have he : A 4 4 = (((A 3 4)+(L 3 4))%10+((A 3 4)+(H 3 3))%10) := r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).1)⟩ ⟨L 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.1)⟩ ⟨H 3 3,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 3).2.2)⟩ h3894 h453 (by simpa only [he] using h3906)
    exact hs
  have h3914 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_356 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h3909 (by simpa only [he] using h3913)
    exact hs
  have h3916 : A 1 5 ∈ ([5] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_357 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h3910 (by simpa only [he] using h3912)
    exact hs
  have h3917 : H 1 5 ∈ ([0] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_358 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3916 h3891
    simpa only [he] using hs
  have h3918 : A 2 5 ∈ ([11,12] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_359 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3916 h3891 (by simpa only [he] using h3904)
    simpa only [he] using hs
  have h3919 : A 0 5 ∈ ([5,6,15,16] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_360 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h3887 h3889 h492 (by simpa only [he] using h3911)
    exact hs
  have h3920 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_361 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3918 (by simpa only [he] using h3914)
    exact hs
  have h3922 : A 0 5 ∈ ([5,15] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_362 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3919 (by simpa only [he] using h3916)
    exact hs
  have h3923 : L 0 5 ∈ ([0] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_363 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3919 (by simpa only [he] using h3916)
    exact hs
  have h3924 : A 0 6 ∈ ([0,9,10] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_364 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3919 (by simpa only [he] using h3916)
    exact hs
  have h3925 : L 2 4 ∈ ([1] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_365 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h3918
    simpa only [he] using hs
  have h3926 : A 2 5 ∈ ([11] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_366 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3903 h3925 h3918 h3902 (by simpa only [he] using h3894)
    exact hs
  have h3927 : H 2 5 ∈ ([1] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_076 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h3926 h3902
    simpa only [he] using hs
  have h3928 : L 0 4 ∈ ([1] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_367 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h3887 h3922 h492 (by simpa only [he] using h3911)
    exact hs
  have h3929 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_368 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h3926 h3920 h3927 (by simpa only [he] using h3914)
    exact hs
  have h3932 : A 0 6 ∈ ([0,9] : List Nat) := by
    have he : L 0 5 = (((A 0 6)+(L 0 6))/10) := r.low 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_369 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h3924 (by simpa only [he] using h3923)
    exact hs
  have h3933 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_370 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h3916 h3891 (by simpa only [he] using h3926)
    exact hs
  have h3934 : A 0 5 ∈ ([15] : List Nat) := by
    have he : L 0 4 = (((A 0 5)+(L 0 5))/10) := r.low 0 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_371 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ h3922 h3923 (by simpa only [he] using h3928)
    exact hs
  have h3935 : A 1 6 ∈ ([0,1,3,5,6,8,10,11,13,15,16,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_372 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h3917 (by simpa only [he] using h3929)
    exact hs
  have h3936 : A 1 6 ∈ ([0,1,3,5,6,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_142 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h3935 (by simpa only [he] using h3933)
    exact hs
  have h3937 : H 0 5 ∈ ([1] : List Nat) := by
    have he : H 0 5 = (((A 0 5)+(H 0 4))/10) := r.high 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_373 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h3934 h492
    simpa only [he] using hs
  have h3939 : A 0 6 ∈ ([9] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_374 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3934 h3923 h3932 h3937 (by simpa only [he] using h3916)
    exact hs
  have h3940 : H 0 6 ∈ ([1] : List Nat) := by
    have he : H 0 6 = (((A 0 6)+(H 0 5))/10) := r.high 0 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h3939 h3937
    simpa only [he] using hs
  have h3941 : L 0 6 ∈ ([0] : List Nat) := by
    have he : L 0 5 = (((A 0 6)+(L 0 6))/10) := r.low 0 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ h3939 (by simpa only [he] using h3923)
    exact hs
  have h3942 : False := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_375 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h3939 h3941 h3940 (by simpa only [he] using h3936)
    exact hs
  exact h3942

theorem node_042 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1306 : A 7 3 ∈ ([10] : List Nat))
    (h1307 : A 6 4 ∈ ([7,8,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h1325 : H 5 4 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1328 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1331 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1336 : L 13 3 ∈ ([1] : List Nat))
    (h1338 : A 13 4 ∈ ([9,10,11,14,15,16] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat))
    (h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat))
    (h1345 : A 12 4 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat))
    (h1349 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h1363 : A 5 4 ∈ ([8] : List Nat)) : False := by
  have h1364 : A 4 5 ∈ ([0,1,2,7,8,9,10,11,12,17,18] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_213 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h1324 (by simpa only [he] using h1363)
    exact hs
  have h1365 : A 6 4 ∈ ([17,18] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h1363 h485 (by simpa only [he] using h1307)
    simpa only [he] using hs
  have h1366 : L 6 3 ∈ ([1] : List Nat) := by
    have he : L 6 3 = (((A 6 4)+(L 6 4))/10) := r.low 6 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ h1365
    simpa only [he] using hs
  have h1367 : A 6 4 ∈ ([17] : List Nat) := by
    have he : A 7 3 = (((A 6 3)+(L 6 3))%10+((A 6 4)+(H 6 3))%10) := r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_216 ⟨A 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).1)⟩ ⟨L 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.1)⟩ ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h496 h1366 h1365 h465 (by simpa only [he] using h1306)
    exact hs
  have h1368 : H 6 4 ∈ ([1] : List Nat) := by
    have he : H 6 4 = (((A 6 4)+(H 6 3))/10) := r.high 6 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_217 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨H 6 3,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 3).2.2)⟩ h1367 h465
    simpa only [he] using hs
  have h1369 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_129 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h1367 h1368 (by simpa only [he] using h1331)
    exact hs
  have h1370 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_130 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h1367 h1368 (by simpa only [he] using h1331)
    simpa only [he] using hs
  have h1371 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_131 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h1370 h511 (by simpa only [he] using h1328)
    simpa only [he] using hs
  have h1372 : L 5 4 ∈ ([0] : List Nat) := by
    have he : A 6 4 = (((A 5 4)+(L 5 4))%10+((A 5 4)+(H 5 3))%10) := r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219 ⟨A 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).1)⟩ ⟨L 5 4,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 4).2.1)⟩ ⟨H 5 3,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 3).2.2)⟩ h1363 h485 (by simpa only [he] using h1367)
    exact hs
  have h1373 : A 5 5 ∈ ([0,1,2,3,4,5,6,7,8,9] : List Nat) := by
    have he : L 5 4 = (((A 5 5)+(L 5 5))/10) := r.low 5 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000 ⟨A 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).1)⟩ ⟨L 5 5,Nat.lt_succ_of_le ((r.bounds 5 (by decide) 5).2.1)⟩ (by simpa only [he] using h1372)
    exact hs
  have cases42 : L 2 2=0 ∨ L 2 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h48
  rcases cases42 with hc42_0 | hc42_1
  ·
    have h1375 : L 2 2 ∈ ([0] : List Nat) := by simpa using hc42_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_043 A L H r h49 h88 h208 h228 h240 h260 h328 h378 h381 h397 h401 h402 h405 h418 h421 h422 h423 h424 h436 h438 h445 h450 h453 h454 h455 h461 h471 h473 h477 h478 h480 h482 h489 h491 h492 h493 h494 h495 h497 h511 h1289 h1298 h1299 h1300 h1301 h1302 h1314 h1315 h1316 h1317 h1319 h1322 h1325 h1326 h1327 h1329 h1333 h1336 h1338 h1343 h1344 h1345 h1348 h1349 h1363 h1364 h1367 h1368 h1369 h1370 h1371 h1373 h1375
  ·
    have h3867 : L 2 2 ∈ ([1] : List Nat) := by simpa using hc42_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_186 A L H r h397 h401 h402 h405 h418 h421 h422 h423 h424 h450 h453 h454 h455 h477 h478 h480 h482 h489 h491 h492 h493 h494 h495 h497 h1329 h1363 h1364 h3867

theorem node_040 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1306 : A 7 3 ∈ ([10] : List Nat))
    (h1307 : A 6 4 ∈ ([7,8,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1320 : A 5 4 ∈ ([3,8] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h1325 : H 5 4 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1328 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1331 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1336 : L 13 3 ∈ ([1] : List Nat))
    (h1338 : A 13 4 ∈ ([9,10,11,14,15,16] : List Nat))
    (h1340 : A 12 3 ∈ ([3,4,5,6,9,13,14,15,16] : List Nat))
    (h1341 : A 11 3 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat))
    (h1342 : A 12 4 ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat))
    (h1343 : A 13 2 ∈ ([9] : List Nat)) : False := by
  have h1344 : A 12 3 ∈ ([3,4,5,6,13,14,15,16] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_302 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1319 h1340 (by simpa only [he] using h1343)
    exact hs
  have h1345 : A 12 4 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_303 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1344 h1342 (by simpa only [he] using h1333)
    exact hs
  have h1348 : A 11 3 ∈ ([1,2,3,6,7,8,11,12,13] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_304 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1341 h438 (by simpa only [he] using h1344)
    exact hs
  have h1349 : A 11 4 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_305 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ (by simpa only [he] using h1345)
    exact hs
  have cases40 : A 5 4=3 ∨ A 5 4=8 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1320
  rcases cases40 with hc40_0 | hc40_1
  ·
    have h1350 : A 5 4 ∈ ([3] : List Nat) := by simpa using hc40_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_041 A L H r h455 h495 h497 h1324 h1350
  ·
    have h1363 : A 5 4 ∈ ([8] : List Nat) := by simpa using hc40_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_042 A L H r h48 h49 h88 h208 h228 h240 h260 h328 h378 h381 h397 h401 h402 h405 h418 h421 h422 h423 h424 h436 h438 h445 h450 h453 h454 h455 h461 h465 h471 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h511 h1289 h1298 h1299 h1300 h1301 h1302 h1306 h1307 h1314 h1315 h1316 h1317 h1319 h1322 h1324 h1325 h1326 h1327 h1328 h1329 h1331 h1333 h1336 h1338 h1343 h1344 h1345 h1348 h1349 h1363

theorem node_187 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat))
    (h1340 : A 12 3 ∈ ([3,4,5,6,9,13,14,15,16] : List Nat))
    (h1341 : A 11 3 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat))
    (h1342 : A 12 4 ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat))
    (h3943 : A 13 2 ∈ ([14] : List Nat)) : False := by
  have h3944 : A 12 2 ∈ ([4,14] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_338 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1319 h1340 (by simpa only [he] using h3943)
    exact hs
  have h3946 : A 12 3 ∈ ([9] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_339 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1319 h1340 (by simpa only [he] using h3943)
    exact hs
  have h3947 : H 12 2 ∈ ([0] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_340 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1319 h1340 (by simpa only [he] using h3943)
    exact hs
  have h3948 : H 12 3 ∈ ([0] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h3946 h3947
    simpa only [he] using hs
  have h3949 : L 12 3 ∈ ([1] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_341 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h3946 h1342 h3948 (by simpa only [he] using h1333)
    exact hs
  have h3950 : A 12 4 ∈ ([7,17] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_342 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h3946 h1342 h3948 (by simpa only [he] using h1333)
    exact hs
  have h3953 : A 11 2 ∈ ([2,7] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_343 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h378 (by simpa only [he] using h3944)
    exact hs
  have h3954 : L 11 2 ∈ ([0] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_344 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h378 (by simpa only [he] using h3944)
    exact hs
  have h3956 : A 12 2 ∈ ([4] : List Nat) := by
    have he : H 12 2 = (((A 12 2)+(H 12 1))/10) := r.high 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_345 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h3944 h381 (by simpa only [he] using h3947)
    exact hs
  have h3957 : A 11 3 ∈ ([4,9,14] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_346 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1341 h438 (by simpa only [he] using h3946)
    exact hs
  have h3958 : L 11 3 ∈ ([1] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_347 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1341 h438 (by simpa only [he] using h3946)
    exact hs
  have h3959 : A 12 4 ∈ ([17] : List Nat) := by
    have he : L 12 3 = (((A 12 4)+(L 12 4))/10) := r.low 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_348 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h3950 (by simpa only [he] using h3949)
    exact hs
  have h3960 : A 11 4 ∈ ([8,18] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_349 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ (by simpa only [he] using h3959)
    exact hs
  have h3961 : A 10 3 ∈ ([0,4,5,10,14,15] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_350 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h1316 h1315 (by simpa only [he] using h3953)
    exact hs
  have h3962 : A 11 2 ∈ ([2] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_146 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h3953 h3954 h378 (by simpa only [he] using h3956)
    exact hs
  have h3963 : A 11 3 ∈ ([4] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_351 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h3957 h3958 (by simpa only [he] using h3954)
    exact hs
  have h3964 : A 10 3 ∈ ([0,4,10,14] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_352 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h3961 (by simpa only [he] using h3963)
    exact hs
  have h3965 : A 10 4 ∈ ([0,2,3,4,9,10,12,13,14] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_353 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h3961 (by simpa only [he] using h3963)
    exact hs
  have h3967 : A 11 4 ∈ ([18] : List Nat) := by
    have he : L 11 3 = (((A 11 4)+(L 11 4))/10) := r.low 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_354 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h3960 (by simpa only [he] using h3958)
    exact hs
  have h3970 : A 10 4 ∈ ([9] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_355 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h3965 (by simpa only [he] using h3967)
    exact hs
  have h3978 : A 10 3 ∈ ([0,10] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_356 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h3964 h1315 (by simpa only [he] using h3962)
    exact hs
  have h3979 : False := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_357 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h3978 h3970 (by simpa only [he] using h3963)
    exact hs
  exact h3979

theorem node_039 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h48 : L 2 2 ∈ ([0,1] : List Nat))
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h88 : L 4 2 ∈ ([0,1] : List Nat))
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h328 : L 16 2 ∈ ([0,1] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h397 : A 2 2 ∈ ([4] : List Nat))
    (h401 : A 4 2 ∈ ([0] : List Nat))
    (h402 : A 3 2 ∈ ([9] : List Nat))
    (h405 : A 5 2 ∈ ([3] : List Nat))
    (h414 : A 13 2 ∈ ([4,9,14] : List Nat))
    (h418 : H 1 2 ∈ ([1] : List Nat))
    (h421 : H 2 2 ∈ ([0] : List Nat))
    (h422 : A 2 3 ∈ ([4,5,14,15] : List Nat))
    (h423 : H 3 2 ∈ ([1] : List Nat))
    (h424 : H 4 2 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h442 : A 12 3 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h445 : H 15 2 ∈ ([0] : List Nat))
    (h450 : A 1 3 ∈ ([1,2,6,7] : List Nat))
    (h453 : H 3 3 ∈ ([1] : List Nat))
    (h454 : A 3 3 ∈ ([10,11,15] : List Nat))
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h465 : H 6 3 ∈ ([0] : List Nat))
    (h471 : H 14 3 ∈ ([1] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h477 : A 0 3 ∈ ([9] : List Nat))
    (h478 : L 0 3 ∈ ([1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h482 : A 2 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat))
    (h485 : H 5 3 ∈ ([1] : List Nat))
    (h489 : H 0 3 ∈ ([0] : List Nat))
    (h491 : A 0 4 ∈ ([11,12,16,17] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h493 : A 1 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17] : List Nat))
    (h494 : A 3 4 ∈ ([2,3,4,7,8,9,12,13,14,17,18] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h496 : A 6 3 ∈ ([2] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1289 : A 14 3 ∈ ([16] : List Nat))
    (h1298 : L 15 2 ∈ ([0] : List Nat))
    (h1299 : A 15 3 ∈ ([6,7,8,9] : List Nat))
    (h1300 : A 14 4 ∈ ([0,1,2,9,10,11,12] : List Nat))
    (h1301 : H 15 3 ∈ ([0] : List Nat))
    (h1302 : A 16 3 ∈ ([9,12,13,14,15,16,17,18] : List Nat))
    (h1303 : A 13 4 ∈ ([0,1,4,5,6,9,10,11,14,15,16] : List Nat))
    (h1306 : A 7 3 ∈ ([10] : List Nat))
    (h1307 : A 6 4 ∈ ([7,8,17,18] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1318 : A 11 3 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1320 : A 5 4 ∈ ([3,8] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h1325 : H 5 4 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1328 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1329 : A 3 5 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h1331 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat))
    (h1333 : A 13 3 ∈ ([7] : List Nat)) : False := by
  have h1334 : A 12 3 ∈ ([0,1,3,4,5,6,9,10,11,13,14,15,16] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_293 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h442 (by simpa only [he] using h1333)
    exact hs
  have h1335 : A 12 4 ∈ ([0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_294 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h442 (by simpa only [he] using h1333)
    exact hs
  have h1336 : L 13 3 ∈ ([1] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_295 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h1333 (by simpa only [he] using h1289)
    exact hs
  have h1337 : H 13 2 ∈ ([1] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_296 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h1333 (by simpa only [he] using h1289)
    exact hs
  have h1338 : A 13 4 ∈ ([9,10,11,14,15,16] : List Nat) := by
    have he : L 13 3 = (((A 13 4)+(L 13 4))/10) := r.low 13 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_297 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ h1303 (by simpa only [he] using h1336)
    exact hs
  have h1339 : A 13 2 ∈ ([9,14] : List Nat) := by
    have he : H 13 2 = (((A 13 2)+(H 13 1))/10) := r.high 13 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_298 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h414 h384 (by simpa only [he] using h1337)
    exact hs
  have h1340 : A 12 3 ∈ ([3,4,5,6,9,13,14,15,16] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_299 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h1319 h1334 (by simpa only [he] using h1339)
    exact hs
  have h1341 : A 11 3 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_300 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h1318 h438 (by simpa only [he] using h1340)
    exact hs
  have h1342 : A 12 4 ∈ ([0,1,2,3,4,6,7,9,10,11,12,13,14,16,17] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_301 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h1340 h1335 (by simpa only [he] using h1333)
    exact hs
  have cases39 : A 13 2=9 ∨ A 13 2=14 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h1339
  rcases cases39 with hc39_0 | hc39_1
  ·
    have h1343 : A 13 2 ∈ ([9] : List Nat) := by simpa using hc39_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_040 A L H r h48 h49 h88 h208 h228 h240 h260 h328 h378 h381 h397 h401 h402 h405 h418 h421 h422 h423 h424 h436 h438 h445 h450 h453 h454 h455 h461 h465 h471 h473 h477 h478 h480 h482 h485 h489 h491 h492 h493 h494 h495 h496 h497 h511 h1289 h1298 h1299 h1300 h1301 h1302 h1306 h1307 h1314 h1315 h1316 h1317 h1319 h1320 h1322 h1324 h1325 h1326 h1327 h1328 h1329 h1331 h1333 h1336 h1338 h1340 h1341 h1342 h1343
  ·
    have h3943 : A 13 2 ∈ ([14] : List Nat) := by simpa using hc39_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_187 A L H r h378 h381 h438 h1314 h1315 h1316 h1317 h1319 h1333 h1340 h1341 h1342 h3943

theorem node_189 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h1324 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h3997 : A 5 4 ∈ ([3] : List Nat)) : False := by
  have h3998 : A 4 4 ∈ ([9] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_209 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h1324 (by simpa only [he] using h3997)
    exact hs
  have h3999 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_210 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h1324 (by simpa only [he] using h3997)
    exact hs
  have h4008 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_211 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h3998 h3999
    simpa only [he] using hs
  have h4009 : False := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_212 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h4008 h3998 (by simpa only [he] using h497)
    exact hs
  exact h4009

theorem node_194 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h3984 : A 13 2 ∈ ([4] : List Nat))
    (h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat))
    (h4061 : L 10 2 ∈ ([0] : List Nat))
    (h4063 : A 10 3 ∈ ([0,4,5] : List Nat))
    (h4066 : A 9 3 ∈ ([1,2,9] : List Nat))
    (h4072 : L 11 2 ∈ ([0] : List Nat)) : False := by
  have h4074 : A 11 2 ∈ ([2,7] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_140 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h4072 h378 (by simpa only [he] using h1319)
    exact hs
  have h4075 : A 12 2 ∈ ([4,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_141 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h4072 h378 (by simpa only [he] using h1319)
    simpa only [he] using hs
  have h4077 : L 12 1 ∈ ([0] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_142 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h4075 h381 (by simpa only [he] using h260)
    exact hs
  have h4078 : L 12 2 ∈ ([0] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_369 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h4075 h3986 (by simpa only [he] using h3984)
    exact hs
  have h4088 : A 10 3 ∈ ([0,5] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_143 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4061 h4063 h1315 (by simpa only [he] using h4074)
    exact hs
  have h4089 : A 12 2 ∈ ([4] : List Nat) := by
    have he : L 12 1 = (((A 12 2)+(L 12 2))/10) := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_370 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h4075 h4078 (by simpa only [he] using h4077)
    exact hs
  have h4095 : A 9 3 ∈ ([2,9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_145 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h4066 h436 (by simpa only [he] using h4088)
    exact hs
  have h4096 : A 11 2 ∈ ([2] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_146 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h4074 h4072 h378 (by simpa only [he] using h4089)
    exact hs
  have h4099 : A 10 3 ∈ ([0] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_147 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4061 h4088 h1315 (by simpa only [he] using h4096)
    exact hs
  have h4102 : A 9 3 ∈ ([9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_148 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h4095 h436 (by simpa only [he] using h4099)
    exact hs
  have h4103 : L 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_149 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h4095 h436 (by simpa only [he] using h4099)
    exact hs
  have h4109 : False := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_258 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h4102 h4103 (by simpa only [he] using h1322)
    exact hs
  exact h4109

theorem node_195 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1332 : H 7 4 ∈ ([1] : List Nat))
    (h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat))
    (h4014 : A 6 4 ∈ ([17] : List Nat))
    (h4015 : H 6 4 ∈ ([1] : List Nat))
    (h4061 : L 10 2 ∈ ([0] : List Nat))
    (h4063 : A 10 3 ∈ ([0,4,5] : List Nat))
    (h4064 : H 10 3 ∈ ([0] : List Nat))
    (h4065 : A 10 4 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat))
    (h4066 : A 9 3 ∈ ([1,2,9] : List Nat))
    (h4067 : A 8 4 ∈ ([0,1,7,8,10,11] : List Nat))
    (h4068 : A 7 4 ∈ ([9,10,13,14,15] : List Nat))
    (h4069 : A 6 5 ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat))
    (h4071 : A 7 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat))
    (h4110 : L 11 2 ∈ ([1] : List Nat)) : False := by
  have h4111 : A 11 3 ∈ ([9,10,14,15] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_371 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h3988 (by simpa only [he] using h4110)
    exact hs
  have h4112 : A 11 2 ∈ ([6] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_151 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h1317 h4110 h378 (by simpa only [he] using h1319)
    exact hs
  have h4124 : A 10 4 ∈ ([3,4,5,6,8,9,13,14,15,16,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_372 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h4063 h4065 h4064 (by simpa only [he] using h4111)
    exact hs
  have h4125 : A 10 3 ∈ ([4] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_153 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4061 h4063 h1315 (by simpa only [he] using h4112)
    exact hs
  have h4127 : A 9 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_373 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ (by simpa only [he] using h4124)
    exact hs
  have h4130 : A 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_155 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h4066 h436 (by simpa only [he] using h4125)
    exact hs
  have h4131 : L 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_156 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h4066 h436 (by simpa only [he] using h4125)
    exact hs
  have h4132 : A 9 4 ∈ ([9,11,12,13,14,16,17,18] : List Nat) := by
    have he : L 9 3 = (((A 9 4)+(L 9 4))/10) := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_110 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h4127 (by simpa only [he] using h4131)
    exact hs
  have h4134 : L 8 3 ∈ ([0] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_157 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h4067 h461 (by simpa only [he] using h4130)
    exact hs
  have h4135 : A 8 4 ∈ ([0,10] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_158 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h4067 h461 (by simpa only [he] using h4130)
    exact hs
  have h4137 : A 8 5 ∈ ([7,8,9,17,18] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_159 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h4135 (by simpa only [he] using h4132)
    exact hs
  have h4138 : A 9 4 ∈ ([9] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_160 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h4135 (by simpa only [he] using h4132)
    simpa only [he] using hs
  have h4140 : A 8 4 ∈ ([0] : List Nat) := by
    have he : L 8 3 = (((A 8 4)+(L 8 4))/10) := r.low 8 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_034 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ h4135 (by simpa only [he] using h4134)
    exact hs
  have h4141 : A 7 4 ∈ ([9] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_161 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h4068 h511 (by simpa only [he] using h4140)
    exact hs
  have h4142 : L 7 4 ∈ ([1] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_162 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h4068 h511 (by simpa only [he] using h4140)
    exact hs
  have h4143 : H 8 4 ∈ ([0] : List Nat) := by
    have he : H 8 4 = (((A 8 4)+(H 8 3))/10) := r.high 8 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_015 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h4140 h461
    simpa only [he] using hs
  have h4146 : A 7 5 ∈ ([3,4,8,9,13,14] : List Nat) := by
    have he : A 8 5 = (((A 7 5)+(L 7 5))%10+((A 7 5)+(H 7 4))%10) := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_163 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h4071 h1332 (by simpa only [he] using h4137)
    exact hs
  have h4147 : A 8 5 ∈ ([8,9,18] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_164 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h4140 h4137 h4143 (by simpa only [he] using h4138)
    exact hs
  have h4149 : A 6 5 ∈ ([0,1,10,11] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_165 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h4014 h4069 h4015 (by simpa only [he] using h4141)
    exact hs
  have h4150 : A 7 5 ∈ ([9,13,14] : List Nat) := by
    have he : L 7 4 = (((A 7 5)+(L 7 5))/10) := r.low 7 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_166 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h4146 (by simpa only [he] using h4142)
    exact hs
  have h4156 : A 7 5 ∈ ([9] : List Nat) := by
    have he : A 7 5 = (((A 6 5)+(L 6 5))%10+((A 6 6)+(H 6 5))%10) := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_167 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h4149 (by simpa only [he] using h4150)
    simpa only [he] using hs
  have h4158 : L 7 5 ∈ ([0] : List Nat) := by
    have he : A 8 5 = (((A 7 5)+(L 7 5))%10+((A 7 5)+(H 7 4))%10) := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_168 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h4156 h1332 (by simpa only [he] using h4147)
    exact hs
  have h4162 : False := by
    have he : L 7 4 = (((A 7 5)+(L 7 5))/10) := r.low 7 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h4156 h4158 (by simpa only [he] using h4142)
    exact hs
  exact h4162

theorem node_193 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1332 : H 7 4 ∈ ([1] : List Nat))
    (h3984 : A 13 2 ∈ ([4] : List Nat))
    (h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat))
    (h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat))
    (h4014 : A 6 4 ∈ ([17] : List Nat))
    (h4015 : H 6 4 ∈ ([1] : List Nat))
    (h4016 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h4017 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h4018 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h4061 : L 10 2 ∈ ([0] : List Nat)) : False := by
  have h4062 : A 10 3 ∈ ([0,3,4,5] : List Nat) := by
    have he : L 10 2 = (((A 10 3)+(L 10 3))/10) := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_132 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h1316 (by simpa only [he] using h4061)
    exact hs
  have h4063 : A 10 3 ∈ ([0,4,5] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_133 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4061 h4062 h1315 (by simpa only [he] using h1317)
    exact hs
  have h4064 : H 10 3 ∈ ([0] : List Nat) := by
    have he : H 10 3 = (((A 10 3)+(H 10 2))/10) := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_134 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h4063 h1315
    simpa only [he] using hs
  have h4065 : A 10 4 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_368 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h4063 h4064 (by simpa only [he] using h3988)
    exact hs
  have h4066 : A 9 3 ∈ ([1,2,9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_135 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h1327 h436 (by simpa only [he] using h4063)
    exact hs
  have h4067 : A 8 4 ∈ ([0,1,7,8,10,11] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_136 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h1326 h4018 h461 (by simpa only [he] using h4066)
    exact hs
  have h4068 : A 7 4 ∈ ([9,10,13,14,15] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_137 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h4017 h511 (by simpa only [he] using h4067)
    exact hs
  have h4069 : A 6 5 ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_138 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h4014 h4016 h4015 (by simpa only [he] using h4068)
    exact hs
  have h4071 : A 7 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 7 5 = (((A 6 5)+(L 6 5))%10+((A 6 6)+(H 6 5))%10) := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_139 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h4069
    simpa only [he] using hs
  have cases193 : L 11 2=0 ∨ L 11 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h228
  rcases cases193 with hc193_0 | hc193_1
  ·
    have h4072 : L 11 2 ∈ ([0] : List Nat) := by simpa using hc193_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_194 A L H r h240 h260 h378 h381 h436 h1314 h1315 h1317 h1319 h1322 h3984 h3986 h4061 h4063 h4066 h4072
  ·
    have h4110 : L 11 2 ∈ ([1] : List Nat) := by simpa using hc193_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_195 A L H r h378 h436 h461 h511 h1314 h1315 h1317 h1319 h1326 h1332 h3988 h4014 h4015 h4061 h4063 h4064 h4065 h4066 h4067 h4068 h4069 h4071 h4110

theorem node_197 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat))
    (h3981 : L 13 3 ∈ ([0] : List Nat))
    (h4173 : H 12 2 ∈ ([1] : List Nat))
    (h4175 : A 12 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h4176 : A 12 5 ∈ ([0,1,2,3,9,10,11,12,13] : List Nat))
    (h4177 : A 13 4 ∈ ([6,9] : List Nat))
    (h4178 : A 14 4 ∈ ([9,12] : List Nat))
    (h4212 : A 12 3 ∈ ([0] : List Nat)) : False := by
  have h4216 : H 12 3 ∈ ([0] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_158 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h4212 h4173
    simpa only [he] using hs
  have h4217 : A 12 4 ∈ ([7,8,17,18] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_159 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h4212 h4175 h4216 (by simpa only [he] using h3980)
    exact hs
  have h4219 : A 13 4 ∈ ([9] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_160 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h4217 h4176 (by simpa only [he] using h4177)
    simpa only [he] using hs
  have h4220 : L 13 4 ∈ ([0] : List Nat) := by
    have he : L 13 3 = (((A 13 4)+(L 13 4))/10) := r.low 13 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ h4219 (by simpa only [he] using h3981)
    exact hs
  have h4222 : False := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_161 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h4219 h4220 h473 (by simpa only [he] using h4178)
    exact hs
  exact h4222

theorem node_198 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat))
    (h3981 : L 13 3 ∈ ([0] : List Nat))
    (h4173 : H 12 2 ∈ ([1] : List Nat))
    (h4175 : A 12 4 ∈ ([6,7,8,16,17,18] : List Nat))
    (h4176 : A 12 5 ∈ ([0,1,2,3,9,10,11,12,13] : List Nat))
    (h4177 : A 13 4 ∈ ([6,9] : List Nat))
    (h4178 : A 14 4 ∈ ([9,12] : List Nat))
    (h4223 : A 12 3 ∈ ([9] : List Nat)) : False := by
  have h4227 : H 12 3 ∈ ([1] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h4223 h4173
    simpa only [he] using hs
  have h4229 : A 12 4 ∈ ([7,17] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_162 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h4223 h4175 h4227 (by simpa only [he] using h3980)
    exact hs
  have h4231 : A 13 4 ∈ ([9] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_163 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h4229 h4176 (by simpa only [he] using h4177)
    simpa only [he] using hs
  have h4233 : L 13 4 ∈ ([0] : List Nat) := by
    have he : L 13 3 = (((A 13 4)+(L 13 4))/10) := r.low 13 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ h4231 (by simpa only [he] using h3981)
    exact hs
  have h4235 : False := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_161 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h4231 h4233 h473 (by simpa only [he] using h4178)
    exact hs
  exact h4235

theorem node_196 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat))
    (h3981 : L 13 3 ∈ ([0] : List Nat))
    (h3984 : A 13 2 ∈ ([4] : List Nat))
    (h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat))
    (h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat))
    (h3989 : A 12 4 ∈ ([5,6,7,8,15,16,17,18] : List Nat))
    (h3992 : A 12 5 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h3993 : A 13 4 ∈ ([5,6,9] : List Nat))
    (h3995 : A 14 4 ∈ ([9,10,11,12] : List Nat))
    (h4163 : L 10 2 ∈ ([1] : List Nat)) : False := by
  have h4164 : A 10 3 ∈ ([10,13,14,15] : List Nat) := by
    have he : L 10 2 = (((A 10 3)+(L 10 3))/10) := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_169 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h1316 (by simpa only [he] using h4163)
    exact hs
  have h4165 : A 10 3 ∈ ([13,14] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_170 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4163 h4164 h1315 (by simpa only [he] using h1317)
    exact hs
  have h4166 : A 11 2 ∈ ([6,7] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_171 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4163 h4164 h1315 (by simpa only [he] using h1317)
    simpa only [he] using hs
  have h4167 : H 10 3 ∈ ([1] : List Nat) := by
    have he : H 10 3 = (((A 10 3)+(H 10 2))/10) := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_172 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h4165 h1315
    simpa only [he] using hs
  have h4168 : A 10 4 ∈ ([0,1,3,4,5,6,8,9,10,11,13,14,15,16,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_374 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h4165 h4167 (by simpa only [he] using h3988)
    exact hs
  have h4169 : A 11 3 ∈ ([4,5,9,10,14] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_375 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h4165 h4167 (by simpa only [he] using h3988)
    simpa only [he] using hs
  have h4170 : A 12 2 ∈ ([13,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_174 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h4166 h378 (by simpa only [he] using h1319)
    simpa only [he] using hs
  have h4171 : L 12 1 ∈ ([1] : List Nat) := by
    have he : L 12 1 = (((A 12 2)+(L 12 2))/10) := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_200 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h4170
    simpa only [he] using hs
  have h4172 : A 12 2 ∈ ([13] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_175 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h4171 h4170 h381 (by simpa only [he] using h260)
    exact hs
  have h4173 : H 12 2 ∈ ([1] : List Nat) := by
    have he : H 12 2 = (((A 12 2)+(H 12 1))/10) := r.high 12 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_033 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h4172 h381
    simpa only [he] using hs
  have h4174 : A 12 3 ∈ ([0,9,10] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_376 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h4172 h3986 h4173 (by simpa only [he] using h3984)
    exact hs
  have h4175 : A 12 4 ∈ ([6,7,8,16,17,18] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_377 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h4174 h3989 (by simpa only [he] using h3980)
    exact hs
  have h4176 : A 12 5 ∈ ([0,1,2,3,9,10,11,12,13] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_378 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h4175 h3992 (by simpa only [he] using h3993)
    exact hs
  have h4177 : A 13 4 ∈ ([6,9] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_379 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h4175 h3992 (by simpa only [he] using h3993)
    simpa only [he] using hs
  have h4178 : A 14 4 ∈ ([9,12] : List Nat) := by
    have he : A 14 4 = (((A 13 4)+(L 13 4))%10+((A 13 4)+(H 13 3))%10) := r.odd 13 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_380 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ ⟨H 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.2)⟩ h4177 h473 (by simpa only [he] using h3995)
    simpa only [he] using hs
  have h4183 : A 11 2 ∈ ([6] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_180 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h4166 h378 (by simpa only [he] using h4172)
    exact hs
  have h4184 : L 11 2 ∈ ([1] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_181 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h4166 h378 (by simpa only [he] using h4172)
    exact hs
  have h4188 : A 10 3 ∈ ([13] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_201 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h1314 h4163 h4165 h1315 (by simpa only [he] using h4183)
    exact hs
  have h4189 : A 11 3 ∈ ([9,10,14] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_381 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h4169 (by simpa only [he] using h4184)
    exact hs
  have h4194 : A 11 3 ∈ ([9,10] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_382 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h4188 h4168 h4167 (by simpa only [he] using h4189)
    simpa only [he] using hs
  have h4195 : A 12 3 ∈ ([0,9] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_383 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h4194 h438 (by simpa only [he] using h4174)
    simpa only [he] using hs
  have cases196 : A 12 3=0 ∨ A 12 3=9 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h4195
  rcases cases196 with hc196_0 | hc196_1
  ·
    have h4212 : A 12 3 ∈ ([0] : List Nat) := by simpa using hc196_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_197 A L H r h473 h3980 h3981 h4173 h4175 h4176 h4177 h4178 h4212
  ·
    have h4223 : A 12 3 ∈ ([9] : List Nat) := by simpa using hc196_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_198 A L H r h473 h3980 h3981 h4173 h4175 h4176 h4177 h4178 h4223

theorem node_192 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h208 : L 10 2 ∈ ([0,1] : List Nat))
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h473 : H 13 3 ∈ ([0] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h1314 : A 10 2 ∈ ([2] : List Nat))
    (h1315 : H 10 2 ∈ ([0] : List Nat))
    (h1316 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h1317 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h1319 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h1322 : L 9 2 ∈ ([0] : List Nat))
    (h1326 : A 8 3 ∈ ([1] : List Nat))
    (h1327 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h1332 : H 7 4 ∈ ([1] : List Nat))
    (h3980 : A 13 3 ∈ ([8] : List Nat))
    (h3981 : L 13 3 ∈ ([0] : List Nat))
    (h3984 : A 13 2 ∈ ([4] : List Nat))
    (h3986 : A 12 3 ∈ ([0,1,9,10,11] : List Nat))
    (h3988 : A 11 3 ∈ ([0,4,5,9,10,14,15] : List Nat))
    (h3989 : A 12 4 ∈ ([5,6,7,8,15,16,17,18] : List Nat))
    (h3992 : A 12 5 ∈ ([0,1,2,3,4,9,10,11,12,13,14] : List Nat))
    (h3993 : A 13 4 ∈ ([5,6,9] : List Nat))
    (h3995 : A 14 4 ∈ ([9,10,11,12] : List Nat))
    (h4014 : A 6 4 ∈ ([17] : List Nat))
    (h4015 : H 6 4 ∈ ([1] : List Nat))
    (h4016 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h4017 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h4018 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat)) : False := by
  have cases192 : L 10 2=0 ∨ L 10 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h208
  rcases cases192 with hc192_0 | hc192_1
  ·
    have h4061 : L 10 2 ∈ ([0] : List Nat) := by simpa using hc192_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_193 A L H r h228 h240 h260 h378 h381 h436 h461 h511 h1314 h1315 h1316 h1317 h1319 h1322 h1326 h1327 h1332 h3984 h3986 h3988 h4014 h4015 h4016 h4017 h4018 h4061
  ·
    have h4163 : L 10 2 ∈ ([1] : List Nat) := by simpa using hc192_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_196 A L H r h240 h260 h378 h381 h438 h473 h1314 h1315 h1316 h1317 h1319 h3980 h3981 h3984 h3986 h3988 h3989 h3992 h3993 h3995 h4163

#print axioms node_044
#print axioms node_185
#print axioms node_043
#print axioms node_186
#print axioms node_042
#print axioms node_040
#print axioms node_187
#print axioms node_039
#print axioms node_189
#print axioms node_194
#print axioms node_195
#print axioms node_193
#print axioms node_197
#print axioms node_198
#print axioms node_196
#print axioms node_192
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
