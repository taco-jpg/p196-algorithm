import P196.Boundaries.Seam76.LiteralBridge.Adapter
import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate
import P196.Boundaries.Seam152.CarrySeparation.Cap22Entry

namespace N76LiteralBridge.Cap33PrefixGate
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ShortRenewalGate MovingWall N76CycleLift
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private def S7 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[8,11,12,14,12,8,11,14,15]]
private def S8 : List (List Nat) := [[0],[1],[2],[5],[9],[10],[11],[14],[18],[3,6,10,5,18,3,10,11],[3,6,10,5,18,3,10,12]]
private def S9 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[13],[17],[18],[11,9,7,6,14,12,4,3],[11,9,7,6,14,12,4,4]]
private def S10 : List (List Nat) := [[0],[1],[2],[4],[6],[7],[8],[10],[11],[13],[15],[16],[17],[18],[3,9,15,13,9,5,9,6],[3,9,15,13,9,5,9,7],[3,9,15,13,9,5,9,8],[3,9,15,13,9,5,9,9]]
private def S11 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[10],[12],[13],[14],[15],[17],[18],[9,13,5,10,3,15,14,15],[9,13,5,10,3,15,14,16],[9,13,5,10,3,15,14,17],[9,13,5,10,3,15,14,18],[9,13,5,10,3,15,15,9]]
private def S12 : List (List Nat) := [[1],[2],[3],[5],[6],[7],[8],[9],[10],[11],[12],[14],[15],[16],[17],[18],[0,7,12,0,8,11,10,11],[0,7,12,0,8,11,10,12],[0,7,12,0,8,11,10,13],[0,7,12,0,8,11,10,14],[0,7,12,0,8,11,10,15],[0,7,12,0,8,11,10,16],[0,7,12,0,8,11,10,17],[0,7,12,0,8,11,10,18],[0,7,12,0,8,11,11,9],[0,7,12,0,8,11,12,0]]
private def S13 : List (List Nat) := [[0],[1],[3],[4],[5],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[2,7,10,3,8,10,3,3],[2,7,10,3,8,10,3,4],[2,7,10,3,8,10,3,5],[2,7,10,3,8,10,3,6],[2,7,10,3,8,10,3,7],[2,7,10,3,8,10,3,8],[2,7,10,3,8,10,3,9],[2,7,10,3,8,10,3,10],[2,7,10,3,8,10,4,1],[2,7,10,3,8,10,4,2],[2,7,10,3,8,10,5,3]]
private def S14 : List (List Nat) := [[0],[1],[2],[3],[5],[6],[7],[8],[9],[10],[11],[12],[14],[15],[16],[17],[18],[4,15,0,7,17,0,7,6],[4,15,0,7,17,0,7,7],[4,15,0,7,17,0,7,8],[4,15,0,7,17,0,7,9],[4,15,0,7,17,0,7,10],[4,15,0,7,17,0,7,11],[4,15,0,7,17,0,7,12],[4,15,0,7,17,0,7,13],[4,15,0,7,17,0,7,14],[4,15,0,7,17,0,7,15],[4,15,0,7,17,0,7,16],[4,15,0,7,17,0,7,17],[4,15,0,7,17,0,7,18],[4,15,0,7,17,0,8,0],[4,15,0,7,17,0,8,1],[4,15,0,7,17,0,8,9],[4,15,0,7,17,0,9,2],[4,15,0,7,17,0,9,3],[4,15,0,7,17,0,9,4],[4,15,0,7,17,0,9,5],[4,15,0,7,17,0,11,6],[4,15,0,7,17,0,11,7]]
private def S15 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[12],[13],[14],[15],[16],[17],[18],[11,10,6,7,15,8,2,8],[11,10,6,7,15,8,2,9],[11,10,6,7,15,8,7,8],[11,10,6,7,15,8,7,9],[11,10,6,7,15,8,7,10],[11,10,6,7,15,8,7,11],[11,10,6,7,15,8,7,12],[11,10,6,7,15,8,7,13],[11,10,6,7,15,8,7,14],[11,10,6,7,15,8,7,15],[11,10,6,7,15,8,7,16],[11,10,6,7,15,8,7,17],[11,10,6,7,15,8,8,8],[11,10,6,7,15,8,8,9],[11,10,6,7,15,8,8,17],[11,10,6,7,15,8,8,18],[11,10,6,7,15,8,9,11],[11,10,6,7,15,8,9,12],[11,10,6,7,15,8,9,13],[11,10,6,7,15,8,9,14]]
private def S16 : List (List Nat) := [[2],[3],[4],[7],[8],[9],[11],[12],[13],[16],[17],[18],[1,13,15,10,17,17],[1,13,15,10,17,4,16],[1,13,15,10,17,4,17],[1,13,15,10,17,4,18],[1,13,15,10,17,5,9],[1,13,15,10,17,14,16],[1,13,15,10,17,14,17],[1,13,15,10,17,14,18],[1,13,15,10,17,15,0],[1,13,15,10,17,15,1],[1,13,15,10,17,15,2],[1,13,15,10,17,15,3],[1,13,15,10,17,15,4],[1,13,15,10,17,15,5],[1,13,15,10,17,15,6],[1,13,15,10,17,15,7],[1,13,15,10,17,15,8],[1,13,15,10,17,15,9],[1,13,15,10,17,15,10],[1,13,15,10,17,15,11],[1,13,15,10,17,15,12],[1,13,15,10,17,15,13],[1,13,15,10,17,15,14],[1,13,15,10,17,15,15],[1,13,15,10,17,16,16],[1,13,15,10,17,16,17],[1,13,15,10,17,16,18],[1,13,15,10,18,9,2],[1,13,15,10,18,9,3],[1,13,15,10,18,9,4],[1,13,15,10,18,9,5],[1,13,15,10,18,9,6],[1,13,15,10,18,9,7],[1,13,15,10,18,9,8],[1,13,15,10,18,9,9]]
private def S17 : List (List Nat) := [[0],[1],[2],[5],[6],[7],[10],[11],[12],[13],[14],[15],[16],[17],[18],[4,5,10,7,9,16],[4,5,10,7,9,12,11],[4,5,10,7,9,12,12],[4,5,10,7,9,12,13],[4,5,10,7,9,13,12],[4,5,10,7,9,13,13],[4,5,10,7,9,13,14],[4,5,10,7,9,13,15],[4,5,10,7,9,14,5],[4,5,10,7,9,14,6],[4,5,10,7,9,14,7],[4,5,10,7,9,14,8],[4,5,10,7,9,14,9],[4,5,10,7,9,14,10],[4,5,10,7,9,14,11],[4,5,10,7,9,14,12],[4,5,10,7,9,14,13],[4,5,10,7,9,14,14],[4,5,10,7,9,15,14],[4,5,10,7,9,15,15],[4,5,10,7,9,15,16],[4,5,10,7,10,8,9],[4,5,10,7,10,8,12],[4,5,10,7,10,8,13],[4,5,10,7,10,8,14],[4,5,10,7,10,8,15],[4,5,10,7,10,8,16],[4,5,10,7,10,8,17],[4,5,10,7,10,8,18],[4,5,10,7,10,9,0]]
private def S18 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[10],[11],[12],[13],[14],[15],[16],[18],[9,11,0,16,0,17],[9,11,0,16,9,5],[9,11,0,16,9,9],[9,11,0,16,9,11],[9,11,0,16,9,12],[9,11,0,16,9,13],[9,11,0,16,0,9,1],[9,11,0,16,0,9,2],[9,11,0,16,0,18,4],[9,11,0,16,0,18,5],[9,11,0,16,0,18,6],[9,11,0,16,0,18,7],[9,11,0,16,0,18,8],[9,11,0,16,0,18,9],[9,11,0,16,0,18,10],[9,11,0,16,0,18,11],[9,11,0,16,0,18,12],[9,11,0,16,0,18,13],[9,11,0,16,0,18,14],[9,11,0,16,0,18,15],[9,11,0,16,0,18,16],[9,11,0,16,0,18,17],[9,11,0,16,9,7,5],[9,11,0,16,9,7,6],[9,11,0,16,9,7,7],[9,11,0,16,9,7,8],[9,11,0,16,9,7,9],[9,11,0,16,9,7,10],[9,11,0,16,9,7,11],[9,11,0,16,9,7,12],[9,11,0,16,9,8,9],[9,11,0,16,9,8,11],[9,11,0,16,9,8,12],[9,11,0,16,9,8,13],[9,11,0,16,9,8,14],[9,11,0,16,9,8,15],[9,11,0,16,9,8,16],[9,11,0,16,9,8,17],[9,11,0,16,9,8,18]]
private def S19 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[12],[14],[16],[18],[13,1,2,7,6,9],[13,1,2,7,6,15],[13,1,2,7,7,0],[13,1,2,7,7,2],[13,1,2,7,7,3],[13,1,2,7,7,4],[13,1,2,7,7,8],[13,1,2,7,6,17,8],[13,1,2,7,6,17,9],[13,1,2,7,6,17,10],[13,1,2,7,6,17,12],[13,1,2,7,6,17,13],[13,1,2,7,6,17,14],[13,1,2,7,6,17,15],[13,1,2,7,6,17,16],[13,1,2,7,6,17,17],[13,1,2,7,6,18,10],[13,1,2,7,6,18,11],[13,1,2,7,6,18,12],[13,1,2,7,6,18,13],[13,1,2,7,6,18,14],[13,1,2,7,6,18,15],[13,1,2,7,6,18,16],[13,1,2,7,6,18,17],[13,1,2,7,6,18,18],[13,1,2,7,7,9,8],[13,1,2,7,7,9,9],[13,1,2,7,7,9,10],[13,1,2,7,7,9,11],[13,1,2,7,7,9,12],[13,1,2,7,7,9,13],[13,1,2,7,7,9,14],[13,1,2,7,7,9,15],[13,1,2,7,7,9,16],[13,1,2,7,7,9,17]]
private def S20 : List (List Nat) := [[0],[1],[2],[4],[5],[6],[8],[9],[10],[11],[13],[14],[15],[17],[18],[7,3,4,14,14],[7,3,4,14,12,18],[7,3,4,14,13,9],[7,3,4,14,13,10],[7,3,4,14,13,11],[7,3,4,14,13,15],[7,3,4,14,13,17],[7,3,4,14,13,14,9],[7,3,4,14,13,14,17],[7,3,4,14,13,14,18],[7,3,4,14,15,9,0],[7,3,4,14,15,9,1],[7,3,4,14,15,9,2],[7,3,4,14,15,9,3],[7,3,4,14,15,9,4],[7,3,4,14,15,9,5],[7,3,4,14,15,9,6],[7,3,4,14,15,9,7],[7,3,4,14,15,9,8],[7,3,4,14,15,9,9],[7,3,4,14,15,9,10],[7,3,4,14,15,9,11],[7,3,4,14,15,9,12],[7,3,4,14,15,9,13],[7,3,4,14,15,9,14],[7,3,4,14,15,9,15]]
private def S21 : List (List Nat) := [[0],[1],[2],[4],[5],[6],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[7,10,7,9,10],[7,10,7,9,8,12],[7,10,7,9,9,3],[7,10,7,9,9,4],[7,10,7,9,9,5],[7,10,7,9,9,6],[7,10,7,9,9,10],[7,10,7,9,9,12],[7,10,7,9,11,5],[7,10,7,9,9,9,4],[7,10,7,9,9,9,5],[7,10,7,9,9,9,13],[7,10,7,9,9,9,14],[7,10,7,9,11,6,0],[7,10,7,9,11,6,1],[7,10,7,9,11,6,2],[7,10,7,9,11,6,3],[7,10,7,9,11,6,4],[7,10,7,9,11,6,5],[7,10,7,9,11,6,6]]
private def S22 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[7],[8],[9],[10],[11],[12],[13],[14],[16],[17],[18],[15,0,15,18,17],[15,0,15,18,18],[15,0,16,9,0],[15,0,16,9,1],[15,0,16,9,2,11],[15,0,16,9,2,12],[15,0,16,9,2,13],[15,0,16,9,9,0],[15,0,16,9,9,1],[15,0,16,9,9,4],[15,0,16,9,9,5],[15,0,16,9,9,9,6],[15,0,16,9,9,9,7],[15,0,16,9,9,9,8],[15,0,16,9,9,9,9]]
private def S23 : List (List Nat) := [[0],[4],[5],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[6,6,15,17],[6,6,15,18],[6,7,6,9],[6,7,6,10],[6,7,6,11],[6,7,6,12,4],[6,7,6,12,5],[6,7,6,12,6],[6,7,7,0,0,0]]
private def S24 : List (List Nat) := [[0],[1],[2],[3],[8],[9],[10],[11],[12],[17],[18],[13,13,11],[13,14,12,18],[13,14,13,0],[13,14,13,1],[13,14,13,2],[13,14,13,3],[13,14,13,4],[13,14,13,9],[13,14,14,0,0,0],[13,14,14,0,0,1]]
private def S25 : List (List Nat) := [[0],[1],[2],[3],[4],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[5,8,6],[5,9,8,12],[5,9,9,3],[5,9,9,4],[5,9,9,5],[5,9,9,6],[5,9,9,7],[5,9,9,8],[5,9,10,5,0,0],[5,9,10,5,0,1]]
private def S26 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[12],[14],[16],[18],[10,16],[10,18,17],[10,18,18],[11,9,0,11,0]]
private def S27 : List (List Nat) := [[2],[4],[6],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[0,8],[0,10,17],[0,10,18],[1,1,10,2,2]]
private def S28 : List (List Nat) := [[0],[1],[4],[5],[6],[8],[9],[10],[13],[14],[15],[17],[18],[2,1],[3,3,0,5]]
private def S29 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[11],[12],[13],[15],[16],[17],[18],[9,3],[10,6,3,5]]
private def S30 : List (List Nat) := [[1],[2],[3],[4],[5],[6],[7],[8],[10],[11],[12],[13],[14],[15],[16],[17],[18],[0,13,6]]
private def S31 : List (List Nat) := [[0],[1],[5],[6],[10],[11],[12],[13],[14],[15],[16],[17],[18],[4,10]]
private def S32 : List (List Nat) := [[0],[1],[2],[3],[4],[9],[10],[11],[12],[13]]
private def S33 : List (List Nat) := [[0],[1],[2],[3],[4],[5],[6],[7],[8]]
private def S34 : List (List Nat) := []

/-- A fixed finite prefix cannot have any complete accepted continuation
through original frame 33, regardless of suffix, width, or inward carries. -/
theorem entry_prefix_obstruction (Q : Nat → List Nat) (T : List Nat)
    (hQ : Q 7 = [8,11,12,14,12,8,11,14,15] ++ T)
    (hE : ∀ t, 7 ≤ t → t < 34 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  have p7 : HasPrefix S7 (Q 7) := ⟨[8,11,12,14,12,8,11,14,15],by decide,T,hQ⟩
  have e7 := (table_accept_iff_original 7 (by decide) (Q 7) (Q 8)).mpr (hE 7 (by decide) (by decide))
  have p8 := transfer (tableFrame 7) S7 S8 _ _ (by decide) (by decide) (by decide) (by decide) p7 e7
  have e8 := (table_accept_iff_original 8 (by decide) (Q 8) (Q 9)).mpr (hE 8 (by decide) (by decide))
  have p9 := transfer (tableFrame 8) S8 S9 _ _ (by decide) (by decide) (by decide) (by decide) p8 e8
  have e9 := (table_accept_iff_original 9 (by decide) (Q 9) (Q 10)).mpr (hE 9 (by decide) (by decide))
  have p10 := transfer (tableFrame 9) S9 S10 _ _ (by decide) (by decide) (by decide) (by decide) p9 e9
  have e10 := (table_accept_iff_original 10 (by decide) (Q 10) (Q 11)).mpr (hE 10 (by decide) (by decide))
  have p11 := transfer (tableFrame 10) S10 S11 _ _ (by decide) (by decide) (by decide) (by decide) p10 e10
  have e11 := (table_accept_iff_original 11 (by decide) (Q 11) (Q 12)).mpr (hE 11 (by decide) (by decide))
  have p12 := transfer (tableFrame 11) S11 S12 _ _ (by decide) (by decide) (by decide) (by decide) p11 e11
  have e12 := (table_accept_iff_original 12 (by decide) (Q 12) (Q 13)).mpr (hE 12 (by decide) (by decide))
  have p13 := transfer (tableFrame 12) S12 S13 _ _ (by decide) (by decide) (by decide) (by decide) p12 e12
  have e13 := (table_accept_iff_original 13 (by decide) (Q 13) (Q 14)).mpr (hE 13 (by decide) (by decide))
  have p14 := transfer (tableFrame 13) S13 S14 _ _ (by decide) (by decide) (by decide) (by decide) p13 e13
  have e14 := (table_accept_iff_original 14 (by decide) (Q 14) (Q 15)).mpr (hE 14 (by decide) (by decide))
  have p15 := transfer (tableFrame 14) S14 S15 _ _ (by decide) (by decide) (by decide) (by decide) p14 e14
  have e15 := (table_accept_iff_original 15 (by decide) (Q 15) (Q 16)).mpr (hE 15 (by decide) (by decide))
  have p16 := transfer (tableFrame 15) S15 S16 _ _ (by decide) (by decide) (by decide) (by decide) p15 e15
  have e16 := (table_accept_iff_original 16 (by decide) (Q 16) (Q 17)).mpr (hE 16 (by decide) (by decide))
  have p17 := transfer (tableFrame 16) S16 S17 _ _ (by decide) (by decide) (by decide) (by decide) p16 e16
  have e17 := (table_accept_iff_original 17 (by decide) (Q 17) (Q 18)).mpr (hE 17 (by decide) (by decide))
  have p18 := transfer (tableFrame 17) S17 S18 _ _ (by decide) (by decide) (by decide) (by decide) p17 e17
  have e18 := (table_accept_iff_original 18 (by decide) (Q 18) (Q 19)).mpr (hE 18 (by decide) (by decide))
  have p19 := transfer (tableFrame 18) S18 S19 _ _ (by decide) (by decide) (by decide) (by decide) p18 e18
  have e19 := (table_accept_iff_original 19 (by decide) (Q 19) (Q 20)).mpr (hE 19 (by decide) (by decide))
  have p20 := transfer (tableFrame 19) S19 S20 _ _ (by decide) (by decide) (by decide) (by decide) p19 e19
  have e20 := (table_accept_iff_original 20 (by decide) (Q 20) (Q 21)).mpr (hE 20 (by decide) (by decide))
  have p21 := transfer (tableFrame 20) S20 S21 _ _ (by decide) (by decide) (by decide) (by decide) p20 e20
  have e21 := (table_accept_iff_original 21 (by decide) (Q 21) (Q 22)).mpr (hE 21 (by decide) (by decide))
  have p22 := transfer (tableFrame 21) S21 S22 _ _ (by decide) (by decide) (by decide) (by decide) p21 e21
  have e22 := (table_accept_iff_original 22 (by decide) (Q 22) (Q 23)).mpr (hE 22 (by decide) (by decide))
  have p23 := transfer (tableFrame 22) S22 S23 _ _ (by decide) (by decide) (by decide) (by decide) p22 e22
  have e23 := (table_accept_iff_original 23 (by decide) (Q 23) (Q 24)).mpr (hE 23 (by decide) (by decide))
  have p24 := transfer (tableFrame 23) S23 S24 _ _ (by decide) (by decide) (by decide) (by decide) p23 e23
  have e24 := (table_accept_iff_original 24 (by decide) (Q 24) (Q 25)).mpr (hE 24 (by decide) (by decide))
  have p25 := transfer (tableFrame 24) S24 S25 _ _ (by decide) (by decide) (by decide) (by decide) p24 e24
  have e25 := (table_accept_iff_original 25 (by decide) (Q 25) (Q 26)).mpr (hE 25 (by decide) (by decide))
  have p26 := transfer (tableFrame 25) S25 S26 _ _ (by decide) (by decide) (by decide) (by decide) p25 e25
  have e26 := (table_accept_iff_original 26 (by decide) (Q 26) (Q 27)).mpr (hE 26 (by decide) (by decide))
  have p27 := transfer (tableFrame 26) S26 S27 _ _ (by decide) (by decide) (by decide) (by decide) p26 e26
  have e27 := (table_accept_iff_original 27 (by decide) (Q 27) (Q 28)).mpr (hE 27 (by decide) (by decide))
  have p28 := transfer (tableFrame 27) S27 S28 _ _ (by decide) (by decide) (by decide) (by decide) p27 e27
  have e28 := (table_accept_iff_original 28 (by decide) (Q 28) (Q 29)).mpr (hE 28 (by decide) (by decide))
  have p29 := transfer (tableFrame 28) S28 S29 _ _ (by decide) (by decide) (by decide) (by decide) p28 e28
  have e29 := (table_accept_iff_original 29 (by decide) (Q 29) (Q 30)).mpr (hE 29 (by decide) (by decide))
  have p30 := transfer (tableFrame 29) S29 S30 _ _ (by decide) (by decide) (by decide) (by decide) p29 e29
  have e30 := (table_accept_iff_original 30 (by decide) (Q 30) (Q 31)).mpr (hE 30 (by decide) (by decide))
  have p31 := transfer (tableFrame 30) S30 S31 _ _ (by decide) (by decide) (by decide) (by decide) p30 e30
  have e31 := (table_accept_iff_original 31 (by decide) (Q 31) (Q 32)).mpr (hE 31 (by decide) (by decide))
  have p32 := transfer (tableFrame 31) S31 S32 _ _ (by decide) (by decide) (by decide) (by decide) p31 e31
  have e32 := (table_accept_iff_original 32 (by decide) (Q 32) (Q 33)).mpr (hE 32 (by decide) (by decide))
  have p33 := transfer (tableFrame 32) S32 S33 _ _ (by decide) (by decide) (by decide) (by decide) p32 e32
  have e33 := (table_accept_iff_original 33 (by decide) (Q 33) (Q 34)).mpr (hE 33 (by decide) (by decide))
  have p34 := transfer (tableFrame 33) S33 S34 _ _ (by decide) (by decide) (by decide) (by decide) p33 e33
  obtain ⟨P,hP,_⟩ := p34
  simp [S34] at hP

theorem cap22_entry_obstruction (Q : Nat → List Nat) (T : List Nat)
    (hQ : Q 7 = Cap22Entry.prefix7 ++ T)
    (hE : ∀ t, 7 ≤ t → t < 34 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply entry_prefix_obstruction Q ([] ++ T)
  · simpa only [Cap22Entry.prefix7,List.cons_append,List.nil_append] using hQ
  · exact hE

#print axioms entry_prefix_obstruction
#print axioms cap22_entry_obstruction
end N76LiteralBridge.Cap33PrefixGate
