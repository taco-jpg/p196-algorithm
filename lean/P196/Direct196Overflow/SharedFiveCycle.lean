import P196.Agent117RemainingCycles.PrefixCycle
import P196.Agent104P620Witness.LongRowsBase

/-! Fixed checked walks for the four remaining binary-eleven width-five roots.
The two saved forty-eight-edge cycles are rotations of the same cycle.
Only saved paths are extracted; no new predecessor search is used.
These finite-prefix witnesses do not assert coherent actual decimal orbits. -/
namespace Direct196Overflow.SharedFiveCycle
open SevenColumn SevenColumn.Certificate Agent117
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def target (i : Fin 4) : List Nat :=
  if i.val=0 then [11,0,11,0,0]
  else if i.val=1 then [11,0,11,0,11]
  else if i.val=2 then [11,11,0,0,0]
  else [11,11,0,0,11]
def cycleRoot : List Nat := [2,10,14,11,0]

def lead0Data : List Nat := [4000, 560, 280, 2476113, 2475907, 3844012, 1922006, 831025, 289162, 268944, 2741062]
def lead1Data : List Nat := [1307211, 1303770, 521565, 2997396, 4039759, 4625938, 2182649, 1091666, 549804, 529586, 2741063]
def tailAData : List Nat := [1247051, 499703, 2995636, 1883412, 1586688, 793686, 3003262, 4107690, 1923525, 714876, 357438, 48759, 2623940, 2347015, 3779908, 4557762, 2217492, 1596552, 3670514, 1711795, 3455800, 1734398, 2575508, 3757337, 1879028, 3312862, 1653200, 212980, 2582229, 1161325, 676766, 2937944, 1475812, 3207507, 656280, 2995930, 1436594, 3255767, 905978, 391600, 19598, 2609360, 3780779, 2424044, 1218862, 3209334, 1481205, 576138, 2887630, 1450844, 691242, 2945542, 1342811, 541085, 2998030, 1147200, 2533459, 1136751, 444571, 2828344, 3890253, 1680190, 3420588, 914544, 2926513, 1469772, 3204469, 4077973, 1689576, 3512578, 1626329, 813164, 3011634, 1636602, 3417880, 4178523, 1965439, 2580562, 1160303, 3180072, 4065775, 2060038, 3636078, 1687737, 652159, 2521396, 1267196, 633616, 2792889, 1130102, 441229, 2689873, 3821017, 2171948, 1085974, 3142566, 1447803, 2665796, 1873418, 3542786, 1641415, 3420268, 914186, 2887068, 1450392, 731694, 2965408, 1138728, 569706, 161391]
def lead2Data : List Nat := [2476319, 1176788, 396685, 2997308, 893056, 2916129, 3927305, 1970492]
def lead3Data : List Nat := [4040170, 1958714, 917968, 3518592, 1414340, 3176771, 4187946, 1970493]
def tailBData : List Nat := [1584202, 668621, 2810409, 1405204, 688960, 344480, 178756, 89720, 4504, 2252, 1144, 2476653, 1609510, 1077774, 415083, 77563, 2638342, 132260, 2489246, 3851042, 1801699, 3500410, 1413088, 3176127, 1464601, 3201541, 2382393, 2357569, 1185300, 3068731, 1391504, 317546, 2765192, 1382938, 3297528, 1155334, 3177570, 1465323, 327392, 170212, 85124, 2518643, 2725836, 1876420, 945068, 2941775, 1886874, 3549856, 1781786, 3490454, 1914308, 838906, 3025872, 3982177, 1997928, 1090354, 3024507, 1382293, 3160387, 653582, 33040, 8168, 2480165, 2406131, 1358374, 3285606, 4122133, 4161366, 1950363, 351986, 2782412, 1625140, 812570, 275965, 2607223, 1179789, 3772470, 1172926, 391181, 2736651, 3847655, 1925670, 3568894, 1654487, 955532, 484282, 111839, 2655822, 133476, 2734528, 1250646, 501843, 120961, 2482147, 2475333, 3955564, 1984640, 2568491, 1153925, 576962, 164659, 2682232, 1372162, 446556, 93489, 2522825, 2571120, 128916, 2732248, 1174433, 3255006, 905598, 391410, 2733193, 1174887, 801592, 2870037, 1441534, 3327168, 1156816, 578408, 289222, 2751012, 1623228, 830850, 3021502, 1380773, 3159627, 653544, 2626426, 1189751, 471053, 2704767, 878086, 309065, 161390]
def cycleData : List Nat := [2680256, 2244870, 1103044, 556888, 2754525, 1377280, 199184, 2695922, 1224139, 612600, 2506387, 627398, 2514002, 1126681, 63192, 2507677, 3723097, 4337287, 2044821, 349886, 185032, 92876, 46438, 2484612, 2408679, 1074037, 3013099, 2379162, 1059261, 3005387, 4109094, 1938742, 839051, 289223, 2751012, 1623228, 830850, 3021502, 1380773, 3159627, 653544, 2626426, 1189751, 471053, 2704767, 878086, 309065, 161390]

def entryData (i : Fin 4) : List Nat :=
  if i.val=0 then lead0Data ++ tailAData
  else if i.val=1 then lead1Data ++ tailAData
  else if i.val=2 then lead2Data ++ tailBData
  else lead3Data ++ tailBData
def entry (i : Fin 4) : List (List Nat × Nat) :=
  (entryData i).map (unpack 5)
def cycle : List (List Nat × Nat) := cycleData.map (unpack 5)

/-- Every coefficient, inlet, target word and entry length is checked using
the unchanged existing forward-prefix checker. -/
theorem entries_checked :
    ∀ i : Fin 4,
      walkOK ((target i,0)::entry i)=true ∧
      ((entry i).getLastD (target i,0)).1=cycleRoot ∧
      (target i).length=5 ∧
      (entry i).length=(if i.val<2 then 121 else 144) := by
  decide +kernel

theorem cycle_checked :
    walkOK ((cycleRoot,0)::cycle)=true ∧
    (cycle.getLastD (cycleRoot,0)).1=cycleRoot ∧
    cycle.length=48 := by
  decide +kernel

private theorem as_long {k n : Nat} {p z : List Nat}
    (h : BackPath Agent117.Back n p z) :
    p.length=k → BackPath (LongEdge k) n p z := by
  induction h with
  | refl p =>
      intro hp
      exact BackPath.refl p
  | @step p q z n edge tail ih =>
      intro hp
      have hc : LongCompatible p q := mem_prefixPredecessors_iff.mp edge
      exact BackPath.step ⟨hp,hc⟩ (ih (hc.length_eq.trans hp))

/-- Exact-width semantic paths for the existing cycle-power and rank-bound
theorems. No generic rank obstruction is re-proved, and no short-source
or globally coherent ordinary-orbit lift is asserted. -/
theorem long_paths (i : Fin 4) :
    BackPath (LongEdge 5) (if i.val<2 then 121 else 144) (target i) cycleRoot ∧
    BackPath (LongEdge 5) 48 cycleRoot cycleRoot := by
  have he := entries_checked i
  have hentry := as_long
    (walkOK_sound (entry i) (target i) 0 he.1) he.2.2.1
  rw [he.2.1,he.2.2.2] at hentry
  have hcycle := as_long
    (walkOK_sound cycle cycleRoot 0 cycle_checked.1) (by decide : cycleRoot.length=5)
  rw [cycle_checked.2.1,cycle_checked.2.2] at hcycle
  exact ⟨hentry,hcycle⟩

#print axioms entries_checked
#print axioms cycle_checked
#print axioms long_paths
end Direct196Overflow.SharedFiveCycle
