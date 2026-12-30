import P196.Boundaries.Seam76.AssemblyMod11.Core

/-! Exact rec0 / N76 / V3 fixture data. The unknown seam has length 18.
The finite proofs check the literal geometry, predecessor stocks, charge
residues, coverage, 和 six-copy agreement; they do not assert existence of an accepted edge. -/
namespace N76AssemblyMod11

open Agent120.Neutral Agent2Exterior LatticeBand MovingWall

def rootHeads : List (List Nat) := [
  [17, 5, 0, 1, 13, 4, 14, 12, 9, 8, 15, 16, 17, 13, 17, 9, 1, 4, 4, 11, 8, 16, 0, 9, 14, 11, 9, 11, 6, 13, 18, 9, 4, 7, 17, 15, 9, 7, 13],
  [8, 13, 5, 1, 5, 8, 9, 8, 2, 18, 14, 13, 15, 12, 12, 7, 11, 5, 8, 6, 10, 15, 7, 10, 4, 7, 2, 2, 8, 10, 13, 8, 14, 11, 15, 14, 5, 17, 11],
  [17, 6, 11, 2, 10, 16, 18, 16, 5, 17, 10, 8, 12, 6, 5, 16, 2, 11, 16, 13, 1, 11, 16, 0, 9, 14, 4, 4, 17, 1, 7, 18, 9, 4, 12, 9, 12, 15, 4],
  [8, 14, 8, 4, 3, 8, 16, 16, 12, 13, 9, 9, 11, 9, 11, 12, 9, 4, 9, 11, 5, 3, 9, 7, 10, 4, 9, 8, 12, 9, 8, 16, 8, 14, 7, 3, 3, 9, 10],
  [17, 8, 17, 8, 6, 17, 13, 14, 6, 8, 0, 0, 4, 0, 4, 5, 9, 10, 9, 2, 11, 6, 18, 15, 0, 9, 18, 17, 4, 9, 18, 12, 18, 8, 15, 6, 7, 9, 1],
  [8, 16, 16, 16, 14, 14, 12, 9, 11, 14, 8, 0, 4, 4, 4, 9, 15, 0, 0, 12, 4, 8, 15, 15, 6, 10, 8, 17, 12, 14, 8, 12, 12, 17, 14, 12, 13, 16, 10],
  [17, 13, 14, 14, 10, 10, 6, 0, 4, 9, 17, 0, 8, 8, 9, 9, 10, 1, 1, 4, 9, 17, 11, 11, 14, 0, 18, 15, 6, 9, 18, 5, 6, 16, 10, 6, 8, 14, 1],
  [8, 12, 9, 10, 6, 2, 7, 6, 4, 14, 7, 8, 8, 16, 18, 9, 0, 2, 2, 5, 14, 7, 10, 4, 7, 5, 9, 15, 12, 16, 8, 14, 11, 13, 8, 7, 14, 13, 6]]

def outerBands : List (List Nat) := [
  [17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 15, 9, 7, 13],
  [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 17, 11],
  [6, 3, 9, 11, 5, 1, 15, 17, 5, 1, 7, 4, 15, 0, 17, 16, 18, 11, 15, 4],
  [10, 9, 13, 1, 7, 6, 7, 14, 13, 6, 8, 11, 10, 6, 8, 15, 16, 11, 8, 10],
  [2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 3, 18, 1],
  [3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 12, 11, 4, 5, 12, 10, 7, 8, 12, 10],
  [7, 4, 15, 0, 17, 16, 18, 11, 15, 4, 6, 3, 9, 11, 5, 1, 15, 17, 5, 1],
  [8, 11, 10, 6, 8, 15, 16, 11, 8, 10, 10, 9, 13, 1, 7, 6, 7, 14, 13, 6]]

def innerBands : List (List Nat) := [
  [10, 10, 4],
  [5, 2, 5],
  [10, 4, 10],
  [2, 5, 5],
  [4, 10, 10],
  [5, 5, 2]]

def displacement (t : Nat) : Nat := t * 10 / 76
def growth (t : Nat) : Nat := 1 - t % 2

def pieces (t : Nat) : Pieces :=
  let U := outerBands.getD (t % 8) []
  let V := innerBands.getD (t % 6) []
  let s := displacement t
  { B := rootHeads.getD (t % 8) []
    U := U
    left := U.take (s % 20)
    right := (List.range ((3 - s % 3) % 3)).map (fun j => V.getD ((s + j) % 3) 0)
    V := V
    C := (List.range ((2 + (t + 1) / 2) % 6)).map (fun j => V.getD (j % 3) 0) }

def trims (t : Nat) : Trims :=
  let s := displacement t
  let sn := displacement (t + 1)
  { pB := 1
    pJL := 1 + sn / 20 - s / 20
    pJR := 1 - ((sn + 2) / 3 - (s + 2) / 3)
    pC := 1 + ((pieces t).C.length + growth t) / 6 }

def edge (Q : Nat → List Nat) (t : Nat) : MWEdge :=
  makeEdge (pieces t) (pieces (t + 1)) (Q (t % 76)) (Q ((t + 1) % 76)) (trims t)

structure ChargeCase where
  start : Nat
  target : Nat
  steps : Nat
  residue : Nat
  deriving Repr

def firstA (c : ChargeCase) : Nat := advanceA (trims c.start) 4
def firstK (c : ChargeCase) : Nat := advanceK (trims c.start) 4
def targetA (c : ChargeCase) : Nat :=
  if c.steps = 1 then firstA c else advanceA (trims (c.start + 1)) (firstA c)
def targetK (c : ChargeCase) : Nat :=
  if c.steps = 1 then firstK c else advanceK (trims (c.start + 1)) (firstK c)

def CaseValid (limit : Nat) (c : ChargeCase) : Prop :=
  c.start < limit ∧ c.start + 1 < limit ∧ c.target < limit ∧
  c.start + c.steps = c.target ∧ (c.steps = 1 ∨ c.steps = 2) ∧
  (pieces c.start).C.reverse = (pieces c.start).C ∧
  (pieces c.start).C.length % 2 = 0 ∧
  2 ≤ firstA c ∧ 2 ≤ firstK c ∧
  (pieces c.target).C.length % 2 = 1 ∧ c.residue < 11 ∧
  (chargeOffset (pieces c.target) (targetA c) (targetK c) +
    chargeSlope (pieces c.target) (targetA c) * (c.residue : Int)) % 11 = 0

instance (limit : Nat) (c : ChargeCase) : Decidable (CaseValid limit c) := by
  unfold CaseValid
  infer_instance

def casesChecked (limit : Nat) (cs : List ChargeCase) : Bool :=
  cs.all (fun c => decide (CaseValid limit c))

theorem case_valid_of_checked {limit : Nat} {cs : List ChargeCase}
    (h : casesChecked limit cs = true) {c : ChargeCase} (hc : c ∈ cs) :
    CaseValid limit c := by
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

def firstCases : List ChargeCase := [
  ⟨0, 1, 1, 0⟩,
  ⟨0, 2, 2, 2⟩,
  ⟨4, 5, 1, 0⟩,
  ⟨4, 6, 2, 1⟩,
  ⟨8, 9, 1, 7⟩,
  ⟨8, 10, 2, 5⟩,
  ⟨12, 13, 1, 1⟩,
  ⟨12, 14, 2, 2⟩,
  ⟨16, 17, 1, 2⟩,
  ⟨16, 18, 2, 5⟩,
  ⟨20, 21, 1, 7⟩,
  ⟨20, 22, 2, 3⟩,
  ⟨24, 25, 1, 8⟩,
  ⟨24, 26, 2, 5⟩,
  ⟨28, 29, 1, 6⟩,
  ⟨28, 30, 2, 2⟩,
  ⟨32, 33, 1, 3⟩,
  ⟨32, 34, 2, 7⟩,
  ⟨36, 37, 1, 2⟩,
  ⟨36, 38, 2, 8⟩,
  ⟨40, 41, 1, 7⟩,
  ⟨40, 42, 2, 5⟩,
  ⟨44, 45, 1, 1⟩,
  ⟨44, 46, 2, 4⟩,
  ⟨48, 49, 1, 9⟩,
  ⟨48, 50, 2, 8⟩,
  ⟨52, 53, 1, 2⟩,
  ⟨52, 54, 2, 4⟩,
  ⟨56, 57, 1, 4⟩,
  ⟨56, 58, 2, 8⟩,
  ⟨60, 61, 1, 9⟩,
  ⟨60, 62, 2, 8⟩,
  ⟨64, 65, 1, 2⟩,
  ⟨64, 66, 2, 5⟩,
  ⟨68, 69, 1, 6⟩,
  ⟨68, 70, 2, 3⟩,
  ⟨72, 73, 1, 5⟩,
  ⟨72, 74, 2, 1⟩]

def seamTable : List (Nat × Nat) := [
  (1, 0),
  (2, 2),
  (5, 0),
  (6, 1),
  (9, 7),
  (10, 5),
  (13, 1),
  (14, 2),
  (17, 2),
  (18, 5),
  (21, 7),
  (22, 3),
  (25, 8),
  (26, 5),
  (29, 6),
  (30, 2),
  (33, 3),
  (34, 7),
  (37, 2),
  (38, 8),
  (41, 7),
  (42, 5),
  (45, 1),
  (46, 4),
  (49, 9),
  (50, 8),
  (53, 2),
  (54, 4),
  (57, 4),
  (58, 8),
  (61, 9),
  (62, 8),
  (65, 2),
  (66, 5),
  (69, 6),
  (70, 3),
  (73, 5),
  (74, 1)]

theorem first_cases_checked : casesChecked 76 firstCases = true := by decide +kernel

theorem first_cases_table : firstCases.map (fun c => (c.target, c.residue)) = seamTable := by
  decide +kernel

theorem seam_table_length : seamTable.length = 38 := by decide +kernel

theorem seam_table_coverage : seamTable.map Prod.fst =
    (List.range 76).filter (fun t => t % 4 == 1 || t % 4 == 2) := by
  decide +kernel

def copyCases (j : Nat) : List ChargeCase :=
  firstCases.map (fun c => ⟨c.start + 76 * j, c.target + 76 * j, c.steps, c.residue⟩)

def allCases : List ChargeCase := (List.range 6).flatMap copyCases

theorem copy_0_checked : casesChecked 456 (copyCases 0) = true := by decide +kernel

theorem copy_1_checked : casesChecked 456 (copyCases 1) = true := by decide +kernel

theorem copy_2_checked : casesChecked 456 (copyCases 2) = true := by decide +kernel

theorem copy_3_checked : casesChecked 456 (copyCases 3) = true := by decide +kernel

theorem copy_4_checked : casesChecked 456 (copyCases 4) = true := by decide +kernel

theorem copy_5_checked : casesChecked 456 (copyCases 5) = true := by decide +kernel

def observedTable : List (Nat × Nat) := [
  (1, 0),
  (2, 2),
  (5, 0),
  (6, 1),
  (9, 7),
  (10, 5),
  (13, 1),
  (14, 2),
  (17, 2),
  (18, 5),
  (21, 7),
  (22, 3),
  (25, 8),
  (26, 5),
  (29, 6),
  (30, 2),
  (33, 3),
  (34, 7),
  (37, 2),
  (38, 8),
  (41, 7),
  (42, 5),
  (45, 1),
  (46, 4),
  (49, 9),
  (50, 8),
  (53, 2),
  (54, 4),
  (57, 4),
  (58, 8),
  (61, 9),
  (62, 8),
  (65, 2),
  (66, 5),
  (69, 6),
  (70, 3),
  (73, 5),
  (74, 1),
  (77, 0),
  (78, 2),
  (81, 0),
  (82, 1),
  (85, 7),
  (86, 5),
  (89, 1),
  (90, 2),
  (93, 2),
  (94, 5),
  (97, 7),
  (98, 3),
  (101, 8),
  (102, 5),
  (105, 6),
  (106, 2),
  (109, 3),
  (110, 7),
  (113, 2),
  (114, 8),
  (117, 7),
  (118, 5),
  (121, 1),
  (122, 4),
  (125, 9),
  (126, 8),
  (129, 2),
  (130, 4),
  (133, 4),
  (134, 8),
  (137, 9),
  (138, 8),
  (141, 2),
  (142, 5),
  (145, 6),
  (146, 3),
  (149, 5),
  (150, 1),
  (153, 0),
  (154, 2),
  (157, 0),
  (158, 1),
  (161, 7),
  (162, 5),
  (165, 1),
  (166, 2),
  (169, 2),
  (170, 5),
  (173, 7),
  (174, 3),
  (177, 8),
  (178, 5),
  (181, 6),
  (182, 2),
  (185, 3),
  (186, 7),
  (189, 2),
  (190, 8),
  (193, 7),
  (194, 5),
  (197, 1),
  (198, 4),
  (201, 9),
  (202, 8),
  (205, 2),
  (206, 4),
  (209, 4),
  (210, 8),
  (213, 9),
  (214, 8),
  (217, 2),
  (218, 5),
  (221, 6),
  (222, 3),
  (225, 5),
  (226, 1),
  (229, 0),
  (230, 2),
  (233, 0),
  (234, 1),
  (237, 7),
  (238, 5),
  (241, 1),
  (242, 2),
  (245, 2),
  (246, 5),
  (249, 7),
  (250, 3),
  (253, 8),
  (254, 5),
  (257, 6),
  (258, 2),
  (261, 3),
  (262, 7),
  (265, 2),
  (266, 8),
  (269, 7),
  (270, 5),
  (273, 1),
  (274, 4),
  (277, 9),
  (278, 8),
  (281, 2),
  (282, 4),
  (285, 4),
  (286, 8),
  (289, 9),
  (290, 8),
  (293, 2),
  (294, 5),
  (297, 6),
  (298, 3),
  (301, 5),
  (302, 1),
  (305, 0),
  (306, 2),
  (309, 0),
  (310, 1),
  (313, 7),
  (314, 5),
  (317, 1),
  (318, 2),
  (321, 2),
  (322, 5),
  (325, 7),
  (326, 3),
  (329, 8),
  (330, 5),
  (333, 6),
  (334, 2),
  (337, 3),
  (338, 7),
  (341, 2),
  (342, 8),
  (345, 7),
  (346, 5),
  (349, 1),
  (350, 4),
  (353, 9),
  (354, 8),
  (357, 2),
  (358, 4),
  (361, 4),
  (362, 8),
  (365, 9),
  (366, 8),
  (369, 2),
  (370, 5),
  (373, 6),
  (374, 3),
  (377, 5),
  (378, 1),
  (381, 0),
  (382, 2),
  (385, 0),
  (386, 1),
  (389, 7),
  (390, 5),
  (393, 1),
  (394, 2),
  (397, 2),
  (398, 5),
  (401, 7),
  (402, 3),
  (405, 8),
  (406, 5),
  (409, 6),
  (410, 2),
  (413, 3),
  (414, 7),
  (417, 2),
  (418, 8),
  (421, 7),
  (422, 5),
  (425, 1),
  (426, 4),
  (429, 9),
  (430, 8),
  (433, 2),
  (434, 4),
  (437, 4),
  (438, 8),
  (441, 9),
  (442, 8),
  (445, 2),
  (446, 5),
  (449, 6),
  (450, 3),
  (453, 5),
  (454, 1)]

theorem all_cases_table : allCases.map (fun c => (c.target, c.residue)) = observedTable := by
  decide +kernel

theorem observed_table_length : observedTable.length = 228 := by decide +kernel

theorem observed_table_coverage : observedTable.map Prod.fst =
    (List.range 456).filter (fun t => t % 4 == 1 || t % 4 == 2) := by
  decide +kernel

theorem six_copy_consistency : observedTable.map (fun p => (p.1 % 76, p.2)) =
    (List.replicate 6 seamTable).flatten := by
  decide +kernel

end N76AssemblyMod11
