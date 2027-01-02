import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeSixExact

/-! Conditional exact seam for the SAME six-exit history. The row-24 and
port premises are literal consequences of the existing selected six arm;
the left ports are its original one-step carry recurrence. The separate
finite certificate concerns only a relaxed five-row port graph, not
actual attainability, the original DFA, or the original first-hit claim. -/
namespace Actual196SixSelectedCenterPortFrontier
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem center_scalar (i h g f e : Nat)
    (hi : i≤18)
    (ri : SevenColumn.carry i 0=1)
    (rh : SevenColumn.carry h 1=0)
    (rg : SevenColumn.carry g 0=0)
    (rf : SevenColumn.carry f 1=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i 0)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h 1)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g 0)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f 1) :
    i=10 ∧ h=0 ∧ g=2 ∧ f=4 ∧ e=10 := by
  have hiLo : 10≤i := by unfold SevenColumn.carry at ri; omega
  have hhLo : h+1<10 := by unfold SevenColumn.carry at rh; omega
  have hgLo : g<10 := by unfold SevenColumn.carry at rg; omega
  have hfLo : f+1<10 := by unfold SevenColumn.carry at rf; omega
  unfold SevenColumn.lowDigit at ih hg gf fe
  rw [Nat.mod_eq_of_lt hhLo] at hg
  simp only [Nat.add_zero] at gf ih
  rw [Nat.mod_eq_of_lt hgLo] at gf
  rw [Nat.mod_eq_of_lt hfLo] at fe
  omega

theorem original_six_center_frontier
    (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hL : 49≤L)
    (hi24 : columnSum i L 24=4)
    (hh24 : columnSum h L 24=9)
    (hg24 : columnSum g L 24=9)
    (hf24 : columnSum f L 24=18)
    (li24 : DecimalDigits.carry (columnSum i L) 24=0)
    (lh24 : DecimalDigits.carry (columnSum h L) 24=1)
    (lg24 : DecimalDigits.carry (columnSum g L) 24=0)
    (lf24 : DecimalDigits.carry (columnSum f L) 24=1)
    (ri25 : DecimalDigits.carry (columnSum i L) (L-25)=1)
    (rh25 : DecimalDigits.carry (columnSum h L) (L-25)=0)
    (rg25 : DecimalDigits.carry (columnSum g L) (L-25)=0)
    (rf25 : DecimalDigits.carry (columnSum f L) (L-25)=0) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    51≤L ∧ (L=51 →
      columnSum i L 25=10 ∧ columnSum h L 25=0 ∧
      columnSum g L 25=2 ∧ columnSum f L 25=4 ∧ columnSum e L 25=10) := by
  refine ⟨history,?_,?_⟩
  · have hn49 : L≠49 := by
      intro hw
      have hc : L-1-24=24 := by omega
      have hp : columnSum h L 24 % 2=0 := by
        unfold columnSum reflected
        rw [hc]
        omega
      rw [hh24] at hp
      omega
    have hn50 : L≠50 := by
      intro hw
      have hc : L-25=25 := by omega
      rw [hc] at ri25
      change SevenColumn.carry (columnSum i L 24) (DecimalDigits.carry (columnSum i L) 24)=1 at ri25
      rw [hi24,li24] at ri25
      unfold SevenColumn.carry at ri25
      omega
    omega
  · intro hw
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
      _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,_eleven⟩ := history.2
    have base := ports.previous_remaining.previous.previous.1
    have h25L : 25<L := by omega
    have li25 : DecimalDigits.carry (columnSum i L) 25=0 := by
      change SevenColumn.carry (columnSum i L 24) (DecimalDigits.carry (columnSum i L) 24)=_
      rw [hi24,li24]
      decide
    have lh25 : DecimalDigits.carry (columnSum h L) 25=1 := by
      change SevenColumn.carry (columnSum h L 24) (DecimalDigits.carry (columnSum h L) 24)=_
      rw [hh24,lh24]
      decide
    have lg25 : DecimalDigits.carry (columnSum g L) 25=0 := by
      change SevenColumn.carry (columnSum g L 24) (DecimalDigits.carry (columnSum g L) 24)=_
      rw [hg24,lg24]
      decide
    have lf25 : DecimalDigits.carry (columnSum f L) 25=1 := by
      change SevenColumn.carry (columnSum f L 24) (DecimalDigits.carry (columnSum f L) 24)=_
      rw [hf24,lf24]
      decide
    have hc : L-26=25 := by omega
    have ri := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 25 base.admissible_I h25L
    have rh := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 25 base.admissible_H h25L
    have rg := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 25 base.admissible_G h25L
    have rf := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 25 base.admissible_F h25L
    simp only [Nat.reduceAdd] at ri rh rg rf
    rw [ri25,hc,li25] at ri
    rw [rh25,hc,lh25] at rh
    rw [rg25,hc,lg25] at rg
    rw [rf25,hc,lf25] at rf
    have ih := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 25 base.admissible_I h25L base.mode_I
    have hg := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 25 base.admissible_H h25L base.mode_H
    have gf := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 25 base.admissible_G h25L base.mode_G
    have fe := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 25 base.admissible_F h25L base.mode_F
    simp only [Nat.reduceAdd] at ih hg gf fe
    rw [base.map_IH 25 h25L,hc,li25] at ih
    rw [base.map_HG 25 h25L,hc,lh25] at hg
    rw [base.map_GF 25 h25L,hc,lg25] at gf
    rw [base.map_FE 25 h25L,hc,lf25] at fe
    exact center_scalar (columnSum i L 25) (columnSum h L 25)
      (columnSum g L 25) (columnSum f L 25) (columnSum e L 25)
      (base.admissible_I.2.2.1 25 h25L) ri rh rg rf ih hg gf fe

/-! Relaxed local graph: a state packs the four left bits and four
reverse outgoing bits. An edge uses a fresh reverse incoming vector and
an I-weight, computing H,G,F,E via the existing SevenColumn functions.
This deliberately forgets the earlier J growing map and later E growing
map. Its saturation is a diagnostic against treating these eight bits as
a globally sufficient obstruction. -/
def bit (n j : Nat) : Nat := n / (2^j) % 2

def advance (state code : Nat) : Option Nat :=
  let a := state / 16
  let b := state % 16
  let c := code / 19
  let i := code % 19
  let h := SevenColumn.lowDigit i (bit a 0)+SevenColumn.lowDigit i (bit c 0)
  let g := SevenColumn.lowDigit h (bit a 1)+SevenColumn.lowDigit h (bit c 1)
  let f := SevenColumn.lowDigit g (bit a 2)+SevenColumn.lowDigit g (bit c 2)
  if c<16 ∧ SevenColumn.carry i (bit c 0)=bit b 0 ∧
      SevenColumn.carry h (bit c 1)=bit b 1 ∧
      SevenColumn.carry g (bit c 2)=bit b 2 ∧
      SevenColumn.carry f (bit c 3)=bit b 3 then
    some (16*(SevenColumn.carry i (bit a 0)+2*SevenColumn.carry h (bit a 1)+
      4*SevenColumn.carry g (bit a 2)+8*SevenColumn.carry f (bit a 3))+c)
  else none

def checkPath (row : Nat × Nat × Nat × Nat) : Bool :=
  match advance 161 row.2.1 with
  | none => false
  | some x => match advance x row.2.2.1 with
    | none => false
    | some y => advance y row.2.2.2 == some row.1

def certificates : List (Nat × Nat × Nat × Nat) := [
  (0, 10, 0, 0),
  (1, 10, 0, 19),
  (2, 10, 0, 38),
  (3, 10, 0, 57),
  (4, 10, 0, 76),
  (5, 10, 0, 95),
  (6, 10, 0, 114),
  (7, 10, 0, 133),
  (8, 10, 0, 152),
  (9, 10, 0, 171),
  (10, 10, 0, 190),
  (11, 10, 0, 209),
  (12, 10, 0, 228),
  (13, 10, 0, 247),
  (14, 10, 0, 266),
  (15, 10, 0, 285),
  (16, 10, 19, 10),
  (17, 10, 19, 29),
  (18, 10, 19, 48),
  (19, 10, 19, 67),
  (20, 10, 19, 86),
  (21, 10, 19, 105),
  (22, 10, 19, 124),
  (23, 10, 19, 143),
  (24, 10, 19, 162),
  (25, 10, 19, 181),
  (26, 10, 19, 200),
  (27, 10, 19, 219),
  (28, 10, 19, 238),
  (29, 10, 19, 257),
  (30, 10, 19, 276),
  (31, 10, 19, 295),
  (32, 10, 38, 5),
  (33, 10, 38, 24),
  (34, 10, 38, 43),
  (35, 10, 38, 62),
  (36, 10, 38, 81),
  (37, 10, 38, 100),
  (38, 10, 38, 119),
  (39, 10, 38, 138),
  (40, 10, 38, 157),
  (41, 10, 38, 176),
  (42, 10, 38, 195),
  (43, 10, 38, 214),
  (44, 10, 38, 233),
  (45, 10, 38, 252),
  (46, 10, 38, 271),
  (47, 10, 38, 290),
  (48, 29, 66, 15),
  (49, 29, 66, 33),
  (50, 29, 66, 53),
  (51, 29, 66, 71),
  (52, 29, 66, 91),
  (53, 29, 66, 109),
  (54, 29, 66, 129),
  (55, 29, 66, 147),
  (56, 29, 66, 167),
  (57, 29, 66, 185),
  (58, 29, 66, 205),
  (59, 29, 66, 223),
  (60, 29, 66, 243),
  (61, 29, 66, 261),
  (62, 29, 66, 281),
  (63, 29, 66, 299),
  (64, 10, 76, 3),
  (65, 10, 76, 21),
  (66, 10, 76, 41),
  (67, 10, 76, 59),
  (68, 10, 76, 79),
  (69, 10, 76, 97),
  (70, 10, 76, 117),
  (71, 10, 76, 135),
  (72, 10, 76, 155),
  (73, 10, 76, 173),
  (74, 10, 76, 193),
  (75, 10, 76, 211),
  (76, 10, 76, 231),
  (77, 10, 76, 249),
  (78, 10, 76, 269),
  (79, 10, 76, 287),
  (80, 10, 95, 13),
  (81, 10, 95, 31),
  (82, 10, 95, 51),
  (83, 10, 95, 69),
  (84, 10, 95, 89),
  (85, 10, 95, 107),
  (86, 10, 95, 127),
  (87, 10, 95, 145),
  (88, 10, 95, 165),
  (89, 10, 95, 183),
  (90, 10, 95, 203),
  (91, 10, 95, 221),
  (92, 10, 95, 241),
  (93, 10, 95, 259),
  (94, 10, 95, 279),
  (95, 10, 95, 297),
  (96, 10, 114, 8),
  (97, 10, 114, 26),
  (98, 10, 114, 46),
  (99, 10, 114, 64),
  (100, 10, 114, 84),
  (101, 10, 114, 102),
  (102, 10, 114, 122),
  (103, 10, 114, 140),
  (104, 10, 114, 160),
  (105, 10, 114, 178),
  (106, 10, 114, 198),
  (107, 10, 114, 216),
  (108, 10, 114, 236),
  (109, 10, 114, 254),
  (110, 10, 114, 274),
  (111, 10, 114, 292),
  (112, 29, 142, 17),
  (113, 29, 142, 36),
  (114, 29, 142, 55),
  (115, 29, 142, 74),
  (116, 29, 142, 93),
  (117, 29, 142, 112),
  (118, 29, 142, 131),
  (119, 29, 142, 150),
  (120, 29, 142, 169),
  (121, 29, 142, 188),
  (122, 29, 142, 207),
  (123, 29, 142, 226),
  (124, 29, 142, 245),
  (125, 29, 142, 264),
  (126, 29, 142, 283),
  (127, 29, 142, 302),
  (128, 10, 152, 2),
  (129, 10, 152, 20),
  (130, 10, 152, 39),
  (131, 10, 152, 58),
  (132, 10, 152, 78),
  (133, 10, 152, 96),
  (134, 10, 152, 115),
  (135, 10, 152, 134),
  (136, 10, 152, 154),
  (137, 10, 152, 172),
  (138, 10, 152, 191),
  (139, 10, 152, 210),
  (140, 10, 152, 230),
  (141, 10, 152, 248),
  (142, 10, 152, 267),
  (143, 10, 152, 286),
  (144, 10, 171, 12),
  (145, 10, 171, 30),
  (146, 10, 171, 49),
  (147, 10, 171, 68),
  (148, 10, 171, 88),
  (149, 10, 171, 106),
  (150, 10, 171, 125),
  (151, 10, 171, 144),
  (152, 10, 171, 164),
  (153, 10, 171, 182),
  (154, 10, 171, 201),
  (155, 10, 171, 220),
  (156, 10, 171, 240),
  (157, 10, 171, 258),
  (158, 10, 171, 277),
  (159, 10, 171, 296),
  (160, 10, 190, 7),
  (161, 10, 190, 25),
  (162, 10, 190, 44),
  (163, 10, 190, 63),
  (164, 10, 190, 83),
  (165, 10, 190, 101),
  (166, 10, 190, 120),
  (167, 10, 190, 139),
  (168, 10, 190, 159),
  (169, 10, 190, 177),
  (170, 10, 190, 196),
  (171, 10, 190, 215),
  (172, 10, 190, 235),
  (173, 10, 190, 253),
  (174, 10, 190, 272),
  (175, 10, 190, 291),
  (176, 29, 218, 16),
  (177, 29, 218, 35),
  (178, 29, 218, 54),
  (179, 29, 218, 72),
  (180, 29, 218, 92),
  (181, 29, 218, 111),
  (182, 29, 218, 130),
  (183, 29, 218, 148),
  (184, 29, 218, 168),
  (185, 29, 218, 187),
  (186, 29, 218, 206),
  (187, 29, 218, 224),
  (188, 29, 218, 244),
  (189, 29, 218, 263),
  (190, 29, 218, 282),
  (191, 29, 218, 300),
  (192, 10, 228, 4),
  (193, 10, 228, 23),
  (194, 10, 228, 42),
  (195, 10, 228, 60),
  (196, 10, 228, 80),
  (197, 10, 228, 99),
  (198, 10, 228, 118),
  (199, 10, 228, 136),
  (200, 10, 228, 156),
  (201, 10, 228, 175),
  (202, 10, 228, 194),
  (203, 10, 228, 212),
  (204, 10, 228, 232),
  (205, 10, 228, 251),
  (206, 10, 228, 270),
  (207, 10, 228, 288),
  (208, 29, 238, 9),
  (209, 29, 256, 32),
  (210, 29, 256, 51),
  (211, 29, 256, 70),
  (212, 29, 238, 85),
  (213, 29, 256, 108),
  (214, 29, 256, 127),
  (215, 29, 256, 146),
  (216, 29, 238, 161),
  (217, 29, 256, 184),
  (218, 29, 256, 203),
  (219, 29, 256, 222),
  (220, 29, 238, 237),
  (221, 29, 256, 260),
  (222, 29, 256, 279),
  (223, 29, 256, 298),
  (224, 10, 266, 9),
  (225, 29, 276, 27),
  (226, 10, 266, 47),
  (227, 10, 266, 65),
  (228, 10, 266, 85),
  (229, 29, 276, 103),
  (230, 10, 266, 123),
  (231, 10, 266, 141),
  (232, 10, 266, 161),
  (233, 29, 276, 179),
  (234, 10, 266, 199),
  (235, 10, 266, 217),
  (236, 10, 266, 237),
  (237, 29, 276, 255),
  (238, 10, 266, 275),
  (239, 10, 266, 293),
  (240, 67, 299, 18),
  (241, 29, 294, 37),
  (242, 29, 294, 56),
  (243, 29, 294, 75),
  (244, 67, 299, 94),
  (245, 29, 294, 113),
  (246, 29, 294, 132),
  (247, 29, 294, 151),
  (248, 67, 299, 170),
  (249, 29, 294, 189),
  (250, 29, 294, 208),
  (251, 29, 294, 227),
  (252, 67, 299, 246),
  (253, 29, 294, 265),
  (254, 29, 294, 284),
  (255, 29, 294, 303)
]

theorem relaxed_three_step_saturation :
    certificates.map (fun row => row.1) = List.range 256 ∧
    certificates.all checkPath = true := by
  constructor <;> decide

end Actual196SixSelectedCenterPortFrontier

#print axioms Actual196SixSelectedCenterPortFrontier.original_six_center_frontier
#print axioms Actual196SixSelectedCenterPortFrontier.relaxed_three_step_saturation
