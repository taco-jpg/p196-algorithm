import P196.FoldedDFAMonitor.Native22CoreFacts.GraphSoundness
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part00
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part01
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part02
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part03
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part04
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part05
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part06
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part07
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part08
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part09
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part10
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part11
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part12
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part13
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part14
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part15
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part16
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part17
import P196.FoldedDFAMonitor.Native22CoreFacts.ParentData.Part18
import P196.FoldedDFAMonitor.Native22CoreFacts.SelectedData
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part00
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part01
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part02
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part03
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part04
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part05
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part06
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part07
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part08
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part09
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part10
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part11
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part12
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part13
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part14
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part15
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part16
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part17
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part18
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part19
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part20
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part21
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part22
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part23
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part24
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part25
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part26
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part27
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part28
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part29
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part30
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part31
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part32
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part33
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part34
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part35
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part36
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part37
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part38
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part39
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part40
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part41
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part42
import P196.FoldedDFAMonitor.Native22CoreFacts.WordData.Part43

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! Indexed access to the exact saved suffix graph. Each lookup reduces only its bounded literal chunk. -/

def baseCount : Nat := 935
def totalCount : Nat := 5571

def wordAt (i : Nat) : Word :=
  if i < 128 then WordData.Part00.words.getD (i - 0) ⟨[], none⟩ else
  if i < 256 then WordData.Part01.words.getD (i - 128) ⟨[], none⟩ else
  if i < 384 then WordData.Part02.words.getD (i - 256) ⟨[], none⟩ else
  if i < 512 then WordData.Part03.words.getD (i - 384) ⟨[], none⟩ else
  if i < 640 then WordData.Part04.words.getD (i - 512) ⟨[], none⟩ else
  if i < 768 then WordData.Part05.words.getD (i - 640) ⟨[], none⟩ else
  if i < 896 then WordData.Part06.words.getD (i - 768) ⟨[], none⟩ else
  if i < 1024 then WordData.Part07.words.getD (i - 896) ⟨[], none⟩ else
  if i < 1152 then WordData.Part08.words.getD (i - 1024) ⟨[], none⟩ else
  if i < 1280 then WordData.Part09.words.getD (i - 1152) ⟨[], none⟩ else
  if i < 1408 then WordData.Part10.words.getD (i - 1280) ⟨[], none⟩ else
  if i < 1536 then WordData.Part11.words.getD (i - 1408) ⟨[], none⟩ else
  if i < 1664 then WordData.Part12.words.getD (i - 1536) ⟨[], none⟩ else
  if i < 1792 then WordData.Part13.words.getD (i - 1664) ⟨[], none⟩ else
  if i < 1920 then WordData.Part14.words.getD (i - 1792) ⟨[], none⟩ else
  if i < 2048 then WordData.Part15.words.getD (i - 1920) ⟨[], none⟩ else
  if i < 2176 then WordData.Part16.words.getD (i - 2048) ⟨[], none⟩ else
  if i < 2304 then WordData.Part17.words.getD (i - 2176) ⟨[], none⟩ else
  if i < 2432 then WordData.Part18.words.getD (i - 2304) ⟨[], none⟩ else
  if i < 2560 then WordData.Part19.words.getD (i - 2432) ⟨[], none⟩ else
  if i < 2688 then WordData.Part20.words.getD (i - 2560) ⟨[], none⟩ else
  if i < 2816 then WordData.Part21.words.getD (i - 2688) ⟨[], none⟩ else
  if i < 2944 then WordData.Part22.words.getD (i - 2816) ⟨[], none⟩ else
  if i < 3072 then WordData.Part23.words.getD (i - 2944) ⟨[], none⟩ else
  if i < 3200 then WordData.Part24.words.getD (i - 3072) ⟨[], none⟩ else
  if i < 3328 then WordData.Part25.words.getD (i - 3200) ⟨[], none⟩ else
  if i < 3456 then WordData.Part26.words.getD (i - 3328) ⟨[], none⟩ else
  if i < 3584 then WordData.Part27.words.getD (i - 3456) ⟨[], none⟩ else
  if i < 3712 then WordData.Part28.words.getD (i - 3584) ⟨[], none⟩ else
  if i < 3840 then WordData.Part29.words.getD (i - 3712) ⟨[], none⟩ else
  if i < 3968 then WordData.Part30.words.getD (i - 3840) ⟨[], none⟩ else
  if i < 4096 then WordData.Part31.words.getD (i - 3968) ⟨[], none⟩ else
  if i < 4224 then WordData.Part32.words.getD (i - 4096) ⟨[], none⟩ else
  if i < 4352 then WordData.Part33.words.getD (i - 4224) ⟨[], none⟩ else
  if i < 4480 then WordData.Part34.words.getD (i - 4352) ⟨[], none⟩ else
  if i < 4608 then WordData.Part35.words.getD (i - 4480) ⟨[], none⟩ else
  if i < 4736 then WordData.Part36.words.getD (i - 4608) ⟨[], none⟩ else
  if i < 4864 then WordData.Part37.words.getD (i - 4736) ⟨[], none⟩ else
  if i < 4992 then WordData.Part38.words.getD (i - 4864) ⟨[], none⟩ else
  if i < 5120 then WordData.Part39.words.getD (i - 4992) ⟨[], none⟩ else
  if i < 5248 then WordData.Part40.words.getD (i - 5120) ⟨[], none⟩ else
  if i < 5376 then WordData.Part41.words.getD (i - 5248) ⟨[], none⟩ else
  if i < 5504 then WordData.Part42.words.getD (i - 5376) ⟨[], none⟩ else
  if i < 5571 then WordData.Part43.words.getD (i - 5504) ⟨[], none⟩ else
  ⟨[], none⟩

def parentAt (i : Nat) : Option Nat :=
  let j := i - baseCount
  if j < 256 then ParentData.Part00.parents.getD (j - 0) none else
  if j < 512 then ParentData.Part01.parents.getD (j - 256) none else
  if j < 768 then ParentData.Part02.parents.getD (j - 512) none else
  if j < 1024 then ParentData.Part03.parents.getD (j - 768) none else
  if j < 1280 then ParentData.Part04.parents.getD (j - 1024) none else
  if j < 1536 then ParentData.Part05.parents.getD (j - 1280) none else
  if j < 1792 then ParentData.Part06.parents.getD (j - 1536) none else
  if j < 2048 then ParentData.Part07.parents.getD (j - 1792) none else
  if j < 2304 then ParentData.Part08.parents.getD (j - 2048) none else
  if j < 2560 then ParentData.Part09.parents.getD (j - 2304) none else
  if j < 2816 then ParentData.Part10.parents.getD (j - 2560) none else
  if j < 3072 then ParentData.Part11.parents.getD (j - 2816) none else
  if j < 3328 then ParentData.Part12.parents.getD (j - 3072) none else
  if j < 3584 then ParentData.Part13.parents.getD (j - 3328) none else
  if j < 3840 then ParentData.Part14.parents.getD (j - 3584) none else
  if j < 4096 then ParentData.Part15.parents.getD (j - 3840) none else
  if j < 4352 then ParentData.Part16.parents.getD (j - 4096) none else
  if j < 4608 then ParentData.Part17.parents.getD (j - 4352) none else
  if j < 4636 then ParentData.Part18.parents.getD (j - 4608) none else
  none

def negativeIndices : List Nat := [926, 927, 928, 929, 930, 931, 932, 933, 934, 3, 4, 5, 6, 7, 8, 9, 0, 1736, 1, 2432, 937, 2433, 2434, 1740, 2957, 1742, 2, 62, 63, 64, 65, 66, 67, 1743, 2436, 945, 2437, 1746, 5396, 16, 17, 2439, 18, 19, 20, 21, 22, 23, 24, 1749, 1750, 2440, 1752, 2441, 4101, 1755, 2443, 3359, 1758, 1759, 15, 3360, 4685, 3362, 26, 27, 28, 29, 30, 31, 32, 25, 2448, 2449, 1765, 1766, 3363, 3364, 3365, 971, 33, 34, 35, 36, 37, 38, 1770, 1771, 4103, 3367, 3368, 3369, 1776, 1777, 4763, 4381, 1780, 1781, 3698, 1783, 39, 986, 40, 41, 42, 43, 44, 45, 1784, 4764, 1786, 2461, 991, 1788, 4495, 5044, 1791, 1792, 997, 5246, 1794, 1795, 46, 47, 48, 49, 50, 3377, 2466, 2467, 3703, 2469, 2470, 3938, 1803, 4498, 2473, 4111, 3382, 3383, 3941, 3385, 4257, 3387, 5046, 5085, 2483, 2484, 51, 52, 53, 54, 55, 56, 2485, 3390, 4692, 2488, 4261, 3393, 3394, 3395, 4117, 1826, 57, 58, 59, 60, 61, 3397, 4952, 3399, 4953, 4120, 5048, 3403, 75, 77, 78, 79, 80, 81, 82, 83, 1834, 1835, 2501, 1837, 1838, 2502, 1840, 5555, 1842, 3006, 1844, 69, 1845, 1846, 5316, 70, 1053, 1848, 71, 2506, 4395, 5559, 2509, 5159, 2511, 73, 89, 90, 91, 92, 93, 94, 95, 1855, 1856, 3723, 1858, 4608, 87, 1860, 99, 100, 102, 103, 104, 105, 106, 96, 5467, 3726, 3727, 1864, 2517, 1866, 1867, 4610, 4130, 1870, 115, 116, 117, 118, 119, 120, 2520, 2521, 107, 2522, 4701, 2524, 3417, 3418, 3419, 3962, 4612, 111, 3422, 114, 3964, 127, 128, 129, 130, 131, 132, 133, 121, 2532, 123, 2533, 3424, 3425, 3426, 3029, 3427, 126, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 2539, 4275, 2541, 145, 3735, 5091, 5222, 4845, 3433, 4137, 3435, 134, 137, 3436, 138, 3740, 3438, 139, 140, 1109, 3741, 141, 135, 136, 3742, 3441, 3442, 3443, 5011, 3445, 3446, 3744, 3448, 3449, 4963, 5162, 3452, 3453, 3747, 3455, 142, 3456, 143, 3457, 3748, 3749, 3460, 144, 3750, 5298, 3752, 146, 3464, 3753, 3754, 147, 2580, 3467, 2582, 3755, 2584, 3974, 1937, 148, 2586, 4784, 2588, 4850, 149, 150, 5014, 3760, 3761, 3978, 151, 3476, 3763, 3478, 3479, 4524, 3481, 3482, 3765, 154, 167, 168, 169, 170, 171, 172, 4146, 3485, 166, 3486, 5319, 175, 176, 177, 178, 179, 180, 4788, 1959, 1167, 2607, 3489, 5253, 1963, 2610, 3984, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 191, 1174, 1175, 192, 1966, 193, 1967, 1177, 1178, 1179, 1180, 1181, 1968, 185, 186, 1969, 187, 1183, 1970, 188, 2612, 189, 1185, 1971, 190, 1187, 2613, 1189, 1190, 1191, 1192, 1193, 1194, 2614, 194, 196, 1196, 197, 198, 1974, 199, 2615, 1199, 195, 1200, 1201, 202, 1202, 1203, 1204, 2616, 203, 200, 205, 3095, 206, 1206, 207, 1207, 208, 1977, 1208, 218, 1978, 219, 3492, 1210, 220, 1211, 221, 3493, 222, 209, 210, 212, 211, 213, 214, 216, 215, 217, 224, 3494, 225, 1979, 4150, 4626, 226, 3496, 227, 223, 1215, 1982, 1217, 3098, 228, 229, 230, 1219, 1984, 1985, 1222, 1223, 1224, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 1225, 1226, 1986, 3099, 242, 1988, 1989, 1990, 243, 3100, 2623, 244, 1233, 245, 246, 247, 248, 249, 250, 251, 252, 1993, 1994, 1995, 1237, 262, 1238, 1239, 263, 1240, 253, 254, 255, 256, 1996, 257, 1242, 1243, 1244, 258, 5357, 259, 260, 261, 2625, 1247, 1248, 1999, 264, 2000, 265, 1251, 266, 267, 268, 1252, 1253, 1254, 269, 5339, 1255, 1256, 2001, 2002, 2003, 270, 2004, 271, 272, 273, 3987, 2627, 274, 1262, 275, 4530, 4914, 2009, 1266, 4421, 276, 1268, 277, 278, 279, 280, 281, 1269, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 2011, 1271, 3106, 1273, 1274, 295, 3502, 296, 297, 298, 299, 300, 301, 302, 3991, 1277, 303, 5227, 1279, 3110, 304, 305, 2017, 2018, 1283, 2019, 1285, 306, 3779, 1286, 307, 2636, 1287, 1288, 308, 309, 310, 1289, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 2020, 5525, 1292, 3781, 323, 3782, 1295, 324, 325, 326, 327, 328, 329, 4424, 3115, 330, 3116, 331, 1299, 3117, 3118, 3119, 332, 2646, 1303, 1304, 3784, 3121, 3510, 1308, 2034, 333, 4719, 3512, 3125, 1313, 4632, 3126, 2039, 334, 4299, 335, 336, 337, 338, 3787, 1318, 1319, 1320, 339, 1321, 1322, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 362, 363, 1323, 2656, 2657, 2044, 2658, 407, 1328, 2659, 371, 372, 373, 374, 367, 2047, 3515, 368, 3516, 3131, 3132, 369, 3788, 2053, 3997, 2666, 3519, 3731, 3136, 2058, 3520, 375, 1343, 1344, 1873, 377, 1345, 1346, 378, 3998, 379, 1347, 3791, 2061, 2062, 1883, 3139, 376, 3140, 2673, 3141, 1188, 380, 3523, 381, 5477, 382, 4634, 2069, 2070, 4428, 3067, 4973, 3528, 3466, 2681, 1931, 397, 398, 399, 1363, 400, 1364, 401, 402, 403, 404, 405, 3148, 3036, 3969, 3149, 3038, 383, 3150, 3151, 3152, 1370, 2687, 384, 3437, 3153, 3041, 385, 388, 389, 390, 391, 4796, 392, 3530, 3439, 393, 386, 387, 3531, 4166, 3158, 3533, 3160, 3044, 2696, 3161, 3046, 4962, 5437, 3048, 394, 3052, 4907, 3055, 4413, 3163, 3058, 395, 3483, 3059, 396, 3799, 4006, 3166, 3088, 412, 413, 414, 415, 1386, 416, 417, 418, 4007, 3538, 1389, 2097, 3539, 2099, 3540, 4920, 1395, 4009, 2103, 4921, 4011, 2106, 2107, 4308, 4640, 2110, 2713, 2714, 410, 2715, 5343, 4545, 411, 5361, 2117, 2118, 1413, 427, 428, 1414, 429, 430, 431, 419, 1415, 4547, 421, 1744, 423, 433, 1852, 2720, 2721, 439, 440, 441, 442, 2722, 2723, 436, 2724, 4018, 2726, 4509, 3552, 2728, 2729, 444, 445, 3183, 446, 447, 448, 4643, 3554, 443, 3555, 5415, 4441, 5285, 2737, 4318, 1436, 450, 451, 452, 2139, 2140, 4319, 2142, 5457, 3413, 2143, 453, 454, 455, 456, 457, 458, 459, 460, 3192, 2145, 2146, 461, 462, 464, 2147, 465, 3819, 466, 3820, 1448, 467, 1449, 1450, 468, 469, 3195, 474, 4804, 472, 4321, 4979, 3199, 5026, 475, 3201, 482, 483, 484, 485, 4029, 480, 2158, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 2159, 3203, 2161, 3826, 2163, 3205, 538, 539, 540, 541, 542, 2165, 2166, 2042, 3827, 3828, 4186, 2043, 500, 501, 4981, 502, 503, 504, 3831, 2172, 2173, 2174, 5547, 4188, 3833, 515, 516, 517, 518, 519, 520, 521, 522, 523, 2177, 2178, 2179, 3834, 4555, 2182, 2183, 505, 2184, 2185, 3836, 4448, 3838, 2006, 2189, 5141, 2191, 506, 3840, 3841, 507, 2194, 5028, 508, 4451, 4419, 2197, 2198, 2199, 2200, 5235, 5513, 509, 2203, 510, 511, 4040, 4041, 2206, 2207, 3848, 4196, 3850, 3851, 2212, 4874, 5109, 5144, 4934, 512, 513, 3855, 3856, 3857, 3858, 3773, 1843, 2121, 4815, 4201, 4877, 514, 526, 527, 528, 529, 530, 531, 532, 2223, 4398, 2224, 2225, 2226, 2124, 2227, 5568, 4936, 3812, 3864, 2231, 533, 534, 535, 536, 537, 4745, 2233, 1535, 2234, 3866, 543, 544, 545, 546, 547, 548, 2236, 3246, 2238, 2239, 3247, 551, 552, 553, 554, 555, 549, 2241, 1741, 4340, 557, 558, 559, 560, 561, 2243, 2112, 2244, 2245, 568, 570, 571, 572, 573, 562, 5370, 3249, 3169, 4746, 3251, 3252, 5570, 576, 578, 579, 580, 581, 582, 3254, 3255, 3870, 3257, 588, 5265, 592, 593, 594, 595, 596, 597, 589, 1258, 3614, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 2808, 2258, 1561, 2526, 2809, 3260, 2811, 3872, 639, 640, 1566, 641, 642, 643, 644, 2662, 2813, 2814, 4465, 616, 2266, 617, 2267, 618, 2268, 619, 620, 3617, 614, 615, 621, 624, 2270, 2271, 625, 2272, 3535, 626, 2817, 3264, 4466, 3619, 3620, 2277, 2822, 2823, 2824, 3268, 3621, 627, 2827, 3875, 4665, 3800, 4346, 4882, 3273, 2832, 2289, 2290, 628, 629, 630, 631, 632, 5035, 4349, 3276, 3880, 633, 2837, 634, 635, 3278, 636, 2839, 5210, 2841, 2842, 2301, 2302, 2303, 2304, 637, 4217, 638, 2843, 4351, 2845, 3630, 2309, 645, 2847, 646, 647, 648, 649, 2848, 4065, 2850, 4575, 2852, 4067, 3634, 3635, 3636, 3637, 2858, 2859, 5452, 3639, 4670, 5038, 4512, 652, 653, 4223, 654, 655, 4754, 2327, 2864, 4072, 4073, 650, 1633, 656, 657, 658, 2331, 1634, 659, 3296, 2868, 2535, 4580, 3298, 660, 661, 2871, 662, 663, 664, 2872, 3299, 2874, 2875, 667, 2341, 668, 669, 670, 671, 2876, 2877, 2878, 2879, 2880, 2881, 2348, 665, 2882, 4673, 3301, 4674, 3303, 4675, 2888, 3305, 2890, 675, 677, 678, 679, 2358, 3790, 680, 2359, 673, 3896, 2360, 3650, 4676, 3898, 4230, 4080, 2896, 682, 683, 684, 3311, 3142, 685, 2898, 3655, 4755, 688, 689, 691, 5469, 692, 693, 694, 3314, 2828, 2282, 4181, 3657, 3658, 3469, 686, 3317, 4620, 5367, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 2906, 727, 728, 729, 2907, 4083, 2909, 4364, 2911, 2382, 1683, 1684, 712, 2912, 714, 715, 716, 717, 718, 719, 720, 721, 722, 4234, 3322, 713, 3323, 3324, 723, 724, 725, 726, 730, 731, 732, 733, 3906, 734, 2918, 3907, 2920, 3908, 736, 737, 738, 739, 740, 741, 3328, 3909, 4482, 735, 5368, 742, 743, 4367, 2927, 2928, 744, 3333, 3913, 4238, 4484, 745, 746, 3673, 747, 748, 749, 2933, 2934, 752, 753, 754, 755, 756, 757, 2935, 2407, 3674, 751, 5538, 760, 3340, 761, 4370, 3342, 762, 763, 764, 765, 766, 1715, 767, 3343, 4486, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 781, 782, 4487, 783, 784, 785, 786, 787, 788, 789, 790, 791, 793, 794, 795, 3679, 796, 797, 798, 2945, 799, 800, 802, 803, 804, 3680, 805, 806, 801, 809, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 827, 2419, 828, 830, 833, 834, 5270, 835, 2948, 836, 837, 838, 839, 840, 841, 4928, 866, 3921, 867, 868, 843, 845, 4096, 2130, 846, 850, 851, 4760, 2424, 852, 853, 855, 856, 2425, 2426, 857, 858, 3924, 859, 860, 861, 862, 1730, 863, 864, 3925, 865, 869, 870, 5464, 871, 872, 876, 877, 878, 879, 880, 881, 4375, 882, 873, 874, 875, 883, 884, 1731, 885, 886, 888, 889, 890, 3351, 891, 892, 4761, 893, 3687, 894, 895, 896, 897, 4376, 898, 3689, 899, 900, 902, 3690, 4591, 903, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925]

theorem index_count : negativeIndices.length = 1716 := by
  decide +kernel

#print axioms index_count
end Agent104.DFASafety.Native22CoreFacts
