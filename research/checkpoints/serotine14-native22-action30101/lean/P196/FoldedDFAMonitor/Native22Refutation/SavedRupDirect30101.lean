import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

/-! Exact local consequence for saved action30101. The proof follows the
saved595 hints, preserves numeric variables and literal signs, and uses
ordinary propositions with unchanged Std CNF semantics. No new RUP checker. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def hint000 : CNF.Clause Nat := [(5178, false)]
def hint001 : CNF.Clause Nat := [(260, false), (5178, true)]
def hint002 : CNF.Clause Nat := [(9588, false)]
def hint003 : CNF.Clause Nat := [(4089, false), (9588, true)]
def hint004 : CNF.Clause Nat := [(9589, false)]
def hint005 : CNF.Clause Nat := [(4090, false), (9589, true)]
def hint006 : CNF.Clause Nat := [(5164, false)]
def hint007 : CNF.Clause Nat := [(246, false), (5164, true)]
def hint008 : CNF.Clause Nat := [(11254, false)]
def hint009 : CNF.Clause Nat := [(1450, false), (11254, true)]
def hint010 : CNF.Clause Nat := [(5171, false)]
def hint011 : CNF.Clause Nat := [(253, false), (5171, true)]
def hint012 : CNF.Clause Nat := [(5172, false)]
def hint013 : CNF.Clause Nat := [(254, false), (5172, true)]
def hint014 : CNF.Clause Nat := [(6646, false)]
def hint015 : CNF.Clause Nat := [(3246, false), (6646, true)]
def hint016 : CNF.Clause Nat := [(8376, false)]
def hint017 : CNF.Clause Nat := [(56, false), (8376, true)]
def hint018 : CNF.Clause Nat := [(8368, false)]
def hint019 : CNF.Clause Nat := [(47, false), (8368, true)]
def hint020 : CNF.Clause Nat := [(6515, false)]
def hint021 : CNF.Clause Nat := [(3203, false), (6515, true)]
def hint022 : CNF.Clause Nat := [(43, false)]
def hint023 : CNF.Clause Nat := [(10391, true), (43, true)]
def hint024 : CNF.Clause Nat := [(10391, false), (11672, true)]
def hint025 : CNF.Clause Nat := [(11672, false), (11501, true)]
def hint026 : CNF.Clause Nat := [(12036, false)]
def hint027 : CNF.Clause Nat := [(11506, false)]
def hint028 : CNF.Clause Nat := [(11505, false)]
def hint029 : CNF.Clause Nat := [(11514, false)]
def hint030 : CNF.Clause Nat := [(880, false), (900, false)]
def hint031 : CNF.Clause Nat := [(880, false), (901, false)]
def hint032 : CNF.Clause Nat := [(880, false), (6046, false)]
def hint033 : CNF.Clause Nat := [(880, false), (6137, false)]
def hint034 : CNF.Clause Nat := [(880, false), (6507, false)]
def hint035 : CNF.Clause Nat := [(880, false), (6693, false)]
def hint036 : CNF.Clause Nat := [(880, false), (6753, false)]
def hint037 : CNF.Clause Nat := [(880, false), (7043, false)]
def hint038 : CNF.Clause Nat := [(880, false), (7294, false)]
def hint039 : CNF.Clause Nat := [(880, false), (5163, false)]
def hint040 : CNF.Clause Nat := [(880, false), (8999, false)]
def hint041 : CNF.Clause Nat := [(880, false), (9532, false)]
def hint042 : CNF.Clause Nat := [(11501, false), (880, false), (11903, true)]
def hint043 : CNF.Clause Nat := [(11693, false), (5019, false), (5039, true), (11500, true), (11510, true)]
def hint044 : CNF.Clause Nat := [(37, false), (10314, true)]
def hint045 : CNF.Clause Nat := [(37, false), (10550, true)]
def hint046 : CNF.Clause Nat := [(37, false), (5354, true)]
def hint047 : CNF.Clause Nat := [(7126, false), (5019, false)]
def hint048 : CNF.Clause Nat := [(7175, false), (5019, false)]
def hint049 : CNF.Clause Nat := [(7208, false), (5019, false)]
def hint050 : CNF.Clause Nat := [(7272, false), (5019, false)]
def hint051 : CNF.Clause Nat := [(7430, false), (5019, false)]
def hint052 : CNF.Clause Nat := [(7524, false), (5019, false)]
def hint053 : CNF.Clause Nat := [(7753, false), (5019, false)]
def hint054 : CNF.Clause Nat := [(7887, false), (5019, false)]
def hint055 : CNF.Clause Nat := [(8681, false), (5019, false)]
def hint056 : CNF.Clause Nat := [(8697, false), (5019, false)]
def hint057 : CNF.Clause Nat := [(8736, false), (5019, false)]
def hint058 : CNF.Clause Nat := [(10072, false), (5019, false)]
def hint059 : CNF.Clause Nat := [(11488, false), (5019, false)]
def hint060 : CNF.Clause Nat := [(11487, false), (5019, false)]
def hint061 : CNF.Clause Nat := [(11486, false), (5019, false)]
def hint062 : CNF.Clause Nat := [(11485, false), (5019, false)]
def hint063 : CNF.Clause Nat := [(11484, false), (5019, false)]
def hint064 : CNF.Clause Nat := [(11483, false), (5019, false)]
def hint065 : CNF.Clause Nat := [(11482, false), (5019, false)]
def hint066 : CNF.Clause Nat := [(11481, false), (5019, false)]
def hint067 : CNF.Clause Nat := [(11480, false), (5019, false)]
def hint068 : CNF.Clause Nat := [(11479, false), (5019, false)]
def hint069 : CNF.Clause Nat := [(11478, false), (5019, false)]
def hint070 : CNF.Clause Nat := [(11477, false), (5019, false)]
def hint071 : CNF.Clause Nat := [(11476, false), (5019, false)]
def hint072 : CNF.Clause Nat := [(11475, false), (5019, false)]
def hint073 : CNF.Clause Nat := [(11474, false), (5019, false)]
def hint074 : CNF.Clause Nat := [(11473, false), (5019, false)]
def hint075 : CNF.Clause Nat := [(11472, false), (5019, false)]
def hint076 : CNF.Clause Nat := [(11471, false), (5019, false)]
def hint077 : CNF.Clause Nat := [(10211, false), (5019, false)]
def hint078 : CNF.Clause Nat := [(11490, false), (5019, false), (5039, true)]
def hint079 : CNF.Clause Nat := [(5442, true), (37, false), (5019, false), (5039, true), (5440, true), (5478, true), (10216, false), (10392, true), (10400, true), (10835, true), (11510, true)]
def hint080 : CNF.Clause Nat := [(5202, false), (5039, true)]
def hint081 : CNF.Clause Nat := [(5849, false), (5039, true)]
def hint082 : CNF.Clause Nat := [(11626, false), (5039, true)]
def hint083 : CNF.Clause Nat := [(2903, false), (5039, true)]
def hint084 : CNF.Clause Nat := [(3790, false), (5039, true)]
def hint085 : CNF.Clause Nat := [(7819, false), (5039, true)]
def hint086 : CNF.Clause Nat := [(10231, false), (5039, true)]
def hint087 : CNF.Clause Nat := [(5040, false), (5039, true)]
def hint088 : CNF.Clause Nat := [(10232, true), (5039, true)]
def hint089 : CNF.Clause Nat := [(11504, false), (5039, true)]
def hint090 : CNF.Clause Nat := [(11503, false), (5039, true), (5040, true)]
def hint091 : CNF.Clause Nat := [(5354, false), (3206, false), (5440, true)]
def hint092 : CNF.Clause Nat := [(5449, false), (5478, true)]
def hint093 : CNF.Clause Nat := [(5142, false), (5039, true), (10392, true)]
def hint094 : CNF.Clause Nat := [(10216, false), (1319, false), (10231, true)]
def hint095 : CNF.Clause Nat := [(10216, false), (1353, false)]
def hint096 : CNF.Clause Nat := [(1448, false), (10216, false)]
def hint097 : CNF.Clause Nat := [(10216, false), (1432, false)]
def hint098 : CNF.Clause Nat := [(10216, false), (1433, false)]
def hint099 : CNF.Clause Nat := [(10216, false), (1438, false)]
def hint100 : CNF.Clause Nat := [(10216, false), (1451, false), (10231, true)]
def hint101 : CNF.Clause Nat := [(10216, false), (1441, false)]
def hint102 : CNF.Clause Nat := [(10216, false), (1363, false), (10231, true)]
def hint103 : CNF.Clause Nat := [(10216, false), (1431, false), (10211, true)]
def hint104 : CNF.Clause Nat := [(6249, false), (900, true), (901, true)]
def hint105 : CNF.Clause Nat := [(6640, false), (900, true), (901, true)]
def hint106 : CNF.Clause Nat := [(901, true), (5039, true), (11517, false)]
def hint107 : CNF.Clause Nat := [(3150, false), (6046, true)]
def hint108 : CNF.Clause Nat := [(3370, false), (6137, true)]
def hint109 : CNF.Clause Nat := [(3194, false), (6507, true)]
def hint110 : CNF.Clause Nat := [(3260, false), (6693, true)]
def hint111 : CNF.Clause Nat := [(3282, false), (6753, true)]
def hint112 : CNF.Clause Nat := [(3348, false), (7043, true)]
def hint113 : CNF.Clause Nat := [(7275, false), (7294, true)]
def hint114 : CNF.Clause Nat := [(245, false), (5163, true)]
def hint115 : CNF.Clause Nat := [(2578, false), (8999, true)]
def hint116 : CNF.Clause Nat := [(9512, false), (9532, true)]
def hint117 : CNF.Clause Nat := [(11903, false), (11489, true)]
def hint118 : CNF.Clause Nat := [(10550, false), (10313, true)]
def hint119 : CNF.Clause Nat := [(5354, false), (3418, false)]
def hint120 : CNF.Clause Nat := [(5354, false), (3356, false)]
def hint121 : CNF.Clause Nat := [(5354, false), (3202, false)]
def hint122 : CNF.Clause Nat := [(5354, false), (3457, true)]
def hint123 : CNF.Clause Nat := [(5354, false), (3384, false), (7819, true)]
def hint124 : CNF.Clause Nat := [(1783, false), (7126, true)]
def hint125 : CNF.Clause Nat := [(1607, false), (7175, true)]
def hint126 : CNF.Clause Nat := [(1651, false), (7208, true)]
def hint127 : CNF.Clause Nat := [(1695, false), (7272, true)]
def hint128 : CNF.Clause Nat := [(1915, false), (7753, true)]
def hint129 : CNF.Clause Nat := [(2113, false), (10072, true)]
def hint130 : CNF.Clause Nat := [(1057, false), (10211, true)]
def hint131 : CNF.Clause Nat := [(2949, false), (10211, true)]
def hint132 : CNF.Clause Nat := [(10232, false), (4695, false), (10211, true)]
def hint133 : CNF.Clause Nat := [(10232, false), (4629, false), (10211, true)]
def hint134 : CNF.Clause Nat := [(5442, false), (5445, false)]
def hint135 : CNF.Clause Nat := [(6647, false), (2903, true)]
def hint136 : CNF.Clause Nat := [(1143, false), (10231, true)]
def hint137 : CNF.Clause Nat := [(1099, false), (10231, true)]
def hint138 : CNF.Clause Nat := [(64, false), (10231, true)]
def hint139 : CNF.Clause Nat := [(1077, false), (10231, true)]
def hint140 : CNF.Clause Nat := [(2133, false), (10231, true)]
def hint141 : CNF.Clause Nat := [(2287, false), (10231, true)]
def hint142 : CNF.Clause Nat := [(2243, false), (10231, true)]
def hint143 : CNF.Clause Nat := [(2595, false), (10231, true)]
def hint144 : CNF.Clause Nat := [(2727, false), (10231, true)]
def hint145 : CNF.Clause Nat := [(2859, false), (10231, true)]
def hint146 : CNF.Clause Nat := [(2969, false), (10231, true)]
def hint147 : CNF.Clause Nat := [(2991, false), (10231, true)]
def hint148 : CNF.Clause Nat := [(3167, false), (10231, true)]
def hint149 : CNF.Clause Nat := [(3211, false), (10231, true)]
def hint150 : CNF.Clause Nat := [(3255, false), (10231, true)]
def hint151 : CNF.Clause Nat := [(3277, false), (10231, true)]
def hint152 : CNF.Clause Nat := [(3299, false), (10231, true)]
def hint153 : CNF.Clause Nat := [(3365, false), (10231, true)]
def hint154 : CNF.Clause Nat := [(4098, false), (10231, true)]
def hint155 : CNF.Clause Nat := [(4032, false), (10231, true)]
def hint156 : CNF.Clause Nat := [(4054, false), (10231, true)]
def hint157 : CNF.Clause Nat := [(1011, false), (10231, true)]
def hint158 : CNF.Clause Nat := [(5203, false), (5040, true)]
def hint159 : CNF.Clause Nat := [(5850, false), (5040, true)]
def hint160 : CNF.Clause Nat := [(11627, false), (5040, true)]
def hint161 : CNF.Clause Nat := [(10344, false), (5040, true)]
def hint162 : CNF.Clause Nat := [(2904, false), (5040, true)]
def hint163 : CNF.Clause Nat := [(3791, false), (5040, true)]
def hint164 : CNF.Clause Nat := [(5039, true), (5040, true), (12003, false)]
def hint165 : CNF.Clause Nat := [(11491, false), (5019, false), (5040, true)]
def hint166 : CNF.Clause Nat := [(10232, false), (5828, false)]
def hint167 : CNF.Clause Nat := [(10232, false), (5783, false)]
def hint168 : CNF.Clause Nat := [(10232, false), (6014, false)]
def hint169 : CNF.Clause Nat := [(10232, false), (4714, false)]
def hint170 : CNF.Clause Nat := [(5181, false), (5039, true), (10232, false)]
def hint171 : CNF.Clause Nat := [(4712, false), (10232, false)]
def hint172 : CNF.Clause Nat := [(10232, false), (4697, false)]
def hint173 : CNF.Clause Nat := [(10232, false), (4702, false)]
def hint174 : CNF.Clause Nat := [(10232, false), (4648, false)]
def hint175 : CNF.Clause Nat := [(10232, false), (4705, false)]
def hint176 : CNF.Clause Nat := [(10232, false), (4696, false)]
def hint177 : CNF.Clause Nat := [(10232, false), (4803, false), (10231, true)]
def hint178 : CNF.Clause Nat := [(10232, false), (4715, false), (10231, true)]
def hint179 : CNF.Clause Nat := [(11705, false), (11504, true)]
def hint180 : CNF.Clause Nat := [(5432, false), (5449, true)]
def hint181 : CNF.Clause Nat := [(5528, false), (5142, true)]
def hint182 : CNF.Clause Nat := [(11580, false), (5142, true)]
def hint183 : CNF.Clause Nat := [(10216, false), (1451, true), (5039, true), (5040, true), (5772, false), (5783, true), (10231, true)]
def hint184 : CNF.Clause Nat := [(10829, false), (1363, true), (10216, false), (10344, true)]
def hint185 : CNF.Clause Nat := [(3414, false), (6249, true)]
def hint186 : CNF.Clause Nat := [(3238, false), (6640, true)]
def hint187 : CNF.Clause Nat := [(1699, false), (7275, true)]
def hint188 : CNF.Clause Nat := [(4038, false), (9512, true)]
def hint189 : CNF.Clause Nat := [(11489, false), (12020, true)]
def hint190 : CNF.Clause Nat := [(10313, false), (3195, false), (10835, true)]
def hint191 : CNF.Clause Nat := [(3457, false), (6364, true)]
def hint192 : CNF.Clause Nat := [(5166, false), (1695, true), (5202, true), (5203, true)]
def hint193 : CNF.Clause Nat := [(11983, false), (4629, true), (5039, true), (10232, false)]
def hint194 : CNF.Clause Nat := [(11981, false), (4629, true), (4648, true), (5019, false), (11490, true), (11491, true)]
def hint195 : CNF.Clause Nat := [(5354, false), (3212, false), (5445, true)]
def hint196 : CNF.Clause Nat := [(3247, false), (6647, true)]
def hint197 : CNF.Clause Nat := [(11511, false), (2727, true), (5039, true)]
def hint198 : CNF.Clause Nat := [(5162, false), (5202, true), (5203, true)]
def hint199 : CNF.Clause Nat := [(5848, true), (5849, true), (5850, true)]
def hint200 : CNF.Clause Nat := [(10828, false), (10344, true)]
def hint201 : CNF.Clause Nat := [(10831, false), (10344, true)]
def hint202 : CNF.Clause Nat := [(10834, false), (10344, true)]
def hint203 : CNF.Clause Nat := [(10853, false), (10344, true)]
def hint204 : CNF.Clause Nat := [(10848, false), (10344, true)]
def hint205 : CNF.Clause Nat := [(7818, false), (2904, true)]
def hint206 : CNF.Clause Nat := [(2903, true), (2902, true), (2904, true)]
def hint207 : CNF.Clause Nat := [(3159, false), (2904, true), (5354, false)]
def hint208 : CNF.Clause Nat := [(6258, false), (3790, true), (3791, true)]
def hint209 : CNF.Clause Nat := [(7875, false), (3790, true), (3791, true), (7887, true)]
def hint210 : CNF.Clause Nat := [(11525, false), (12003, true)]
def hint211 : CNF.Clause Nat := [(11950, false), (2949, true), (2969, true), (11473, true), (11474, true), (11475, true), (11476, true), (11479, true), (11481, true), (11482, true), (11485, true), (11488, true), (11491, true)]
def hint212 : CNF.Clause Nat := [(11938, false), (2113, true), (2133, true), (11473, true), (11474, true), (11475, true), (11476, true), (11479, true), (11481, true), (11482, true), (11485, true), (11486, true), (11488, true), (11491, true)]
def hint213 : CNF.Clause Nat := [(5760, false), (5783, true)]
def hint214 : CNF.Clause Nat := [(11016, false), (5783, true)]
def hint215 : CNF.Clause Nat := [(11557, false), (6014, true)]
def hint216 : CNF.Clause Nat := [(263, false), (5181, true)]
def hint217 : CNF.Clause Nat := [(5354, false), (3197, false), (5432, true)]
def hint218 : CNF.Clause Nat := [(2640, false), (5528, true)]
def hint219 : CNF.Clause Nat := [(11736, false), (11580, true)]
def hint220 : CNF.Clause Nat := [(11787, false), (4089, true), (4090, true), (4098, true), (11580, true)]
def hint221 : CNF.Clause Nat := [(11759, false), (2287, true), (11580, true)]
def hint222 : CNF.Clause Nat := [(11743, false), (1143, true), (11580, true)]
def hint223 : CNF.Clause Nat := [(5749, false), (5772, true)]
def hint224 : CNF.Clause Nat := [(5609, false), (5772, true)]
def hint225 : CNF.Clause Nat := [(10260, false), (10829, true)]
def hint226 : CNF.Clause Nat := [(6364, false), (6410, true)]
def hint227 : CNF.Clause Nat := [(248, false), (5166, true)]
def hint228 : CNF.Clause Nat := [(11519, false), (5039, true), (11981, true), (11983, true)]
def hint229 : CNF.Clause Nat := [(3206, true), (3194, true), (3195, true), (3197, true), (3202, true), (3203, true), (3209, true), (3211, true), (3212, true)]
def hint230 : CNF.Clause Nat := [(244, false), (5162, true)]
def hint231 : CNF.Clause Nat := [(5848, false), (5781, false)]
def hint232 : CNF.Clause Nat := [(5848, false), (4252, false)]
def hint233 : CNF.Clause Nat := [(5848, false), (5620, false)]
def hint234 : CNF.Clause Nat := [(10259, false), (10828, true)]
def hint235 : CNF.Clause Nat := [(10261, false), (10831, true)]
def hint236 : CNF.Clause Nat := [(10264, false), (10834, true)]
def hint237 : CNF.Clause Nat := [(10272, false), (10853, true)]
def hint238 : CNF.Clause Nat := [(10269, false), (10848, true)]
def hint239 : CNF.Clause Nat := [(5354, false), (3379, false), (7818, true)]
def hint240 : CNF.Clause Nat := [(9518, false), (2902, false)]
def hint241 : CNF.Clause Nat := [(9450, false), (2902, false)]
def hint242 : CNF.Clause Nat := [(6254, false), (2902, false)]
def hint243 : CNF.Clause Nat := [(6759, false), (2902, false)]
def hint244 : CNF.Clause Nat := [(7048, false), (2902, false)]
def hint245 : CNF.Clause Nat := [(7873, false), (2902, false)]
def hint246 : CNF.Clause Nat := [(9003, false), (2902, false)]
def hint247 : CNF.Clause Nat := [(3428, false), (6258, true)]
def hint248 : CNF.Clause Nat := [(5354, false), (3406, false), (7875, true)]
def hint249 : CNF.Clause Nat := [(11512, false), (880, false), (11950, true)]
def hint250 : CNF.Clause Nat := [(11509, false), (5039, true), (11938, true)]
def hint251 : CNF.Clause Nat := [(11877, false), (1057, true), (1077, true), (11016, true)]
def hint252 : CNF.Clause Nat := [(7897, false), (2640, true)]
def hint253 : CNF.Clause Nat := [(6144, false), (2640, true)]
def hint254 : CNF.Clause Nat := [(8375, false), (2640, true)]
def hint255 : CNF.Clause Nat := [(6700, false), (2640, true)]
def hint256 : CNF.Clause Nat := [(6052, false), (2640, true)]
def hint257 : CNF.Clause Nat := [(9449, false), (2640, true)]
def hint258 : CNF.Clause Nat := [(5586, false), (5609, true)]
def hint259 : CNF.Clause Nat := [(11840, false), (1099, true), (10231, true), (10260, true), (10261, true), (10264, true), (10269, true), (10272, true), (10344, true)]
def hint260 : CNF.Clause Nat := [(6410, false), (5808, false)]
def hint261 : CNF.Clause Nat := [(10314, false), (3209, false), (10847, true)]
def hint262 : CNF.Clause Nat := [(5758, false), (5781, true)]
def hint263 : CNF.Clause Nat := [(5597, false), (5620, true)]
def hint264 : CNF.Clause Nat := [(11846, false), (10259, true)]
def hint265 : CNF.Clause Nat := [(4046, false), (9518, true)]
def hint266 : CNF.Clause Nat := [(4024, false), (9450, true)]
def hint267 : CNF.Clause Nat := [(3423, false), (6254, true)]
def hint268 : CNF.Clause Nat := [(3291, false), (6759, true)]
def hint269 : CNF.Clause Nat := [(3357, false), (7048, true)]
def hint270 : CNF.Clause Nat := [(5354, false), (3401, false), (7873, true)]
def hint271 : CNF.Clause Nat := [(2587, false), (9003, true)]
def hint272 : CNF.Clause Nat := [(11699, false), (2243, true), (11500, true), (11503, true), (11504, true), (11505, true), (11506, true), (11509, true), (11510, true), (11511, true), (11514, true), (11517, true), (11519, true)]
def hint273 : CNF.Clause Nat := [(11684, false), (2991, true), (11500, true), (11503, true), (11504, true), (11505, true), (11506, true), (11509, true), (11510, true), (11511, true), (11514, true), (11517, true), (11519, true)]
def hint274 : CNF.Clause Nat := [(10683, false), (11877, true)]
def hint275 : CNF.Clause Nat := [(5354, false), (3422, false), (7897, true)]
def hint276 : CNF.Clause Nat := [(3378, false), (6144, true)]
def hint277 : CNF.Clause Nat := [(55, false), (8375, true)]
def hint278 : CNF.Clause Nat := [(3268, false), (6700, true)]
def hint279 : CNF.Clause Nat := [(3158, false), (6052, true)]
def hint280 : CNF.Clause Nat := [(4023, false), (9449, true)]
def hint281 : CNF.Clause Nat := [(11392, false), (11840, true)]
def hint282 : CNF.Clause Nat := [(5604, false), (5808, true)]
def hint283 : CNF.Clause Nat := [(11398, false), (11846, true)]
def hint284 : CNF.Clause Nat := [(5622, false), (3194, true), (3195, true), (3197, true), (3202, true), (3211, true), (4023, true), (4024, true), (4032, true), (5354, false), (5440, true)]
def hint285 : CNF.Clause Nat := [(11763, false), (2578, true), (2587, true), (2595, true), (11580, true)]
def hint286 : CNF.Clause Nat := [(2644, false), (11699, true)]
def hint287 : CNF.Clause Nat := [(10399, false), (11684, true)]
def hint288 : CNF.Clause Nat := [(11832, false), (3260, true), (3268, true), (3277, true), (10344, true)]
def hint289 : CNF.Clause Nat := [(5442, false), (4023, true), (4032, true), (5461, true)]
def hint290 : CNF.Clause Nat := [(5581, false), (5604, true)]
def hint291 : CNF.Clause Nat := [(5599, false), (5622, true)]
def hint292 : CNF.Clause Nat := [(10554, false), (10399, true)]
def hint293 : CNF.Clause Nat := [(11386, false), (11832, true)]
def hint294 : CNF.Clause Nat := [(5461, false), (5906, false)]
def hint295 : CNF.Clause Nat := [(5460, false), (5461, false)]
def hint296 : CNF.Clause Nat := [(5461, false), (4865, false), (5478, true)]
def hint297 : CNF.Clause Nat := [(48, false), (10554, true)]
def hint298 : CNF.Clause Nat := [(11603, false), (5906, true)]
def hint299 : CNF.Clause Nat := [(5442, false), (4023, true), (4033, true), (5460, true)]
def hint300 : CNF.Clause Nat := [(12004, false), (11603, true)]
def hint301 : CNF.Clause Nat := [(12008, false), (11603, true)]
def hint302 : CNF.Clause Nat := [(12010, false), (11603, true)]
def hint303 : CNF.Clause Nat := [(12009, false), (11603, true)]
def hint304 : CNF.Clause Nat := [(12011, false), (11603, true)]
def hint305 : CNF.Clause Nat := [(12006, false), (11603, true)]
def hint306 : CNF.Clause Nat := [(12014, false), (5040, true), (11603, true)]
def hint307 : CNF.Clause Nat := [(10410, false), (1432, true), (1433, true), (1438, true), (1441, true), (1451, true), (11603, true)]
def hint308 : CNF.Clause Nat := [(11674, false), (1011, true), (11603, true)]
def hint309 : CNF.Clause Nat := [(4033, false), (9458, true)]
def hint310 : CNF.Clause Nat := [(4033, false), (10890, true)]
def hint311 : CNF.Clause Nat := [(3387, false), (4033, false), (5354, false)]
def hint312 : CNF.Clause Nat := [(11880, false), (4033, false), (11016, true)]
def hint313 : CNF.Clause Nat := [(11847, false), (1353, true), (4033, false)]
def hint314 : CNF.Clause Nat := [(11526, false), (12004, true)]
def hint315 : CNF.Clause Nat := [(11529, false), (12008, true)]
def hint316 : CNF.Clause Nat := [(11531, false), (12010, true)]
def hint317 : CNF.Clause Nat := [(11530, false), (12009, true)]
def hint318 : CNF.Clause Nat := [(11532, false), (12011, true)]
def hint319 : CNF.Clause Nat := [(11528, false), (12006, true)]
def hint320 : CNF.Clause Nat := [(11533, false), (12014, true)]
def hint321 : CNF.Clause Nat := [(9458, false), (4824, false)]
def hint322 : CNF.Clause Nat := [(11837, false), (4695, true), (4696, true), (4697, true), (4702, true), (4705, true), (4712, true), (4714, true), (4715, true), (9458, false), (10344, true)]
def hint323 : CNF.Clause Nat := [(10686, false), (11880, true)]
def hint324 : CNF.Clause Nat := [(11399, false), (11847, true)]
def hint325 : CNF.Clause Nat := [(11707, false), (11526, true)]
def hint326 : CNF.Clause Nat := [(11389, false), (11837, true)]
def hint327 : CNF.Clause Nat := [(10217, true), (37, false), (880, false), (2644, true), (3431, true), (4165, true), (5019, false), (5039, true), (5440, true), (5478, true), (10216, false), (10392, true), (10400, true), (10835, true), (11510, true)]
def hint328 : CNF.Clause Nat := [(1624, false), (10217, false)]
def hint329 : CNF.Clause Nat := [(10217, false), (1609, false)]
def hint330 : CNF.Clause Nat := [(10217, false), (1614, false)]
def hint331 : CNF.Clause Nat := [(10217, false), (1715, false), (10231, true)]
def hint332 : CNF.Clause Nat := [(10217, false), (1759, false), (10231, true)]
def hint333 : CNF.Clause Nat := [(11842, false), (10211, true), (10217, false), (10231, true), (10344, true)]
def hint334 : CNF.Clause Nat := [(12024, false), (1651, true), (5039, true), (10217, false)]
def hint335 : CNF.Clause Nat := [(11696, false), (1695, true), (1699, true), (1715, true), (10217, false), (11503, true), (11505, true), (11506, true), (11509, true), (11510, true), (11511, true), (11514, true), (11517, true), (11519, true)]
def hint336 : CNF.Clause Nat := [(11751, false), (1759, true), (11580, true)]
def hint337 : CNF.Clause Nat := [(11394, false), (11842, true)]
def hint338 : CNF.Clause Nat := [(11934, false), (5019, false), (11490, true), (11491, true)]
def hint339 : CNF.Clause Nat := [(11954, false), (5019, false), (11490, true), (11491, true)]
def hint340 : CNF.Clause Nat := [(10217, false), (1627, false), (10231, true)]
def hint341 : CNF.Clause Nat := [(11678, false), (1607, true), (1609, true), (1614, true), (1624, true), (1627, true), (11503, true), (11504, true), (11505, true), (11506, true), (11509, true), (11510, true), (11511, true), (11514, true), (11517, true), (11519, true)]
def hint342 : CNF.Clause Nat := [(10394, false), (11678, true)]
def hint343 : CNF.Clause Nat := [(11508, false), (880, false), (11934, true)]
def hint344 : CNF.Clause Nat := [(11513, false), (880, false), (11954, true)]
def hint345 : CNF.Clause Nat := [(5778, false), (37, false), (880, false), (3197, true), (3212, true), (3431, true), (4165, true), (5019, false), (5039, true), (5440, true), (5461, false), (5586, true), (10392, true), (10394, true), (10400, true), (10410, true), (10835, true), (11751, true)]
def hint346 : CNF.Clause Nat := [(5755, false), (5778, true)]
def hint347 : CNF.Clause Nat := [(5527, false), (5040, true), (5181, true), (5755, true), (5760, true)]
def hint348 : CNF.Clause Nat := [(5749, true), (5755, true), (5758, true), (5759, true), (5760, true)]
def hint349 : CNF.Clause Nat := [(2639, false), (5527, true)]
def hint350 : CNF.Clause Nat := [(5523, true), (5527, true), (5528, true)]
def hint351 : CNF.Clause Nat := [(5759, false), (5782, true)]
def hint352 : CNF.Clause Nat := [(2635, true), (2639, true), (2640, true)]
def hint353 : CNF.Clause Nat := [(5523, false), (3612, false)]
def hint354 : CNF.Clause Nat := [(5523, false), (3609, false)]
def hint355 : CNF.Clause Nat := [(5523, false), (3607, false)]
def hint356 : CNF.Clause Nat := [(5523, false), (3606, false)]
def hint357 : CNF.Clause Nat := [(5523, false), (3603, false)]
def hint358 : CNF.Clause Nat := [(5523, false), (5289, false)]
def hint359 : CNF.Clause Nat := [(5523, false), (6009, false)]
def hint360 : CNF.Clause Nat := [(5523, false), (3601, false)]
def hint361 : CNF.Clause Nat := [(5523, false), (6034, false)]
def hint362 : CNF.Clause Nat := [(5523, false), (5617, false)]
def hint363 : CNF.Clause Nat := [(5523, false), (3562, false)]
def hint364 : CNF.Clause Nat := [(5523, false), (3553, false)]
def hint365 : CNF.Clause Nat := [(5523, false), (3543, false), (8697, true)]
def hint366 : CNF.Clause Nat := [(5523, false), (3593, false), (8736, true)]
def hint367 : CNF.Clause Nat := [(5523, false), (8681, true), (11471, true), (11472, true), (11473, true), (11474, true), (11475, true), (11476, true), (11477, true), (11478, true), (11479, true), (11480, true), (11481, true), (11482, true), (11483, true), (11484, true), (11485, true), (11486, true), (11487, true), (11488, true), (11490, true), (11491, true), (11965, false)]
def hint368 : CNF.Clause Nat := [(7134, false), (5782, false)]
def hint369 : CNF.Clause Nat := [(7437, false), (5782, false)]
def hint370 : CNF.Clause Nat := [(5180, false), (5782, false)]
def hint371 : CNF.Clause Nat := [(7844, false), (5782, false)]
def hint372 : CNF.Clause Nat := [(8426, false), (5782, false)]
def hint373 : CNF.Clause Nat := [(9688, false), (5782, false)]
def hint374 : CNF.Clause Nat := [(8415, false), (2635, false)]
def hint375 : CNF.Clause Nat := [(9865, false), (2635, false)]
def hint376 : CNF.Clause Nat := [(9517, false), (2635, false)]
def hint377 : CNF.Clause Nat := [(6103, false), (2635, false)]
def hint378 : CNF.Clause Nat := [(6212, false), (2635, false)]
def hint379 : CNF.Clause Nat := [(6758, false), (2635, false)]
def hint380 : CNF.Clause Nat := [(2635, false), (11681, true)]
def hint381 : CNF.Clause Nat := [(10446, false), (2635, false), (11674, true)]
def hint382 : CNF.Clause Nat := [(10444, false), (5289, true)]
def hint383 : CNF.Clause Nat := [(11552, false), (6009, true)]
def hint384 : CNF.Clause Nat := [(10494, false), (6034, true)]
def hint385 : CNF.Clause Nat := [(5594, false), (5617, true)]
def hint386 : CNF.Clause Nat := [(11515, false), (880, false), (11965, true)]
def hint387 : CNF.Clause Nat := [(1803, false), (7134, true)]
def hint388 : CNF.Clause Nat := [(262, false), (5180, true)]
def hint389 : CNF.Clause Nat := [(5180, true), (5163, true), (5177, true), (5181, true), (5203, true)]
def hint390 : CNF.Clause Nat := [(5848, false), (4275, false), (9688, true)]
def hint391 : CNF.Clause Nat := [(2850, false), (9865, true)]
def hint392 : CNF.Clause Nat := [(4045, false), (9517, true)]
def hint393 : CNF.Clause Nat := [(3180, false), (6103, true)]
def hint394 : CNF.Clause Nat := [(3400, false), (6212, true)]
def hint395 : CNF.Clause Nat := [(3290, false), (6758, true)]
def hint396 : CNF.Clause Nat := [(10861, false), (10446, true)]
def hint397 : CNF.Clause Nat := [(5848, false), (5581, true), (5586, true), (5594, true), (5599, true), (11647, false)]
def hint398 : CNF.Clause Nat := [(5586, true), (5581, true), (5594, true), (5597, true), (5598, true), (5599, true)]
def hint399 : CNF.Clause Nat := [(5772, true), (4033, false), (5581, true), (5594, true), (5848, false), (11364, false)]
def hint400 : CNF.Clause Nat := [(244, true), (245, true), (246, true), (248, true), (253, true), (254, true), (259, true), (260, true), (262, true), (263, true)]
def hint401 : CNF.Clause Nat := [(5177, false), (3866, false)]
def hint402 : CNF.Clause Nat := [(5177, false), (3868, false)]
def hint403 : CNF.Clause Nat := [(5177, false), (3871, false)]
def hint404 : CNF.Clause Nat := [(5177, false), (3822, false)]
def hint405 : CNF.Clause Nat := [(5177, false), (3824, false)]
def hint406 : CNF.Clause Nat := [(5177, false), (3872, false)]
def hint407 : CNF.Clause Nat := [(5177, false), (3827, false)]
def hint408 : CNF.Clause Nat := [(5177, false), (3828, false)]
def hint409 : CNF.Clause Nat := [(5177, false), (3830, false)]
def hint410 : CNF.Clause Nat := [(5177, false), (3878, false), (7437, true)]
def hint411 : CNF.Clause Nat := [(5177, false), (3833, false)]
def hint412 : CNF.Clause Nat := [(5177, false), (3874, false)]
def hint413 : CNF.Clause Nat := [(5177, false), (3877, false)]
def hint414 : CNF.Clause Nat := [(5895, false), (5040, true), (5177, false)]
def hint415 : CNF.Clause Nat := [(5177, false), (3858, false), (7430, true)]
def hint416 : CNF.Clause Nat := [(5177, false), (3814, false), (7524, true)]
def hint417 : CNF.Clause Nat := [(11767, false), (2850, true), (2859, true), (11580, true)]
def hint418 : CNF.Clause Nat := [(11719, false), (4038, true), (4045, true), (4046, true), (4054, true), (11503, true), (11505, true), (11506, true), (11514, true), (11517, true), (11519, true)]
def hint419 : CNF.Clause Nat := [(11879, false), (3282, true), (3290, true), (3291, true), (3299, true), (11016, true)]
def hint420 : CNF.Clause Nat := [(11704, false), (3290, true), (5019, false), (5039, true), (11386, true), (11389, true)]
def hint421 : CNF.Clause Nat := [(5598, false), (5621, true)]
def hint422 : CNF.Clause Nat := [(259, false), (10449, true)]
def hint423 : CNF.Clause Nat := [(5817, false), (3858, true), (3866, true), (3868, true), (3871, true), (3872, true), (3874, true), (3877, true), (3878, true), (5040, true)]
def hint424 : CNF.Clause Nat := [(11592, false), (5895, true)]
def hint425 : CNF.Clause Nat := [(10685, false), (11879, true)]
def hint426 : CNF.Clause Nat := [(10512, false), (5621, false)]
def hint427 : CNF.Clause Nat := [(6218, false), (5621, false)]
def hint428 : CNF.Clause Nat := [(7532, false), (5621, false)]
def hint429 : CNF.Clause Nat := [(7760, false), (5621, false)]
def hint430 : CNF.Clause Nat := [(11628, false), (5621, false)]
def hint431 : CNF.Clause Nat := [(11630, false), (5621, false)]
def hint432 : CNF.Clause Nat := [(11631, false), (5621, false)]
def hint433 : CNF.Clause Nat := [(11632, false), (5621, false)]
def hint434 : CNF.Clause Nat := [(11633, false), (5621, false)]
def hint435 : CNF.Clause Nat := [(11634, false), (5621, false)]
def hint436 : CNF.Clause Nat := [(11635, false), (5621, false)]
def hint437 : CNF.Clause Nat := [(11636, false), (5621, false)]
def hint438 : CNF.Clause Nat := [(11637, false), (5621, false)]
def hint439 : CNF.Clause Nat := [(11639, false), (5621, false)]
def hint440 : CNF.Clause Nat := [(11640, false), (5621, false)]
def hint441 : CNF.Clause Nat := [(11641, false), (5621, false)]
def hint442 : CNF.Clause Nat := [(11642, false), (5621, false)]
def hint443 : CNF.Clause Nat := [(11643, false), (5621, false)]
def hint444 : CNF.Clause Nat := [(11645, false), (5621, false)]
def hint445 : CNF.Clause Nat := [(11646, false), (5621, false)]
def hint446 : CNF.Clause Nat := [(10524, false), (5621, false)]
def hint447 : CNF.Clause Nat := [(10521, false), (5621, false)]
def hint448 : CNF.Clause Nat := [(11638, false), (5621, false), (5817, true)]
def hint449 : CNF.Clause Nat := [(11649, false), (5621, false), (5828, true)]
def hint450 : CNF.Clause Nat := [(11629, false), (5621, false), (5808, true)]
def hint451 : CNF.Clause Nat := [(4863, true), (37, false), (48, true), (880, false), (3197, true), (4033, false), (4865, true), (5039, true), (5142, true), (5440, true), (5461, false), (5621, false), (7844, true), (8426, true), (10835, true), (11392, true), (11399, true), (11638, true), (11647, true), (11681, false)]
def hint452 : CNF.Clause Nat := [(10449, false), (2902, false), (11717, true)]
def hint453 : CNF.Clause Nat := [(3409, false), (6218, true)]
def hint454 : CNF.Clause Nat := [(5177, false), (3834, false), (7532, true)]
def hint455 : CNF.Clause Nat := [(1935, false), (7760, true)]
def hint456 : CNF.Clause Nat := [(11993, false), (11640, true)]
def hint457 : CNF.Clause Nat := [(4863, false), (3366, false)]
def hint458 : CNF.Clause Nat := [(8384, false), (4863, false)]
def hint459 : CNF.Clause Nat := [(6059, false), (4863, false)]
def hint460 : CNF.Clause Nat := [(6152, false), (4863, false)]
def hint461 : CNF.Clause Nat := [(6261, false), (4863, false)]
def hint462 : CNF.Clause Nat := [(10549, false), (4803, true), (4863, false), (10232, false)]
def hint463 : CNF.Clause Nat := [(10530, false), (4863, false), (11736, true)]
def hint464 : CNF.Clause Nat := [(10534, false), (4863, false), (11751, true)]
def hint465 : CNF.Clause Nat := [(10532, false), (4863, false), (11743, true)]
def hint466 : CNF.Clause Nat := [(10537, false), (4863, false), (11759, true)]
def hint467 : CNF.Clause Nat := [(10546, false), (4863, false), (11787, true)]
def hint468 : CNF.Clause Nat := [(10540, false), (4863, false), (11767, true)]
def hint469 : CNF.Clause Nat := [(10539, false), (4863, false), (11763, true)]
def hint470 : CNF.Clause Nat := [(11781, false), (3814, true), (3822, true), (3824, true), (3827, true), (3828, true), (3830, true), (3833, true), (3834, true), (11580, true)]
def hint471 : CNF.Clause Nat := [(11782, false), (3814, true), (3822, true), (3824, true), (3827, true), (3828, true), (3830, true), (3833, true), (3834, true), (11603, true)]
def hint472 : CNF.Clause Nat := [(11755, false), (1915, true), (1935, true), (11580, true)]
def hint473 : CNF.Clause Nat := [(11606, false), (11580, true), (11993, true), (12020, false)]
def hint474 : CNF.Clause Nat := [(11775, false), (3348, true), (3357, true), (3365, true), (3366, true)]
def hint475 : CNF.Clause Nat := [(10866, false), (3348, true), (3356, true), (3357, true), (3365, true), (3366, true), (10392, true), (10394, true), (10400, true)]
def hint476 : CNF.Clause Nat := [(65, false), (8384, true)]
def hint477 : CNF.Clause Nat := [(3168, false), (6059, true)]
def hint478 : CNF.Clause Nat := [(3388, false), (6152, true)]
def hint479 : CNF.Clause Nat := [(3432, false), (6261, true)]
def hint480 : CNF.Clause Nat := [(10890, false), (1804, false), (10549, true)]
def hint481 : CNF.Clause Nat := [(10890, false), (1785, false), (10530, true)]
def hint482 : CNF.Clause Nat := [(10890, false), (1789, false), (10534, true)]
def hint483 : CNF.Clause Nat := [(10890, false), (1787, false), (10532, true)]
def hint484 : CNF.Clause Nat := [(10890, false), (1792, false), (10537, true)]
def hint485 : CNF.Clause Nat := [(10890, false), (1801, false), (10546, true)]
def hint486 : CNF.Clause Nat := [(10890, false), (1795, false), (10540, true)]
def hint487 : CNF.Clause Nat := [(10890, false), (1794, false), (10539, true)]
def hint488 : CNF.Clause Nat := [(10545, false), (4863, false), (11781, true)]
def hint489 : CNF.Clause Nat := [(10422, false), (11782, true)]
def hint490 : CNF.Clause Nat := [(10535, false), (4863, false), (11755, true)]
def hint491 : CNF.Clause Nat := [(11717, false), (3770, false), (11606, true)]
def hint492 : CNF.Clause Nat := [(11893, false), (4252, true), (11606, true), (11626, true), (11627, true)]
def hint493 : CNF.Clause Nat := [(10543, false), (4863, false), (11775, true)]
def hint494 : CNF.Clause Nat := [(10314, false), (3239, false), (10866, true)]
def hint495 : CNF.Clause Nat := [(4813, false), (48, true), (55, true), (64, true), (65, true), (2902, false), (3150, true), (3158, true), (3167, true), (3370, true), (3378, true), (3384, true), (3387, true), (3457, false), (4033, false), (11364, true), (11392, true), (11394, true), (11399, true)]
def hint496 : CNF.Clause Nat := [(11347, false), (880, false), (3158, true), (3159, true), (3167, true), (3168, true), (10231, true), (10344, true), (11392, true), (11399, true)]
def hint497 : CNF.Clause Nat := [(10903, false), (3414, true), (3418, true), (3422, true), (3423, true), (3428, true), (3431, true), (3432, true), (10530, true), (10532, true), (10534, true), (10543, true), (10546, true)]
def hint498 : CNF.Clause Nat := [(10890, false), (1800, false), (10545, true)]
def hint499 : CNF.Clause Nat := [(10890, false), (1790, false), (10535, true)]
def hint500 : CNF.Clause Nat := [(3789, true), (3770, true), (3790, true), (3791, true)]
def hint501 : CNF.Clause Nat := [(10890, false), (1798, false), (10543, true)]
def hint502 : CNF.Clause Nat := [(10870, false), (3348, true), (3356, true), (3357, true), (3365, true), (3366, true), (10532, true), (10534, true), (10543, true), (10546, true)]
def hint503 : CNF.Clause Nat := [(10876, false), (3400, true), (3401, true), (3406, true), (3409, true), (10530, true), (10532, true), (10534, true), (10543, true), (10546, true), (10549, true)]
def hint504 : CNF.Clause Nat := [(10481, false), (3370, true), (3378, true), (3379, true), (3384, true), (3387, true), (3388, true), (3457, false), (11347, true), (11392, true), (11398, true), (11399, true)]
def hint505 : CNF.Clause Nat := [(10321, false), (4033, false), (10903, true)]
def hint506 : CNF.Clause Nat := [(11717, false), (3789, false), (11625, true)]
def hint507 : CNF.Clause Nat := [(10429, false), (1783, true), (1785, true), (1787, true), (1789, true), (1790, true), (1792, true), (1794, true), (1795, true), (1798, true), (1800, true), (1801, true), (1803, true), (1804, true), (11704, true), (11705, true), (11707, true)]
def hint508 : CNF.Clause Nat := [(10314, false), (3256, false), (10870, true)]
def hint509 : CNF.Clause Nat := [(10314, false), (3278, false), (10876, true)]
def hint510 : CNF.Clause Nat := [(59, false), (10481, true)]
def hint511 : CNF.Clause Nat := [(10847, false), (3250, false), (10321, true)]
def hint512 : CNF.Clause Nat := [(11625, false), (4318, false), (11893, true)]
def hint513 : CNF.Clause Nat := [(12030, false), (3260, true), (3268, true), (3277, true), (3278, true), (10683, true), (10685, true), (10686, true)]
def hint514 : CNF.Clause Nat := [(62, true), (47, true), (48, true), (55, true), (56, true), (59, true), (64, true), (65, true)]
def hint515 : CNF.Clause Nat := [(1784, false), (12030, true)]
def hint516 : CNF.Clause Nat := [(62, false), (8381, true)]
def hint517 : CNF.Clause Nat := [(62, false), (10555, true)]
def hint518 : CNF.Clause Nat := [(8381, false), (4156, false), (8415, true)]
def hint519 : CNF.Clause Nat := [(10555, false), (10320, true)]
def hint520 : CNF.Clause Nat := [(10320, false), (4033, false), (10898, true)]
def hint521 : CNF.Clause Nat := [(10898, false), (2902, false), (10547, true)]
def hint522 : CNF.Clause Nat := [(866, false), (37, false), (880, false), (1784, true), (1790, true), (1800, true), (1803, true), (2850, true), (3180, true), (3209, false), (4033, false), (4165, true), (4318, true), (4863, false), (5019, false), (5039, true), (10216, false), (10392, true), (10394, true), (10400, true), (10422, true), (10444, true), (10494, true), (10512, true), (10521, true), (10524, true), (10547, false), (10861, true), (11603, true), (11704, true), (11751, true)]
def hint523 : CNF.Clause Nat := [(10907, false), (866, true), (3348, true), (4156, true), (4165, true), (4863, false), (5039, true), (10211, true), (10216, false), (10539, true), (11580, true), (11751, true)]
def hint524 : CNF.Clause Nat := [(10322, false), (4033, false), (10907, true)]
def hint525 : CNF.Clause Nat := [(10847, false), (3253, false), (10322, true)]
def hint526 : CNF.Clause Nat := [(3250, true), (3238, true), (3239, true), (3241, true), (3246, true), (3247, true), (3253, true), (3255, true), (3256, true)]
def hint527 : CNF.Clause Nat := [(3360, false), (3238, true), (3239, true), (3246, true), (3247, true), (3250, true), (3253, true), (3255, true), (10314, false), (10429, true), (10543, true)]
def hint528 : CNF.Clause Nat := [(10314, false), (3241, false), (10867, true)]
def hint529 : CNF.Clause Nat := [(12034, false), (3241, false), (12024, true)]
def hint530 : CNF.Clause Nat := [(1786, false), (37, false), (3239, true), (3250, true), (3253, true), (3348, true), (3360, true), (3366, true), (5039, true), (10546, true), (10867, false), (11693, true), (11696, true), (11719, true)]
def hint531 : CNF.Clause Nat := [(1787, true), (1783, true), (1784, true), (1785, true), (1786, true), (1788, true), (1789, true), (1790, true), (1792, true), (1794, true), (1795, true), (1798, true), (1800, true), (1801, true), (1803, true), (1804, true)]
def hint532 : CNF.Clause Nat := [(10890, false), (1788, false), (10533, true)]
def hint533 : CNF.Clause Nat := [(1788, false), (12032, true)]
def hint534 : CNF.Clause Nat := [(10533, false), (4863, false), (11747, true)]
def hint535 : CNF.Clause Nat := [(11747, false), (1452, false), (11580, true)]
def hint536 : CNF.Clause Nat := [(11747, false), (1449, false)]
def hint537 : CNF.Clause Nat := [(11747, false), (1446, false)]
def hint538 : CNF.Clause Nat := [(11747, false), (1445, false)]
def hint539 : CNF.Clause Nat := [(11747, false), (1444, false)]
def hint540 : CNF.Clause Nat := [(11747, false), (1443, false)]
def hint541 : CNF.Clause Nat := [(11747, false), (1442, false)]
def hint542 : CNF.Clause Nat := [(11747, false), (1440, false)]
def hint543 : CNF.Clause Nat := [(11747, false), (1439, false)]
def hint544 : CNF.Clause Nat := [(11747, false), (1437, false)]
def hint545 : CNF.Clause Nat := [(11747, false), (1436, false)]
def hint546 : CNF.Clause Nat := [(11747, false), (1435, false)]
def hint547 : CNF.Clause Nat := [(11747, false), (1434, false)]
def hint548 : CNF.Clause Nat := [(1431, true), (1432, true), (1433, true), (1434, true), (1435, true), (1436, true), (1437, true), (1438, true), (1439, true), (1440, true), (1441, true), (1442, true), (1443, true), (1444, true), (1445, true), (1446, true), (1447, true), (1448, true), (1449, true), (1450, true), (1451, true), (1452, true)]
def hint549 : CNF.Clause Nat := [(10713, false), (1447, false), (12034, true)]
def hint550 : CNF.Clause Nat := [(10216, false), (1447, false), (10227, true)]
def hint551 : CNF.Clause Nat := [(12032, false), (3272, false), (10713, true)]
def hint552 : CNF.Clause Nat := [(10227, false), (3563, false), (10231, true)]
def hint553 : CNF.Clause Nat := [(10227, false), (3613, false), (10231, true)]
def hint554 : CNF.Clause Nat := [(10227, false), (3610, false)]
def hint555 : CNF.Clause Nat := [(10227, false), (3600, false)]
def hint556 : CNF.Clause Nat := [(10227, false), (3595, false)]
def hint557 : CNF.Clause Nat := [(10227, false), (3594, false)]
def hint558 : CNF.Clause Nat := [(11686, false), (3543, true), (3553, true), (3562, true), (3563, true), (10227, false), (11503, true), (11504, true), (11505, true), (11506, true), (11508, true), (11509, true), (11510, true), (11511, true), (11512, true), (11513, true), (11514, true), (11515, true), (11517, true), (11519, true)]
def hint559 : CNF.Clause Nat := [(10401, false), (11686, true)]
def hint560 : CNF.Clause Nat := [(10871, false), (2635, false), (10401, true)]
def hint561 : CNF.Clause Nat := [(10313, false), (3261, false), (10871, true)]
def hint562 : CNF.Clause Nat := [(10714, false), (1447, false), (12036, true)]
def hint563 : CNF.Clause Nat := [(12032, false), (3275, false), (10714, true)]
def hint564 : CNF.Clause Nat := [(3275, true), (3260, true), (3261, true), (3263, true), (3268, true), (3272, true), (3277, true), (3278, true)]
def hint565 : CNF.Clause Nat := [(10313, false), (3263, false), (10872, true)]
def hint566 : CNF.Clause Nat := [(10872, false), (2635, false), (10430, true)]
def hint567 : CNF.Clause Nat := [(10430, false), (1788, false), (11715, true)]
def hint568 : CNF.Clause Nat := [(11715, false), (3611, false), (11533, true)]
def hint569 : CNF.Clause Nat := [(11715, false), (3608, false), (11532, true)]
def hint570 : CNF.Clause Nat := [(11715, false), (3605, false), (11531, true)]
def hint571 : CNF.Clause Nat := [(11715, false), (3596, false), (11525, true)]
def hint572 : CNF.Clause Nat := [(11715, false), (3597, false), (11526, true)]
def hint573 : CNF.Clause Nat := [(11715, false), (3604, false), (11530, true)]
def hint574 : CNF.Clause Nat := [(11715, false), (3599, false), (11528, true)]
def hint575 : CNF.Clause Nat := [(11715, false), (3602, false), (11529, true)]
def hint576 : CNF.Clause Nat := [(10227, false), (5823, false)]
def hint577 : CNF.Clause Nat := [(11644, false), (5621, false), (5823, true)]
def hint578 : CNF.Clause Nat := [(11365, false), (4275, true), (11628, true), (11629, true), (11630, true), (11631, true), (11632, true), (11633, true), (11634, true), (11635, true), (11636, true), (11637, true), (11638, true), (11639, true), (11640, true), (11641, true), (11642, true), (11643, true), (11644, true), (11645, true), (11646, true), (11647, true), (11649, true)]
def hint579 : CNF.Clause Nat := [(11924, false), (1319, true), (11628, true), (11629, true), (11630, true), (11631, true), (11632, true), (11633, true), (11634, true), (11635, true), (11636, true), (11637, true), (11638, true), (11639, true), (11640, true), (11641, true), (11642, true), (11643, true), (11644, true), (11645, true), (11646, true), (11649, true)]
def hint580 : CNF.Clause Nat := [(10547, false), (4825, false), (11365, true)]
def hint581 : CNF.Clause Nat := [(4824, true), (4813, true), (4825, true), (5040, true), (5180, true), (11603, true), (12016, false)]
def hint582 : CNF.Clause Nat := [(11535, false), (12016, true)]
def hint583 : CNF.Clause Nat := [(11715, false), (3614, false), (11535, true)]
def hint584 : CNF.Clause Nat := [(3593, true), (3594, true), (3595, true), (3596, true), (3597, true), (3598, true), (3599, true), (3600, true), (3601, true), (3602, true), (3603, true), (3604, true), (3605, true), (3606, true), (3607, true), (3608, true), (3609, true), (3610, true), (3611, true), (3612, true), (3613, true), (3614, true)]
def hint585 : CNF.Clause Nat := [(11715, false), (3598, false), (11527, true)]
def hint586 : CNF.Clause Nat := [(11527, false), (1473, false), (11924, true)]
def hint587 : CNF.Clause Nat := [(11527, false), (12005, true)]
def hint588 : CNF.Clause Nat := [(12005, false), (1469, false)]
def hint589 : CNF.Clause Nat := [(12005, false), (1466, false)]
def hint590 : CNF.Clause Nat := [(12005, false), (1463, false), (11592, true)]
def hint591 : CNF.Clause Nat := [(12005, false), (1461, true), (1463, true), (1466, true), (1469, true), (1473, true), (11603, true)]
def hint592 : CNF.Clause Nat := [(11527, false), (1461, false), (11921, true)]
def hint593 : CNF.Clause Nat := [(11921, false), (1315, true), (1319, true), (10216, false), (11557, true)]
def hint594 : CNF.Clause Nat := [(11921, false), (1315, false), (11552, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092, hint093, hint094, hint095, hint096, hint097, hint098, hint099, hint100, hint101, hint102, hint103, hint104, hint105, hint106, hint107, hint108, hint109, hint110, hint111, hint112, hint113, hint114, hint115, hint116, hint117, hint118, hint119, hint120, hint121, hint122, hint123, hint124, hint125, hint126, hint127, hint128, hint129, hint130, hint131, hint132, hint133, hint134, hint135, hint136, hint137, hint138, hint139, hint140, hint141, hint142, hint143, hint144, hint145, hint146, hint147, hint148, hint149, hint150, hint151, hint152, hint153, hint154, hint155, hint156, hint157, hint158, hint159, hint160, hint161, hint162, hint163, hint164, hint165, hint166, hint167, hint168, hint169, hint170, hint171, hint172, hint173, hint174, hint175, hint176, hint177, hint178, hint179, hint180, hint181, hint182, hint183, hint184, hint185, hint186, hint187, hint188, hint189, hint190, hint191, hint192, hint193, hint194, hint195, hint196, hint197, hint198, hint199, hint200, hint201, hint202, hint203, hint204, hint205, hint206, hint207, hint208, hint209, hint210, hint211, hint212, hint213, hint214, hint215, hint216, hint217, hint218, hint219, hint220, hint221, hint222, hint223, hint224, hint225, hint226, hint227, hint228, hint229, hint230, hint231, hint232, hint233, hint234, hint235, hint236, hint237, hint238, hint239, hint240, hint241, hint242, hint243, hint244, hint245, hint246, hint247, hint248, hint249, hint250, hint251, hint252, hint253, hint254, hint255, hint256, hint257, hint258, hint259, hint260, hint261, hint262, hint263, hint264, hint265, hint266, hint267, hint268, hint269, hint270, hint271, hint272, hint273, hint274, hint275, hint276, hint277, hint278, hint279, hint280, hint281, hint282, hint283, hint284, hint285, hint286, hint287, hint288, hint289, hint290, hint291, hint292, hint293, hint294, hint295, hint296, hint297, hint298, hint299, hint300, hint301, hint302, hint303, hint304, hint305, hint306, hint307, hint308, hint309, hint310, hint311, hint312, hint313, hint314, hint315, hint316, hint317, hint318, hint319, hint320, hint321, hint322, hint323, hint324, hint325, hint326, hint327, hint328, hint329, hint330, hint331, hint332, hint333, hint334, hint335, hint336, hint337, hint338, hint339, hint340, hint341, hint342, hint343, hint344, hint345, hint346, hint347, hint348, hint349, hint350, hint351, hint352, hint353, hint354, hint355, hint356, hint357, hint358, hint359, hint360, hint361, hint362, hint363, hint364, hint365, hint366, hint367, hint368, hint369, hint370, hint371, hint372, hint373, hint374, hint375, hint376, hint377, hint378, hint379, hint380, hint381, hint382, hint383, hint384, hint385, hint386, hint387, hint388, hint389, hint390, hint391, hint392, hint393, hint394, hint395, hint396, hint397, hint398, hint399, hint400, hint401, hint402, hint403, hint404, hint405, hint406, hint407, hint408, hint409, hint410, hint411, hint412, hint413, hint414, hint415, hint416, hint417, hint418, hint419, hint420, hint421, hint422, hint423, hint424, hint425, hint426, hint427, hint428, hint429, hint430, hint431, hint432, hint433, hint434, hint435, hint436, hint437, hint438, hint439, hint440, hint441, hint442, hint443, hint444, hint445, hint446, hint447, hint448, hint449, hint450, hint451, hint452, hint453, hint454, hint455, hint456, hint457, hint458, hint459, hint460, hint461, hint462, hint463, hint464, hint465, hint466, hint467, hint468, hint469, hint470, hint471, hint472, hint473, hint474, hint475, hint476, hint477, hint478, hint479, hint480, hint481, hint482, hint483, hint484, hint485, hint486, hint487, hint488, hint489, hint490, hint491, hint492, hint493, hint494, hint495, hint496, hint497, hint498, hint499, hint500, hint501, hint502, hint503, hint504, hint505, hint506, hint507, hint508, hint509, hint510, hint511, hint512, hint513, hint514, hint515, hint516, hint517, hint518, hint519, hint520, hint521, hint522, hint523, hint524, hint525, hint526, hint527, hint528, hint529, hint530, hint531, hint532, hint533, hint534, hint535, hint536, hint537, hint538, hint539, hint540, hint541, hint542, hint543, hint544, hint545, hint546, hint547, hint548, hint549, hint550, hint551, hint552, hint553, hint554, hint555, hint556, hint557, hint558, hint559, hint560, hint561, hint562, hint563, hint564, hint565, hint566, hint567, hint568, hint569, hint570, hint571, hint572, hint573, hint574, hint575, hint576, hint577, hint578, hint579, hint580, hint581, hint582, hint583, hint584, hint585, hint586, hint587, hint588, hint589, hint590, hint591, hint592, hint593, hint594]
def savedLearned : CNF.Clause Nat := [(3431, true), (37, false), (880, false), (4165, true), (5019, false), (5039, true), (5440, true), (5478, true), (10216, false), (10392, true), (10400, true), (10835, true), (11500, true), (11510, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

private theorem clause_at (a : Nat → Bool) (f : CNF Nat)
    (h : CNF.Sat a f) (i : Nat) (c : CNF.Clause Nat)
    (he : f[i]? = some c) : c.eval a = true :=
  List.all_eq_true.mp h c (List.mem_of_getElem? he)

theorem saved_local_unsat : CNF.Unsat localFormula := by
  intro a
  cases he : CNF.eval a localFormula with
  | false => rfl
  | true =>
    have v3432 : a 3431 = false := by
      have hc := clause_at a localFormula he 595 [(3431, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v38 : a 37 = true := by
      have hc := clause_at a localFormula he 596 [(37, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v881 : a 880 = true := by
      have hc := clause_at a localFormula he 597 [(880, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v4166 : a 4165 = false := by
      have hc := clause_at a localFormula he 598 [(4165, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v5020 : a 5019 = true := by
      have hc := clause_at a localFormula he 599 [(5019, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v5040 : a 5039 = false := by
      have hc := clause_at a localFormula he 600 [(5039, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v5441 : a 5440 = false := by
      have hc := clause_at a localFormula he 601 [(5440, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v5479 : a 5478 = false := by
      have hc := clause_at a localFormula he 602 [(5478, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v10217 : a 10216 = true := by
      have hc := clause_at a localFormula he 603 [(10216, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v10393 : a 10392 = false := by
      have hc := clause_at a localFormula he 604 [(10392, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v10401 : a 10400 = false := by
      have hc := clause_at a localFormula he 605 [(10400, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v10836 : a 10835 = false := by
      have hc := clause_at a localFormula he 606 [(10835, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11501 : a 11500 = false := by
      have hc := clause_at a localFormula he 607 [(11500, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11511 : a 11510 = false := by
      have hc := clause_at a localFormula he 608 [(11510, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v5179 : a 5178 = false := by
      have hc := clause_at a localFormula he 0 hint000 rfl
      simpa [CNF.Clause.eval, hint000] using hc
    have v261 : a 260 = false := by
      have hc := clause_at a localFormula he 1 hint001 rfl
      simpa [CNF.Clause.eval, hint001, v5179] using hc
    have v9589 : a 9588 = false := by
      have hc := clause_at a localFormula he 2 hint002 rfl
      simpa [CNF.Clause.eval, hint002] using hc
    have v4090 : a 4089 = false := by
      have hc := clause_at a localFormula he 3 hint003 rfl
      simpa [CNF.Clause.eval, hint003, v9589] using hc
    have v9590 : a 9589 = false := by
      have hc := clause_at a localFormula he 4 hint004 rfl
      simpa [CNF.Clause.eval, hint004] using hc
    have v4091 : a 4090 = false := by
      have hc := clause_at a localFormula he 5 hint005 rfl
      simpa [CNF.Clause.eval, hint005, v9590] using hc
    have v5165 : a 5164 = false := by
      have hc := clause_at a localFormula he 6 hint006 rfl
      simpa [CNF.Clause.eval, hint006] using hc
    have v247 : a 246 = false := by
      have hc := clause_at a localFormula he 7 hint007 rfl
      simpa [CNF.Clause.eval, hint007, v5165] using hc
    have v11255 : a 11254 = false := by
      have hc := clause_at a localFormula he 8 hint008 rfl
      simpa [CNF.Clause.eval, hint008] using hc
    have v1451 : a 1450 = false := by
      have hc := clause_at a localFormula he 9 hint009 rfl
      simpa [CNF.Clause.eval, hint009, v11255] using hc
    have v5172 : a 5171 = false := by
      have hc := clause_at a localFormula he 10 hint010 rfl
      simpa [CNF.Clause.eval, hint010] using hc
    have v254 : a 253 = false := by
      have hc := clause_at a localFormula he 11 hint011 rfl
      simpa [CNF.Clause.eval, hint011, v5172] using hc
    have v5173 : a 5172 = false := by
      have hc := clause_at a localFormula he 12 hint012 rfl
      simpa [CNF.Clause.eval, hint012] using hc
    have v255 : a 254 = false := by
      have hc := clause_at a localFormula he 13 hint013 rfl
      simpa [CNF.Clause.eval, hint013, v5173] using hc
    have v6647 : a 6646 = false := by
      have hc := clause_at a localFormula he 14 hint014 rfl
      simpa [CNF.Clause.eval, hint014] using hc
    have v3247 : a 3246 = false := by
      have hc := clause_at a localFormula he 15 hint015 rfl
      simpa [CNF.Clause.eval, hint015, v6647] using hc
    have v8377 : a 8376 = false := by
      have hc := clause_at a localFormula he 16 hint016 rfl
      simpa [CNF.Clause.eval, hint016] using hc
    have v57 : a 56 = false := by
      have hc := clause_at a localFormula he 17 hint017 rfl
      simpa [CNF.Clause.eval, hint017, v8377] using hc
    have v8369 : a 8368 = false := by
      have hc := clause_at a localFormula he 18 hint018 rfl
      simpa [CNF.Clause.eval, hint018] using hc
    have v48 : a 47 = false := by
      have hc := clause_at a localFormula he 19 hint019 rfl
      simpa [CNF.Clause.eval, hint019, v8369] using hc
    have v6516 : a 6515 = false := by
      have hc := clause_at a localFormula he 20 hint020 rfl
      simpa [CNF.Clause.eval, hint020] using hc
    have v3204 : a 3203 = false := by
      have hc := clause_at a localFormula he 21 hint021 rfl
      simpa [CNF.Clause.eval, hint021, v6516] using hc
    have v44 : a 43 = false := by
      have hc := clause_at a localFormula he 22 hint022 rfl
      simpa [CNF.Clause.eval, hint022] using hc
    have v10392 : a 10391 = true := by
      have hc := clause_at a localFormula he 23 hint023 rfl
      simpa [CNF.Clause.eval, hint023, v44] using hc
    have v11673 : a 11672 = true := by
      have hc := clause_at a localFormula he 24 hint024 rfl
      simpa [CNF.Clause.eval, hint024, v10392] using hc
    have v11502 : a 11501 = true := by
      have hc := clause_at a localFormula he 25 hint025 rfl
      simpa [CNF.Clause.eval, hint025, v11673] using hc
    have v12037 : a 12036 = false := by
      have hc := clause_at a localFormula he 26 hint026 rfl
      simpa [CNF.Clause.eval, hint026] using hc
    have v11507 : a 11506 = false := by
      have hc := clause_at a localFormula he 27 hint027 rfl
      simpa [CNF.Clause.eval, hint027] using hc
    have v11506 : a 11505 = false := by
      have hc := clause_at a localFormula he 28 hint028 rfl
      simpa [CNF.Clause.eval, hint028] using hc
    have v11515 : a 11514 = false := by
      have hc := clause_at a localFormula he 29 hint029 rfl
      simpa [CNF.Clause.eval, hint029] using hc
    have v901 : a 900 = false := by
      have hc := clause_at a localFormula he 30 hint030 rfl
      simpa [CNF.Clause.eval, hint030, v881] using hc
    have v902 : a 901 = false := by
      have hc := clause_at a localFormula he 31 hint031 rfl
      simpa [CNF.Clause.eval, hint031, v881] using hc
    have v6047 : a 6046 = false := by
      have hc := clause_at a localFormula he 32 hint032 rfl
      simpa [CNF.Clause.eval, hint032, v881] using hc
    have v6138 : a 6137 = false := by
      have hc := clause_at a localFormula he 33 hint033 rfl
      simpa [CNF.Clause.eval, hint033, v881] using hc
    have v6508 : a 6507 = false := by
      have hc := clause_at a localFormula he 34 hint034 rfl
      simpa [CNF.Clause.eval, hint034, v881] using hc
    have v6694 : a 6693 = false := by
      have hc := clause_at a localFormula he 35 hint035 rfl
      simpa [CNF.Clause.eval, hint035, v881] using hc
    have v6754 : a 6753 = false := by
      have hc := clause_at a localFormula he 36 hint036 rfl
      simpa [CNF.Clause.eval, hint036, v881] using hc
    have v7044 : a 7043 = false := by
      have hc := clause_at a localFormula he 37 hint037 rfl
      simpa [CNF.Clause.eval, hint037, v881] using hc
    have v7295 : a 7294 = false := by
      have hc := clause_at a localFormula he 38 hint038 rfl
      simpa [CNF.Clause.eval, hint038, v881] using hc
    have v5164 : a 5163 = false := by
      have hc := clause_at a localFormula he 39 hint039 rfl
      simpa [CNF.Clause.eval, hint039, v881] using hc
    have v9000 : a 8999 = false := by
      have hc := clause_at a localFormula he 40 hint040 rfl
      simpa [CNF.Clause.eval, hint040, v881] using hc
    have v9533 : a 9532 = false := by
      have hc := clause_at a localFormula he 41 hint041 rfl
      simpa [CNF.Clause.eval, hint041, v881] using hc
    have v11904 : a 11903 = true := by
      have hc := clause_at a localFormula he 42 hint042 rfl
      simpa [CNF.Clause.eval, hint042, v11502, v881] using hc
    have v11694 : a 11693 = false := by
      have hc := clause_at a localFormula he 43 hint043 rfl
      simpa [CNF.Clause.eval, hint043, v5020, v5040, v11501, v11511] using hc
    have v10315 : a 10314 = true := by
      have hc := clause_at a localFormula he 44 hint044 rfl
      simpa [CNF.Clause.eval, hint044, v38] using hc
    have v10551 : a 10550 = true := by
      have hc := clause_at a localFormula he 45 hint045 rfl
      simpa [CNF.Clause.eval, hint045, v38] using hc
    have v5355 : a 5354 = true := by
      have hc := clause_at a localFormula he 46 hint046 rfl
      simpa [CNF.Clause.eval, hint046, v38] using hc
    have v7127 : a 7126 = false := by
      have hc := clause_at a localFormula he 47 hint047 rfl
      simpa [CNF.Clause.eval, hint047, v5020] using hc
    have v7176 : a 7175 = false := by
      have hc := clause_at a localFormula he 48 hint048 rfl
      simpa [CNF.Clause.eval, hint048, v5020] using hc
    have v7209 : a 7208 = false := by
      have hc := clause_at a localFormula he 49 hint049 rfl
      simpa [CNF.Clause.eval, hint049, v5020] using hc
    have v7273 : a 7272 = false := by
      have hc := clause_at a localFormula he 50 hint050 rfl
      simpa [CNF.Clause.eval, hint050, v5020] using hc
    have v7431 : a 7430 = false := by
      have hc := clause_at a localFormula he 51 hint051 rfl
      simpa [CNF.Clause.eval, hint051, v5020] using hc
    have v7525 : a 7524 = false := by
      have hc := clause_at a localFormula he 52 hint052 rfl
      simpa [CNF.Clause.eval, hint052, v5020] using hc
    have v7754 : a 7753 = false := by
      have hc := clause_at a localFormula he 53 hint053 rfl
      simpa [CNF.Clause.eval, hint053, v5020] using hc
    have v7888 : a 7887 = false := by
      have hc := clause_at a localFormula he 54 hint054 rfl
      simpa [CNF.Clause.eval, hint054, v5020] using hc
    have v8682 : a 8681 = false := by
      have hc := clause_at a localFormula he 55 hint055 rfl
      simpa [CNF.Clause.eval, hint055, v5020] using hc
    have v8698 : a 8697 = false := by
      have hc := clause_at a localFormula he 56 hint056 rfl
      simpa [CNF.Clause.eval, hint056, v5020] using hc
    have v8737 : a 8736 = false := by
      have hc := clause_at a localFormula he 57 hint057 rfl
      simpa [CNF.Clause.eval, hint057, v5020] using hc
    have v10073 : a 10072 = false := by
      have hc := clause_at a localFormula he 58 hint058 rfl
      simpa [CNF.Clause.eval, hint058, v5020] using hc
    have v11489 : a 11488 = false := by
      have hc := clause_at a localFormula he 59 hint059 rfl
      simpa [CNF.Clause.eval, hint059, v5020] using hc
    have v11488 : a 11487 = false := by
      have hc := clause_at a localFormula he 60 hint060 rfl
      simpa [CNF.Clause.eval, hint060, v5020] using hc
    have v11487 : a 11486 = false := by
      have hc := clause_at a localFormula he 61 hint061 rfl
      simpa [CNF.Clause.eval, hint061, v5020] using hc
    have v11486 : a 11485 = false := by
      have hc := clause_at a localFormula he 62 hint062 rfl
      simpa [CNF.Clause.eval, hint062, v5020] using hc
    have v11485 : a 11484 = false := by
      have hc := clause_at a localFormula he 63 hint063 rfl
      simpa [CNF.Clause.eval, hint063, v5020] using hc
    have v11484 : a 11483 = false := by
      have hc := clause_at a localFormula he 64 hint064 rfl
      simpa [CNF.Clause.eval, hint064, v5020] using hc
    have v11483 : a 11482 = false := by
      have hc := clause_at a localFormula he 65 hint065 rfl
      simpa [CNF.Clause.eval, hint065, v5020] using hc
    have v11482 : a 11481 = false := by
      have hc := clause_at a localFormula he 66 hint066 rfl
      simpa [CNF.Clause.eval, hint066, v5020] using hc
    have v11481 : a 11480 = false := by
      have hc := clause_at a localFormula he 67 hint067 rfl
      simpa [CNF.Clause.eval, hint067, v5020] using hc
    have v11480 : a 11479 = false := by
      have hc := clause_at a localFormula he 68 hint068 rfl
      simpa [CNF.Clause.eval, hint068, v5020] using hc
    have v11479 : a 11478 = false := by
      have hc := clause_at a localFormula he 69 hint069 rfl
      simpa [CNF.Clause.eval, hint069, v5020] using hc
    have v11478 : a 11477 = false := by
      have hc := clause_at a localFormula he 70 hint070 rfl
      simpa [CNF.Clause.eval, hint070, v5020] using hc
    have v11477 : a 11476 = false := by
      have hc := clause_at a localFormula he 71 hint071 rfl
      simpa [CNF.Clause.eval, hint071, v5020] using hc
    have v11476 : a 11475 = false := by
      have hc := clause_at a localFormula he 72 hint072 rfl
      simpa [CNF.Clause.eval, hint072, v5020] using hc
    have v11475 : a 11474 = false := by
      have hc := clause_at a localFormula he 73 hint073 rfl
      simpa [CNF.Clause.eval, hint073, v5020] using hc
    have v11474 : a 11473 = false := by
      have hc := clause_at a localFormula he 74 hint074 rfl
      simpa [CNF.Clause.eval, hint074, v5020] using hc
    have v11473 : a 11472 = false := by
      have hc := clause_at a localFormula he 75 hint075 rfl
      simpa [CNF.Clause.eval, hint075, v5020] using hc
    have v11472 : a 11471 = false := by
      have hc := clause_at a localFormula he 76 hint076 rfl
      simpa [CNF.Clause.eval, hint076, v5020] using hc
    have v10212 : a 10211 = false := by
      have hc := clause_at a localFormula he 77 hint077 rfl
      simpa [CNF.Clause.eval, hint077, v5020] using hc
    have v11491 : a 11490 = false := by
      have hc := clause_at a localFormula he 78 hint078 rfl
      simpa [CNF.Clause.eval, hint078, v5020, v5040] using hc
    have v5443 : a 5442 = true := by
      have hc := clause_at a localFormula he 79 hint079 rfl
      simpa [CNF.Clause.eval, hint079, v38, v5020, v5040, v5441, v5479, v10217, v10393, v10401, v10836, v11511] using hc
    have v5203 : a 5202 = false := by
      have hc := clause_at a localFormula he 80 hint080 rfl
      simpa [CNF.Clause.eval, hint080, v5040] using hc
    have v5850 : a 5849 = false := by
      have hc := clause_at a localFormula he 81 hint081 rfl
      simpa [CNF.Clause.eval, hint081, v5040] using hc
    have v11627 : a 11626 = false := by
      have hc := clause_at a localFormula he 82 hint082 rfl
      simpa [CNF.Clause.eval, hint082, v5040] using hc
    have v2904 : a 2903 = false := by
      have hc := clause_at a localFormula he 83 hint083 rfl
      simpa [CNF.Clause.eval, hint083, v5040] using hc
    have v3791 : a 3790 = false := by
      have hc := clause_at a localFormula he 84 hint084 rfl
      simpa [CNF.Clause.eval, hint084, v5040] using hc
    have v7820 : a 7819 = false := by
      have hc := clause_at a localFormula he 85 hint085 rfl
      simpa [CNF.Clause.eval, hint085, v5040] using hc
    have v10232 : a 10231 = false := by
      have hc := clause_at a localFormula he 86 hint086 rfl
      simpa [CNF.Clause.eval, hint086, v5040] using hc
    have v5041 : a 5040 = false := by
      have hc := clause_at a localFormula he 87 hint087 rfl
      simpa [CNF.Clause.eval, hint087, v5040] using hc
    have v10233 : a 10232 = true := by
      have hc := clause_at a localFormula he 88 hint088 rfl
      simpa [CNF.Clause.eval, hint088, v5040] using hc
    have v11505 : a 11504 = false := by
      have hc := clause_at a localFormula he 89 hint089 rfl
      simpa [CNF.Clause.eval, hint089, v5040] using hc
    have v11504 : a 11503 = false := by
      have hc := clause_at a localFormula he 90 hint090 rfl
      simpa [CNF.Clause.eval, hint090, v5040, v5041] using hc
    have v3207 : a 3206 = false := by
      have hc := clause_at a localFormula he 91 hint091 rfl
      simpa [CNF.Clause.eval, hint091, v5355, v5441] using hc
    have v5450 : a 5449 = false := by
      have hc := clause_at a localFormula he 92 hint092 rfl
      simpa [CNF.Clause.eval, hint092, v5479] using hc
    have v5143 : a 5142 = false := by
      have hc := clause_at a localFormula he 93 hint093 rfl
      simpa [CNF.Clause.eval, hint093, v5040, v10393] using hc
    have v1320 : a 1319 = false := by
      have hc := clause_at a localFormula he 94 hint094 rfl
      simpa [CNF.Clause.eval, hint094, v10217, v10232] using hc
    have v1354 : a 1353 = false := by
      have hc := clause_at a localFormula he 95 hint095 rfl
      simpa [CNF.Clause.eval, hint095, v10217] using hc
    have v1449 : a 1448 = false := by
      have hc := clause_at a localFormula he 96 hint096 rfl
      simpa [CNF.Clause.eval, hint096, v10217] using hc
    have v1433 : a 1432 = false := by
      have hc := clause_at a localFormula he 97 hint097 rfl
      simpa [CNF.Clause.eval, hint097, v10217] using hc
    have v1434 : a 1433 = false := by
      have hc := clause_at a localFormula he 98 hint098 rfl
      simpa [CNF.Clause.eval, hint098, v10217] using hc
    have v1439 : a 1438 = false := by
      have hc := clause_at a localFormula he 99 hint099 rfl
      simpa [CNF.Clause.eval, hint099, v10217] using hc
    have v1452 : a 1451 = false := by
      have hc := clause_at a localFormula he 100 hint100 rfl
      simpa [CNF.Clause.eval, hint100, v10217, v10232] using hc
    have v1442 : a 1441 = false := by
      have hc := clause_at a localFormula he 101 hint101 rfl
      simpa [CNF.Clause.eval, hint101, v10217] using hc
    have v1364 : a 1363 = false := by
      have hc := clause_at a localFormula he 102 hint102 rfl
      simpa [CNF.Clause.eval, hint102, v10217, v10232] using hc
    have v1432 : a 1431 = false := by
      have hc := clause_at a localFormula he 103 hint103 rfl
      simpa [CNF.Clause.eval, hint103, v10217, v10212] using hc
    have v6250 : a 6249 = false := by
      have hc := clause_at a localFormula he 104 hint104 rfl
      simpa [CNF.Clause.eval, hint104, v901, v902] using hc
    have v6641 : a 6640 = false := by
      have hc := clause_at a localFormula he 105 hint105 rfl
      simpa [CNF.Clause.eval, hint105, v901, v902] using hc
    have v11518 : a 11517 = false := by
      have hc := clause_at a localFormula he 106 hint106 rfl
      simpa [CNF.Clause.eval, hint106, v902, v5040] using hc
    have v3151 : a 3150 = false := by
      have hc := clause_at a localFormula he 107 hint107 rfl
      simpa [CNF.Clause.eval, hint107, v6047] using hc
    have v3371 : a 3370 = false := by
      have hc := clause_at a localFormula he 108 hint108 rfl
      simpa [CNF.Clause.eval, hint108, v6138] using hc
    have v3195 : a 3194 = false := by
      have hc := clause_at a localFormula he 109 hint109 rfl
      simpa [CNF.Clause.eval, hint109, v6508] using hc
    have v3261 : a 3260 = false := by
      have hc := clause_at a localFormula he 110 hint110 rfl
      simpa [CNF.Clause.eval, hint110, v6694] using hc
    have v3283 : a 3282 = false := by
      have hc := clause_at a localFormula he 111 hint111 rfl
      simpa [CNF.Clause.eval, hint111, v6754] using hc
    have v3349 : a 3348 = false := by
      have hc := clause_at a localFormula he 112 hint112 rfl
      simpa [CNF.Clause.eval, hint112, v7044] using hc
    have v7276 : a 7275 = false := by
      have hc := clause_at a localFormula he 113 hint113 rfl
      simpa [CNF.Clause.eval, hint113, v7295] using hc
    have v246 : a 245 = false := by
      have hc := clause_at a localFormula he 114 hint114 rfl
      simpa [CNF.Clause.eval, hint114, v5164] using hc
    have v2579 : a 2578 = false := by
      have hc := clause_at a localFormula he 115 hint115 rfl
      simpa [CNF.Clause.eval, hint115, v9000] using hc
    have v9513 : a 9512 = false := by
      have hc := clause_at a localFormula he 116 hint116 rfl
      simpa [CNF.Clause.eval, hint116, v9533] using hc
    have v11490 : a 11489 = true := by
      have hc := clause_at a localFormula he 117 hint117 rfl
      simpa [CNF.Clause.eval, hint117, v11904] using hc
    have v10314 : a 10313 = true := by
      have hc := clause_at a localFormula he 118 hint118 rfl
      simpa [CNF.Clause.eval, hint118, v10551] using hc
    have v3419 : a 3418 = false := by
      have hc := clause_at a localFormula he 119 hint119 rfl
      simpa [CNF.Clause.eval, hint119, v5355] using hc
    have v3357 : a 3356 = false := by
      have hc := clause_at a localFormula he 120 hint120 rfl
      simpa [CNF.Clause.eval, hint120, v5355] using hc
    have v3203 : a 3202 = false := by
      have hc := clause_at a localFormula he 121 hint121 rfl
      simpa [CNF.Clause.eval, hint121, v5355] using hc
    have v3458 : a 3457 = true := by
      have hc := clause_at a localFormula he 122 hint122 rfl
      simpa [CNF.Clause.eval, hint122, v5355] using hc
    have v3385 : a 3384 = false := by
      have hc := clause_at a localFormula he 123 hint123 rfl
      simpa [CNF.Clause.eval, hint123, v5355, v7820] using hc
    have v1784 : a 1783 = false := by
      have hc := clause_at a localFormula he 124 hint124 rfl
      simpa [CNF.Clause.eval, hint124, v7127] using hc
    have v1608 : a 1607 = false := by
      have hc := clause_at a localFormula he 125 hint125 rfl
      simpa [CNF.Clause.eval, hint125, v7176] using hc
    have v1652 : a 1651 = false := by
      have hc := clause_at a localFormula he 126 hint126 rfl
      simpa [CNF.Clause.eval, hint126, v7209] using hc
    have v1696 : a 1695 = false := by
      have hc := clause_at a localFormula he 127 hint127 rfl
      simpa [CNF.Clause.eval, hint127, v7273] using hc
    have v1916 : a 1915 = false := by
      have hc := clause_at a localFormula he 128 hint128 rfl
      simpa [CNF.Clause.eval, hint128, v7754] using hc
    have v2114 : a 2113 = false := by
      have hc := clause_at a localFormula he 129 hint129 rfl
      simpa [CNF.Clause.eval, hint129, v10073] using hc
    have v1058 : a 1057 = false := by
      have hc := clause_at a localFormula he 130 hint130 rfl
      simpa [CNF.Clause.eval, hint130, v10212] using hc
    have v2950 : a 2949 = false := by
      have hc := clause_at a localFormula he 131 hint131 rfl
      simpa [CNF.Clause.eval, hint131, v10212] using hc
    have v4696 : a 4695 = false := by
      have hc := clause_at a localFormula he 132 hint132 rfl
      simpa [CNF.Clause.eval, hint132, v10233, v10212] using hc
    have v4630 : a 4629 = false := by
      have hc := clause_at a localFormula he 133 hint133 rfl
      simpa [CNF.Clause.eval, hint133, v10233, v10212] using hc
    have v5446 : a 5445 = false := by
      have hc := clause_at a localFormula he 134 hint134 rfl
      simpa [CNF.Clause.eval, hint134, v5443] using hc
    have v6648 : a 6647 = false := by
      have hc := clause_at a localFormula he 135 hint135 rfl
      simpa [CNF.Clause.eval, hint135, v2904] using hc
    have v1144 : a 1143 = false := by
      have hc := clause_at a localFormula he 136 hint136 rfl
      simpa [CNF.Clause.eval, hint136, v10232] using hc
    have v1100 : a 1099 = false := by
      have hc := clause_at a localFormula he 137 hint137 rfl
      simpa [CNF.Clause.eval, hint137, v10232] using hc
    have v65 : a 64 = false := by
      have hc := clause_at a localFormula he 138 hint138 rfl
      simpa [CNF.Clause.eval, hint138, v10232] using hc
    have v1078 : a 1077 = false := by
      have hc := clause_at a localFormula he 139 hint139 rfl
      simpa [CNF.Clause.eval, hint139, v10232] using hc
    have v2134 : a 2133 = false := by
      have hc := clause_at a localFormula he 140 hint140 rfl
      simpa [CNF.Clause.eval, hint140, v10232] using hc
    have v2288 : a 2287 = false := by
      have hc := clause_at a localFormula he 141 hint141 rfl
      simpa [CNF.Clause.eval, hint141, v10232] using hc
    have v2244 : a 2243 = false := by
      have hc := clause_at a localFormula he 142 hint142 rfl
      simpa [CNF.Clause.eval, hint142, v10232] using hc
    have v2596 : a 2595 = false := by
      have hc := clause_at a localFormula he 143 hint143 rfl
      simpa [CNF.Clause.eval, hint143, v10232] using hc
    have v2728 : a 2727 = false := by
      have hc := clause_at a localFormula he 144 hint144 rfl
      simpa [CNF.Clause.eval, hint144, v10232] using hc
    have v2860 : a 2859 = false := by
      have hc := clause_at a localFormula he 145 hint145 rfl
      simpa [CNF.Clause.eval, hint145, v10232] using hc
    have v2970 : a 2969 = false := by
      have hc := clause_at a localFormula he 146 hint146 rfl
      simpa [CNF.Clause.eval, hint146, v10232] using hc
    have v2992 : a 2991 = false := by
      have hc := clause_at a localFormula he 147 hint147 rfl
      simpa [CNF.Clause.eval, hint147, v10232] using hc
    have v3168 : a 3167 = false := by
      have hc := clause_at a localFormula he 148 hint148 rfl
      simpa [CNF.Clause.eval, hint148, v10232] using hc
    have v3212 : a 3211 = false := by
      have hc := clause_at a localFormula he 149 hint149 rfl
      simpa [CNF.Clause.eval, hint149, v10232] using hc
    have v3256 : a 3255 = false := by
      have hc := clause_at a localFormula he 150 hint150 rfl
      simpa [CNF.Clause.eval, hint150, v10232] using hc
    have v3278 : a 3277 = false := by
      have hc := clause_at a localFormula he 151 hint151 rfl
      simpa [CNF.Clause.eval, hint151, v10232] using hc
    have v3300 : a 3299 = false := by
      have hc := clause_at a localFormula he 152 hint152 rfl
      simpa [CNF.Clause.eval, hint152, v10232] using hc
    have v3366 : a 3365 = false := by
      have hc := clause_at a localFormula he 153 hint153 rfl
      simpa [CNF.Clause.eval, hint153, v10232] using hc
    have v4099 : a 4098 = false := by
      have hc := clause_at a localFormula he 154 hint154 rfl
      simpa [CNF.Clause.eval, hint154, v10232] using hc
    have v4033 : a 4032 = false := by
      have hc := clause_at a localFormula he 155 hint155 rfl
      simpa [CNF.Clause.eval, hint155, v10232] using hc
    have v4055 : a 4054 = false := by
      have hc := clause_at a localFormula he 156 hint156 rfl
      simpa [CNF.Clause.eval, hint156, v10232] using hc
    have v1012 : a 1011 = false := by
      have hc := clause_at a localFormula he 157 hint157 rfl
      simpa [CNF.Clause.eval, hint157, v10232] using hc
    have v5204 : a 5203 = false := by
      have hc := clause_at a localFormula he 158 hint158 rfl
      simpa [CNF.Clause.eval, hint158, v5041] using hc
    have v5851 : a 5850 = false := by
      have hc := clause_at a localFormula he 159 hint159 rfl
      simpa [CNF.Clause.eval, hint159, v5041] using hc
    have v11628 : a 11627 = false := by
      have hc := clause_at a localFormula he 160 hint160 rfl
      simpa [CNF.Clause.eval, hint160, v5041] using hc
    have v10345 : a 10344 = false := by
      have hc := clause_at a localFormula he 161 hint161 rfl
      simpa [CNF.Clause.eval, hint161, v5041] using hc
    have v2905 : a 2904 = false := by
      have hc := clause_at a localFormula he 162 hint162 rfl
      simpa [CNF.Clause.eval, hint162, v5041] using hc
    have v3792 : a 3791 = false := by
      have hc := clause_at a localFormula he 163 hint163 rfl
      simpa [CNF.Clause.eval, hint163, v5041] using hc
    have v12004 : a 12003 = false := by
      have hc := clause_at a localFormula he 164 hint164 rfl
      simpa [CNF.Clause.eval, hint164, v5040, v5041] using hc
    have v11492 : a 11491 = false := by
      have hc := clause_at a localFormula he 165 hint165 rfl
      simpa [CNF.Clause.eval, hint165, v5020, v5041] using hc
    have v5829 : a 5828 = false := by
      have hc := clause_at a localFormula he 166 hint166 rfl
      simpa [CNF.Clause.eval, hint166, v10233] using hc
    have v5784 : a 5783 = false := by
      have hc := clause_at a localFormula he 167 hint167 rfl
      simpa [CNF.Clause.eval, hint167, v10233] using hc
    have v6015 : a 6014 = false := by
      have hc := clause_at a localFormula he 168 hint168 rfl
      simpa [CNF.Clause.eval, hint168, v10233] using hc
    have v4715 : a 4714 = false := by
      have hc := clause_at a localFormula he 169 hint169 rfl
      simpa [CNF.Clause.eval, hint169, v10233] using hc
    have v5182 : a 5181 = false := by
      have hc := clause_at a localFormula he 170 hint170 rfl
      simpa [CNF.Clause.eval, hint170, v5040, v10233] using hc
    have v4713 : a 4712 = false := by
      have hc := clause_at a localFormula he 171 hint171 rfl
      simpa [CNF.Clause.eval, hint171, v10233] using hc
    have v4698 : a 4697 = false := by
      have hc := clause_at a localFormula he 172 hint172 rfl
      simpa [CNF.Clause.eval, hint172, v10233] using hc
    have v4703 : a 4702 = false := by
      have hc := clause_at a localFormula he 173 hint173 rfl
      simpa [CNF.Clause.eval, hint173, v10233] using hc
    have v4649 : a 4648 = false := by
      have hc := clause_at a localFormula he 174 hint174 rfl
      simpa [CNF.Clause.eval, hint174, v10233] using hc
    have v4706 : a 4705 = false := by
      have hc := clause_at a localFormula he 175 hint175 rfl
      simpa [CNF.Clause.eval, hint175, v10233] using hc
    have v4697 : a 4696 = false := by
      have hc := clause_at a localFormula he 176 hint176 rfl
      simpa [CNF.Clause.eval, hint176, v10233] using hc
    have v4804 : a 4803 = false := by
      have hc := clause_at a localFormula he 177 hint177 rfl
      simpa [CNF.Clause.eval, hint177, v10233, v10232] using hc
    have v4716 : a 4715 = false := by
      have hc := clause_at a localFormula he 178 hint178 rfl
      simpa [CNF.Clause.eval, hint178, v10233, v10232] using hc
    have v11706 : a 11705 = false := by
      have hc := clause_at a localFormula he 179 hint179 rfl
      simpa [CNF.Clause.eval, hint179, v11505] using hc
    have v5433 : a 5432 = false := by
      have hc := clause_at a localFormula he 180 hint180 rfl
      simpa [CNF.Clause.eval, hint180, v5450] using hc
    have v5529 : a 5528 = false := by
      have hc := clause_at a localFormula he 181 hint181 rfl
      simpa [CNF.Clause.eval, hint181, v5143] using hc
    have v11581 : a 11580 = false := by
      have hc := clause_at a localFormula he 182 hint182 rfl
      simpa [CNF.Clause.eval, hint182, v5143] using hc
    have v5773 : a 5772 = false := by
      have hc := clause_at a localFormula he 183 hint183 rfl
      simpa [CNF.Clause.eval, hint183, v10217, v1452, v5040, v5041, v5784, v10232] using hc
    have v10830 : a 10829 = false := by
      have hc := clause_at a localFormula he 184 hint184 rfl
      simpa [CNF.Clause.eval, hint184, v1364, v10217, v10345] using hc
    have v3415 : a 3414 = false := by
      have hc := clause_at a localFormula he 185 hint185 rfl
      simpa [CNF.Clause.eval, hint185, v6250] using hc
    have v3239 : a 3238 = false := by
      have hc := clause_at a localFormula he 186 hint186 rfl
      simpa [CNF.Clause.eval, hint186, v6641] using hc
    have v1700 : a 1699 = false := by
      have hc := clause_at a localFormula he 187 hint187 rfl
      simpa [CNF.Clause.eval, hint187, v7276] using hc
    have v4039 : a 4038 = false := by
      have hc := clause_at a localFormula he 188 hint188 rfl
      simpa [CNF.Clause.eval, hint188, v9513] using hc
    have v12021 : a 12020 = true := by
      have hc := clause_at a localFormula he 189 hint189 rfl
      simpa [CNF.Clause.eval, hint189, v11490] using hc
    have v3196 : a 3195 = false := by
      have hc := clause_at a localFormula he 190 hint190 rfl
      simpa [CNF.Clause.eval, hint190, v10314, v10836] using hc
    have v6365 : a 6364 = true := by
      have hc := clause_at a localFormula he 191 hint191 rfl
      simpa [CNF.Clause.eval, hint191, v3458] using hc
    have v5167 : a 5166 = false := by
      have hc := clause_at a localFormula he 192 hint192 rfl
      simpa [CNF.Clause.eval, hint192, v1696, v5203, v5204] using hc
    have v11984 : a 11983 = false := by
      have hc := clause_at a localFormula he 193 hint193 rfl
      simpa [CNF.Clause.eval, hint193, v4630, v5040, v10233] using hc
    have v11982 : a 11981 = false := by
      have hc := clause_at a localFormula he 194 hint194 rfl
      simpa [CNF.Clause.eval, hint194, v4630, v4649, v5020, v11491, v11492] using hc
    have v3213 : a 3212 = false := by
      have hc := clause_at a localFormula he 195 hint195 rfl
      simpa [CNF.Clause.eval, hint195, v5355, v5446] using hc
    have v3248 : a 3247 = false := by
      have hc := clause_at a localFormula he 196 hint196 rfl
      simpa [CNF.Clause.eval, hint196, v6648] using hc
    have v11512 : a 11511 = false := by
      have hc := clause_at a localFormula he 197 hint197 rfl
      simpa [CNF.Clause.eval, hint197, v2728, v5040] using hc
    have v5163 : a 5162 = false := by
      have hc := clause_at a localFormula he 198 hint198 rfl
      simpa [CNF.Clause.eval, hint198, v5203, v5204] using hc
    have v5849 : a 5848 = true := by
      have hc := clause_at a localFormula he 199 hint199 rfl
      simpa [CNF.Clause.eval, hint199, v5850, v5851] using hc
    have v10829 : a 10828 = false := by
      have hc := clause_at a localFormula he 200 hint200 rfl
      simpa [CNF.Clause.eval, hint200, v10345] using hc
    have v10832 : a 10831 = false := by
      have hc := clause_at a localFormula he 201 hint201 rfl
      simpa [CNF.Clause.eval, hint201, v10345] using hc
    have v10835 : a 10834 = false := by
      have hc := clause_at a localFormula he 202 hint202 rfl
      simpa [CNF.Clause.eval, hint202, v10345] using hc
    have v10854 : a 10853 = false := by
      have hc := clause_at a localFormula he 203 hint203 rfl
      simpa [CNF.Clause.eval, hint203, v10345] using hc
    have v10849 : a 10848 = false := by
      have hc := clause_at a localFormula he 204 hint204 rfl
      simpa [CNF.Clause.eval, hint204, v10345] using hc
    have v7819 : a 7818 = false := by
      have hc := clause_at a localFormula he 205 hint205 rfl
      simpa [CNF.Clause.eval, hint205, v2905] using hc
    have v2903 : a 2902 = true := by
      have hc := clause_at a localFormula he 206 hint206 rfl
      simpa [CNF.Clause.eval, hint206, v2904, v2905] using hc
    have v3160 : a 3159 = false := by
      have hc := clause_at a localFormula he 207 hint207 rfl
      simpa [CNF.Clause.eval, hint207, v2905, v5355] using hc
    have v6259 : a 6258 = false := by
      have hc := clause_at a localFormula he 208 hint208 rfl
      simpa [CNF.Clause.eval, hint208, v3791, v3792] using hc
    have v7876 : a 7875 = false := by
      have hc := clause_at a localFormula he 209 hint209 rfl
      simpa [CNF.Clause.eval, hint209, v3791, v3792, v7888] using hc
    have v11526 : a 11525 = false := by
      have hc := clause_at a localFormula he 210 hint210 rfl
      simpa [CNF.Clause.eval, hint210, v12004] using hc
    have v11951 : a 11950 = false := by
      have hc := clause_at a localFormula he 211 hint211 rfl
      simpa [CNF.Clause.eval, hint211, v2950, v2970, v11474, v11475, v11476, v11477, v11480, v11482, v11483, v11486, v11489, v11492] using hc
    have v11939 : a 11938 = false := by
      have hc := clause_at a localFormula he 212 hint212 rfl
      simpa [CNF.Clause.eval, hint212, v2114, v2134, v11474, v11475, v11476, v11477, v11480, v11482, v11483, v11486, v11487, v11489, v11492] using hc
    have v5761 : a 5760 = false := by
      have hc := clause_at a localFormula he 213 hint213 rfl
      simpa [CNF.Clause.eval, hint213, v5784] using hc
    have v11017 : a 11016 = false := by
      have hc := clause_at a localFormula he 214 hint214 rfl
      simpa [CNF.Clause.eval, hint214, v5784] using hc
    have v11558 : a 11557 = false := by
      have hc := clause_at a localFormula he 215 hint215 rfl
      simpa [CNF.Clause.eval, hint215, v6015] using hc
    have v264 : a 263 = false := by
      have hc := clause_at a localFormula he 216 hint216 rfl
      simpa [CNF.Clause.eval, hint216, v5182] using hc
    have v3198 : a 3197 = false := by
      have hc := clause_at a localFormula he 217 hint217 rfl
      simpa [CNF.Clause.eval, hint217, v5355, v5433] using hc
    have v2641 : a 2640 = false := by
      have hc := clause_at a localFormula he 218 hint218 rfl
      simpa [CNF.Clause.eval, hint218, v5529] using hc
    have v11737 : a 11736 = false := by
      have hc := clause_at a localFormula he 219 hint219 rfl
      simpa [CNF.Clause.eval, hint219, v11581] using hc
    have v11788 : a 11787 = false := by
      have hc := clause_at a localFormula he 220 hint220 rfl
      simpa [CNF.Clause.eval, hint220, v4090, v4091, v4099, v11581] using hc
    have v11760 : a 11759 = false := by
      have hc := clause_at a localFormula he 221 hint221 rfl
      simpa [CNF.Clause.eval, hint221, v2288, v11581] using hc
    have v11744 : a 11743 = false := by
      have hc := clause_at a localFormula he 222 hint222 rfl
      simpa [CNF.Clause.eval, hint222, v1144, v11581] using hc
    have v5750 : a 5749 = false := by
      have hc := clause_at a localFormula he 223 hint223 rfl
      simpa [CNF.Clause.eval, hint223, v5773] using hc
    have v5610 : a 5609 = false := by
      have hc := clause_at a localFormula he 224 hint224 rfl
      simpa [CNF.Clause.eval, hint224, v5773] using hc
    have v10261 : a 10260 = false := by
      have hc := clause_at a localFormula he 225 hint225 rfl
      simpa [CNF.Clause.eval, hint225, v10830] using hc
    have v6411 : a 6410 = true := by
      have hc := clause_at a localFormula he 226 hint226 rfl
      simpa [CNF.Clause.eval, hint226, v6365] using hc
    have v249 : a 248 = false := by
      have hc := clause_at a localFormula he 227 hint227 rfl
      simpa [CNF.Clause.eval, hint227, v5167] using hc
    have v11520 : a 11519 = false := by
      have hc := clause_at a localFormula he 228 hint228 rfl
      simpa [CNF.Clause.eval, hint228, v5040, v11982, v11984] using hc
    have v3210 : a 3209 = true := by
      have hc := clause_at a localFormula he 229 hint229 rfl
      simpa [CNF.Clause.eval, hint229, v3207, v3195, v3196, v3198, v3203, v3204, v3212, v3213] using hc
    have v245 : a 244 = false := by
      have hc := clause_at a localFormula he 230 hint230 rfl
      simpa [CNF.Clause.eval, hint230, v5163] using hc
    have v5782 : a 5781 = false := by
      have hc := clause_at a localFormula he 231 hint231 rfl
      simpa [CNF.Clause.eval, hint231, v5849] using hc
    have v4253 : a 4252 = false := by
      have hc := clause_at a localFormula he 232 hint232 rfl
      simpa [CNF.Clause.eval, hint232, v5849] using hc
    have v5621 : a 5620 = false := by
      have hc := clause_at a localFormula he 233 hint233 rfl
      simpa [CNF.Clause.eval, hint233, v5849] using hc
    have v10260 : a 10259 = false := by
      have hc := clause_at a localFormula he 234 hint234 rfl
      simpa [CNF.Clause.eval, hint234, v10829] using hc
    have v10262 : a 10261 = false := by
      have hc := clause_at a localFormula he 235 hint235 rfl
      simpa [CNF.Clause.eval, hint235, v10832] using hc
    have v10265 : a 10264 = false := by
      have hc := clause_at a localFormula he 236 hint236 rfl
      simpa [CNF.Clause.eval, hint236, v10835] using hc
    have v10273 : a 10272 = false := by
      have hc := clause_at a localFormula he 237 hint237 rfl
      simpa [CNF.Clause.eval, hint237, v10854] using hc
    have v10270 : a 10269 = false := by
      have hc := clause_at a localFormula he 238 hint238 rfl
      simpa [CNF.Clause.eval, hint238, v10849] using hc
    have v3380 : a 3379 = false := by
      have hc := clause_at a localFormula he 239 hint239 rfl
      simpa [CNF.Clause.eval, hint239, v5355, v7819] using hc
    have v9519 : a 9518 = false := by
      have hc := clause_at a localFormula he 240 hint240 rfl
      simpa [CNF.Clause.eval, hint240, v2903] using hc
    have v9451 : a 9450 = false := by
      have hc := clause_at a localFormula he 241 hint241 rfl
      simpa [CNF.Clause.eval, hint241, v2903] using hc
    have v6255 : a 6254 = false := by
      have hc := clause_at a localFormula he 242 hint242 rfl
      simpa [CNF.Clause.eval, hint242, v2903] using hc
    have v6760 : a 6759 = false := by
      have hc := clause_at a localFormula he 243 hint243 rfl
      simpa [CNF.Clause.eval, hint243, v2903] using hc
    have v7049 : a 7048 = false := by
      have hc := clause_at a localFormula he 244 hint244 rfl
      simpa [CNF.Clause.eval, hint244, v2903] using hc
    have v7874 : a 7873 = false := by
      have hc := clause_at a localFormula he 245 hint245 rfl
      simpa [CNF.Clause.eval, hint245, v2903] using hc
    have v9004 : a 9003 = false := by
      have hc := clause_at a localFormula he 246 hint246 rfl
      simpa [CNF.Clause.eval, hint246, v2903] using hc
    have v3429 : a 3428 = false := by
      have hc := clause_at a localFormula he 247 hint247 rfl
      simpa [CNF.Clause.eval, hint247, v6259] using hc
    have v3407 : a 3406 = false := by
      have hc := clause_at a localFormula he 248 hint248 rfl
      simpa [CNF.Clause.eval, hint248, v5355, v7876] using hc
    have v11513 : a 11512 = false := by
      have hc := clause_at a localFormula he 249 hint249 rfl
      simpa [CNF.Clause.eval, hint249, v881, v11951] using hc
    have v11510 : a 11509 = false := by
      have hc := clause_at a localFormula he 250 hint250 rfl
      simpa [CNF.Clause.eval, hint250, v5040, v11939] using hc
    have v11878 : a 11877 = false := by
      have hc := clause_at a localFormula he 251 hint251 rfl
      simpa [CNF.Clause.eval, hint251, v1058, v1078, v11017] using hc
    have v7898 : a 7897 = false := by
      have hc := clause_at a localFormula he 252 hint252 rfl
      simpa [CNF.Clause.eval, hint252, v2641] using hc
    have v6145 : a 6144 = false := by
      have hc := clause_at a localFormula he 253 hint253 rfl
      simpa [CNF.Clause.eval, hint253, v2641] using hc
    have v8376 : a 8375 = false := by
      have hc := clause_at a localFormula he 254 hint254 rfl
      simpa [CNF.Clause.eval, hint254, v2641] using hc
    have v6701 : a 6700 = false := by
      have hc := clause_at a localFormula he 255 hint255 rfl
      simpa [CNF.Clause.eval, hint255, v2641] using hc
    have v6053 : a 6052 = false := by
      have hc := clause_at a localFormula he 256 hint256 rfl
      simpa [CNF.Clause.eval, hint256, v2641] using hc
    have v9450 : a 9449 = false := by
      have hc := clause_at a localFormula he 257 hint257 rfl
      simpa [CNF.Clause.eval, hint257, v2641] using hc
    have v5587 : a 5586 = false := by
      have hc := clause_at a localFormula he 258 hint258 rfl
      simpa [CNF.Clause.eval, hint258, v5610] using hc
    have v11841 : a 11840 = false := by
      have hc := clause_at a localFormula he 259 hint259 rfl
      simpa [CNF.Clause.eval, hint259, v1100, v10232, v10261, v10262, v10265, v10270, v10273, v10345] using hc
    have v5809 : a 5808 = false := by
      have hc := clause_at a localFormula he 260 hint260 rfl
      simpa [CNF.Clause.eval, hint260, v6411] using hc
    have v10848 : a 10847 = true := by
      have hc := clause_at a localFormula he 261 hint261 rfl
      simpa [CNF.Clause.eval, hint261, v10315, v3210] using hc
    have v5759 : a 5758 = false := by
      have hc := clause_at a localFormula he 262 hint262 rfl
      simpa [CNF.Clause.eval, hint262, v5782] using hc
    have v5598 : a 5597 = false := by
      have hc := clause_at a localFormula he 263 hint263 rfl
      simpa [CNF.Clause.eval, hint263, v5621] using hc
    have v11847 : a 11846 = false := by
      have hc := clause_at a localFormula he 264 hint264 rfl
      simpa [CNF.Clause.eval, hint264, v10260] using hc
    have v4047 : a 4046 = false := by
      have hc := clause_at a localFormula he 265 hint265 rfl
      simpa [CNF.Clause.eval, hint265, v9519] using hc
    have v4025 : a 4024 = false := by
      have hc := clause_at a localFormula he 266 hint266 rfl
      simpa [CNF.Clause.eval, hint266, v9451] using hc
    have v3424 : a 3423 = false := by
      have hc := clause_at a localFormula he 267 hint267 rfl
      simpa [CNF.Clause.eval, hint267, v6255] using hc
    have v3292 : a 3291 = false := by
      have hc := clause_at a localFormula he 268 hint268 rfl
      simpa [CNF.Clause.eval, hint268, v6760] using hc
    have v3358 : a 3357 = false := by
      have hc := clause_at a localFormula he 269 hint269 rfl
      simpa [CNF.Clause.eval, hint269, v7049] using hc
    have v3402 : a 3401 = false := by
      have hc := clause_at a localFormula he 270 hint270 rfl
      simpa [CNF.Clause.eval, hint270, v5355, v7874] using hc
    have v2588 : a 2587 = false := by
      have hc := clause_at a localFormula he 271 hint271 rfl
      simpa [CNF.Clause.eval, hint271, v9004] using hc
    have v11700 : a 11699 = false := by
      have hc := clause_at a localFormula he 272 hint272 rfl
      simpa [CNF.Clause.eval, hint272, v2244, v11501, v11504, v11505, v11506, v11507, v11510, v11511, v11512, v11515, v11518, v11520] using hc
    have v11685 : a 11684 = false := by
      have hc := clause_at a localFormula he 273 hint273 rfl
      simpa [CNF.Clause.eval, hint273, v2992, v11501, v11504, v11505, v11506, v11507, v11510, v11511, v11512, v11515, v11518, v11520] using hc
    have v10684 : a 10683 = false := by
      have hc := clause_at a localFormula he 274 hint274 rfl
      simpa [CNF.Clause.eval, hint274, v11878] using hc
    have v3423 : a 3422 = false := by
      have hc := clause_at a localFormula he 275 hint275 rfl
      simpa [CNF.Clause.eval, hint275, v5355, v7898] using hc
    have v3379 : a 3378 = false := by
      have hc := clause_at a localFormula he 276 hint276 rfl
      simpa [CNF.Clause.eval, hint276, v6145] using hc
    have v56 : a 55 = false := by
      have hc := clause_at a localFormula he 277 hint277 rfl
      simpa [CNF.Clause.eval, hint277, v8376] using hc
    have v3269 : a 3268 = false := by
      have hc := clause_at a localFormula he 278 hint278 rfl
      simpa [CNF.Clause.eval, hint278, v6701] using hc
    have v3159 : a 3158 = false := by
      have hc := clause_at a localFormula he 279 hint279 rfl
      simpa [CNF.Clause.eval, hint279, v6053] using hc
    have v4024 : a 4023 = false := by
      have hc := clause_at a localFormula he 280 hint280 rfl
      simpa [CNF.Clause.eval, hint280, v9450] using hc
    have v11393 : a 11392 = false := by
      have hc := clause_at a localFormula he 281 hint281 rfl
      simpa [CNF.Clause.eval, hint281, v11841] using hc
    have v5605 : a 5604 = false := by
      have hc := clause_at a localFormula he 282 hint282 rfl
      simpa [CNF.Clause.eval, hint282, v5809] using hc
    have v11399 : a 11398 = false := by
      have hc := clause_at a localFormula he 283 hint283 rfl
      simpa [CNF.Clause.eval, hint283, v11847] using hc
    have v5623 : a 5622 = false := by
      have hc := clause_at a localFormula he 284 hint284 rfl
      simpa [CNF.Clause.eval, hint284, v3195, v3196, v3198, v3203, v3212, v4024, v4025, v4033, v5355, v5441] using hc
    have v11764 : a 11763 = false := by
      have hc := clause_at a localFormula he 285 hint285 rfl
      simpa [CNF.Clause.eval, hint285, v2579, v2588, v2596, v11581] using hc
    have v2645 : a 2644 = false := by
      have hc := clause_at a localFormula he 286 hint286 rfl
      simpa [CNF.Clause.eval, hint286, v11700] using hc
    have v10400 : a 10399 = false := by
      have hc := clause_at a localFormula he 287 hint287 rfl
      simpa [CNF.Clause.eval, hint287, v11685] using hc
    have v11833 : a 11832 = false := by
      have hc := clause_at a localFormula he 288 hint288 rfl
      simpa [CNF.Clause.eval, hint288, v3261, v3269, v3278, v10345] using hc
    have v5462 : a 5461 = true := by
      have hc := clause_at a localFormula he 289 hint289 rfl
      simpa [CNF.Clause.eval, hint289, v5443, v4024, v4033] using hc
    have v5582 : a 5581 = false := by
      have hc := clause_at a localFormula he 290 hint290 rfl
      simpa [CNF.Clause.eval, hint290, v5605] using hc
    have v5600 : a 5599 = false := by
      have hc := clause_at a localFormula he 291 hint291 rfl
      simpa [CNF.Clause.eval, hint291, v5623] using hc
    have v10555 : a 10554 = false := by
      have hc := clause_at a localFormula he 292 hint292 rfl
      simpa [CNF.Clause.eval, hint292, v10400] using hc
    have v11387 : a 11386 = false := by
      have hc := clause_at a localFormula he 293 hint293 rfl
      simpa [CNF.Clause.eval, hint293, v11833] using hc
    have v5907 : a 5906 = false := by
      have hc := clause_at a localFormula he 294 hint294 rfl
      simpa [CNF.Clause.eval, hint294, v5462] using hc
    have v5461 : a 5460 = false := by
      have hc := clause_at a localFormula he 295 hint295 rfl
      simpa [CNF.Clause.eval, hint295, v5462] using hc
    have v4866 : a 4865 = false := by
      have hc := clause_at a localFormula he 296 hint296 rfl
      simpa [CNF.Clause.eval, hint296, v5462, v5479] using hc
    have v49 : a 48 = false := by
      have hc := clause_at a localFormula he 297 hint297 rfl
      simpa [CNF.Clause.eval, hint297, v10555] using hc
    have v11604 : a 11603 = false := by
      have hc := clause_at a localFormula he 298 hint298 rfl
      simpa [CNF.Clause.eval, hint298, v5907] using hc
    have v4034 : a 4033 = true := by
      have hc := clause_at a localFormula he 299 hint299 rfl
      simpa [CNF.Clause.eval, hint299, v5443, v4024, v5461] using hc
    have v12005 : a 12004 = false := by
      have hc := clause_at a localFormula he 300 hint300 rfl
      simpa [CNF.Clause.eval, hint300, v11604] using hc
    have v12009 : a 12008 = false := by
      have hc := clause_at a localFormula he 301 hint301 rfl
      simpa [CNF.Clause.eval, hint301, v11604] using hc
    have v12011 : a 12010 = false := by
      have hc := clause_at a localFormula he 302 hint302 rfl
      simpa [CNF.Clause.eval, hint302, v11604] using hc
    have v12010 : a 12009 = false := by
      have hc := clause_at a localFormula he 303 hint303 rfl
      simpa [CNF.Clause.eval, hint303, v11604] using hc
    have v12012 : a 12011 = false := by
      have hc := clause_at a localFormula he 304 hint304 rfl
      simpa [CNF.Clause.eval, hint304, v11604] using hc
    have v12007 : a 12006 = false := by
      have hc := clause_at a localFormula he 305 hint305 rfl
      simpa [CNF.Clause.eval, hint305, v11604] using hc
    have v12015 : a 12014 = false := by
      have hc := clause_at a localFormula he 306 hint306 rfl
      simpa [CNF.Clause.eval, hint306, v5041, v11604] using hc
    have v10411 : a 10410 = false := by
      have hc := clause_at a localFormula he 307 hint307 rfl
      simpa [CNF.Clause.eval, hint307, v1433, v1434, v1439, v1442, v1452, v11604] using hc
    have v11675 : a 11674 = false := by
      have hc := clause_at a localFormula he 308 hint308 rfl
      simpa [CNF.Clause.eval, hint308, v1012, v11604] using hc
    have v9459 : a 9458 = true := by
      have hc := clause_at a localFormula he 309 hint309 rfl
      simpa [CNF.Clause.eval, hint309, v4034] using hc
    have v10891 : a 10890 = true := by
      have hc := clause_at a localFormula he 310 hint310 rfl
      simpa [CNF.Clause.eval, hint310, v4034] using hc
    have v3388 : a 3387 = false := by
      have hc := clause_at a localFormula he 311 hint311 rfl
      simpa [CNF.Clause.eval, hint311, v4034, v5355] using hc
    have v11881 : a 11880 = false := by
      have hc := clause_at a localFormula he 312 hint312 rfl
      simpa [CNF.Clause.eval, hint312, v4034, v11017] using hc
    have v11848 : a 11847 = false := by
      have hc := clause_at a localFormula he 313 hint313 rfl
      simpa [CNF.Clause.eval, hint313, v1354, v4034] using hc
    have v11527 : a 11526 = false := by
      have hc := clause_at a localFormula he 314 hint314 rfl
      simpa [CNF.Clause.eval, hint314, v12005] using hc
    have v11530 : a 11529 = false := by
      have hc := clause_at a localFormula he 315 hint315 rfl
      simpa [CNF.Clause.eval, hint315, v12009] using hc
    have v11532 : a 11531 = false := by
      have hc := clause_at a localFormula he 316 hint316 rfl
      simpa [CNF.Clause.eval, hint316, v12011] using hc
    have v11531 : a 11530 = false := by
      have hc := clause_at a localFormula he 317 hint317 rfl
      simpa [CNF.Clause.eval, hint317, v12010] using hc
    have v11533 : a 11532 = false := by
      have hc := clause_at a localFormula he 318 hint318 rfl
      simpa [CNF.Clause.eval, hint318, v12012] using hc
    have v11529 : a 11528 = false := by
      have hc := clause_at a localFormula he 319 hint319 rfl
      simpa [CNF.Clause.eval, hint319, v12007] using hc
    have v11534 : a 11533 = false := by
      have hc := clause_at a localFormula he 320 hint320 rfl
      simpa [CNF.Clause.eval, hint320, v12015] using hc
    have v4825 : a 4824 = false := by
      have hc := clause_at a localFormula he 321 hint321 rfl
      simpa [CNF.Clause.eval, hint321, v9459] using hc
    have v11838 : a 11837 = false := by
      have hc := clause_at a localFormula he 322 hint322 rfl
      simpa [CNF.Clause.eval, hint322, v4696, v4697, v4698, v4703, v4706, v4713, v4715, v4716, v9459, v10345] using hc
    have v10687 : a 10686 = false := by
      have hc := clause_at a localFormula he 323 hint323 rfl
      simpa [CNF.Clause.eval, hint323, v11881] using hc
    have v11400 : a 11399 = false := by
      have hc := clause_at a localFormula he 324 hint324 rfl
      simpa [CNF.Clause.eval, hint324, v11848] using hc
    have v11708 : a 11707 = false := by
      have hc := clause_at a localFormula he 325 hint325 rfl
      simpa [CNF.Clause.eval, hint325, v11527] using hc
    have v11390 : a 11389 = false := by
      have hc := clause_at a localFormula he 326 hint326 rfl
      simpa [CNF.Clause.eval, hint326, v11838] using hc
    have v10218 : a 10217 = true := by
      have hc := clause_at a localFormula he 327 hint327 rfl
      simpa [CNF.Clause.eval, hint327, v38, v881, v2645, v3432, v4166, v5020, v5040, v5441, v5479, v10217, v10393, v10401, v10836, v11511] using hc
    have v1625 : a 1624 = false := by
      have hc := clause_at a localFormula he 328 hint328 rfl
      simpa [CNF.Clause.eval, hint328, v10218] using hc
    have v1610 : a 1609 = false := by
      have hc := clause_at a localFormula he 329 hint329 rfl
      simpa [CNF.Clause.eval, hint329, v10218] using hc
    have v1615 : a 1614 = false := by
      have hc := clause_at a localFormula he 330 hint330 rfl
      simpa [CNF.Clause.eval, hint330, v10218] using hc
    have v1716 : a 1715 = false := by
      have hc := clause_at a localFormula he 331 hint331 rfl
      simpa [CNF.Clause.eval, hint331, v10218, v10232] using hc
    have v1760 : a 1759 = false := by
      have hc := clause_at a localFormula he 332 hint332 rfl
      simpa [CNF.Clause.eval, hint332, v10218, v10232] using hc
    have v11843 : a 11842 = false := by
      have hc := clause_at a localFormula he 333 hint333 rfl
      simpa [CNF.Clause.eval, hint333, v10212, v10218, v10232, v10345] using hc
    have v12025 : a 12024 = false := by
      have hc := clause_at a localFormula he 334 hint334 rfl
      simpa [CNF.Clause.eval, hint334, v1652, v5040, v10218] using hc
    have v11697 : a 11696 = false := by
      have hc := clause_at a localFormula he 335 hint335 rfl
      simpa [CNF.Clause.eval, hint335, v1696, v1700, v1716, v10218, v11504, v11506, v11507, v11510, v11511, v11512, v11515, v11518, v11520] using hc
    have v11752 : a 11751 = false := by
      have hc := clause_at a localFormula he 336 hint336 rfl
      simpa [CNF.Clause.eval, hint336, v1760, v11581] using hc
    have v11395 : a 11394 = false := by
      have hc := clause_at a localFormula he 337 hint337 rfl
      simpa [CNF.Clause.eval, hint337, v11843] using hc
    have v11935 : a 11934 = false := by
      have hc := clause_at a localFormula he 338 hint338 rfl
      simpa [CNF.Clause.eval, hint338, v5020, v11491, v11492] using hc
    have v11955 : a 11954 = false := by
      have hc := clause_at a localFormula he 339 hint339 rfl
      simpa [CNF.Clause.eval, hint339, v5020, v11491, v11492] using hc
    have v1628 : a 1627 = false := by
      have hc := clause_at a localFormula he 340 hint340 rfl
      simpa [CNF.Clause.eval, hint340, v10218, v10232] using hc
    have v11679 : a 11678 = false := by
      have hc := clause_at a localFormula he 341 hint341 rfl
      simpa [CNF.Clause.eval, hint341, v1608, v1610, v1615, v1625, v1628, v11504, v11505, v11506, v11507, v11510, v11511, v11512, v11515, v11518, v11520] using hc
    have v10395 : a 10394 = false := by
      have hc := clause_at a localFormula he 342 hint342 rfl
      simpa [CNF.Clause.eval, hint342, v11679] using hc
    have v11509 : a 11508 = false := by
      have hc := clause_at a localFormula he 343 hint343 rfl
      simpa [CNF.Clause.eval, hint343, v881, v11935] using hc
    have v11514 : a 11513 = false := by
      have hc := clause_at a localFormula he 344 hint344 rfl
      simpa [CNF.Clause.eval, hint344, v881, v11955] using hc
    have v5779 : a 5778 = false := by
      have hc := clause_at a localFormula he 345 hint345 rfl
      simpa [CNF.Clause.eval, hint345, v38, v881, v3198, v3213, v3432, v4166, v5020, v5040, v5441, v5462, v5587, v10393, v10395, v10401, v10411, v10836, v11752] using hc
    have v5756 : a 5755 = false := by
      have hc := clause_at a localFormula he 346 hint346 rfl
      simpa [CNF.Clause.eval, hint346, v5779] using hc
    have v5528 : a 5527 = false := by
      have hc := clause_at a localFormula he 347 hint347 rfl
      simpa [CNF.Clause.eval, hint347, v5041, v5182, v5756, v5761] using hc
    have v5760 : a 5759 = true := by
      have hc := clause_at a localFormula he 348 hint348 rfl
      simpa [CNF.Clause.eval, hint348, v5750, v5756, v5759, v5761] using hc
    have v2640 : a 2639 = false := by
      have hc := clause_at a localFormula he 349 hint349 rfl
      simpa [CNF.Clause.eval, hint349, v5528] using hc
    have v5524 : a 5523 = true := by
      have hc := clause_at a localFormula he 350 hint350 rfl
      simpa [CNF.Clause.eval, hint350, v5528, v5529] using hc
    have v5783 : a 5782 = true := by
      have hc := clause_at a localFormula he 351 hint351 rfl
      simpa [CNF.Clause.eval, hint351, v5760] using hc
    have v2636 : a 2635 = true := by
      have hc := clause_at a localFormula he 352 hint352 rfl
      simpa [CNF.Clause.eval, hint352, v2640, v2641] using hc
    have v3613 : a 3612 = false := by
      have hc := clause_at a localFormula he 353 hint353 rfl
      simpa [CNF.Clause.eval, hint353, v5524] using hc
    have v3610 : a 3609 = false := by
      have hc := clause_at a localFormula he 354 hint354 rfl
      simpa [CNF.Clause.eval, hint354, v5524] using hc
    have v3608 : a 3607 = false := by
      have hc := clause_at a localFormula he 355 hint355 rfl
      simpa [CNF.Clause.eval, hint355, v5524] using hc
    have v3607 : a 3606 = false := by
      have hc := clause_at a localFormula he 356 hint356 rfl
      simpa [CNF.Clause.eval, hint356, v5524] using hc
    have v3604 : a 3603 = false := by
      have hc := clause_at a localFormula he 357 hint357 rfl
      simpa [CNF.Clause.eval, hint357, v5524] using hc
    have v5290 : a 5289 = false := by
      have hc := clause_at a localFormula he 358 hint358 rfl
      simpa [CNF.Clause.eval, hint358, v5524] using hc
    have v6010 : a 6009 = false := by
      have hc := clause_at a localFormula he 359 hint359 rfl
      simpa [CNF.Clause.eval, hint359, v5524] using hc
    have v3602 : a 3601 = false := by
      have hc := clause_at a localFormula he 360 hint360 rfl
      simpa [CNF.Clause.eval, hint360, v5524] using hc
    have v6035 : a 6034 = false := by
      have hc := clause_at a localFormula he 361 hint361 rfl
      simpa [CNF.Clause.eval, hint361, v5524] using hc
    have v5618 : a 5617 = false := by
      have hc := clause_at a localFormula he 362 hint362 rfl
      simpa [CNF.Clause.eval, hint362, v5524] using hc
    have v3563 : a 3562 = false := by
      have hc := clause_at a localFormula he 363 hint363 rfl
      simpa [CNF.Clause.eval, hint363, v5524] using hc
    have v3554 : a 3553 = false := by
      have hc := clause_at a localFormula he 364 hint364 rfl
      simpa [CNF.Clause.eval, hint364, v5524] using hc
    have v3544 : a 3543 = false := by
      have hc := clause_at a localFormula he 365 hint365 rfl
      simpa [CNF.Clause.eval, hint365, v5524, v8698] using hc
    have v3594 : a 3593 = false := by
      have hc := clause_at a localFormula he 366 hint366 rfl
      simpa [CNF.Clause.eval, hint366, v5524, v8737] using hc
    have v11966 : a 11965 = false := by
      have hc := clause_at a localFormula he 367 hint367 rfl
      simpa [CNF.Clause.eval, hint367, v5524, v8682, v11472, v11473, v11474, v11475, v11476, v11477, v11478, v11479, v11480, v11481, v11482, v11483, v11484, v11485, v11486, v11487, v11488, v11489, v11491, v11492] using hc
    have v7135 : a 7134 = false := by
      have hc := clause_at a localFormula he 368 hint368 rfl
      simpa [CNF.Clause.eval, hint368, v5783] using hc
    have v7438 : a 7437 = false := by
      have hc := clause_at a localFormula he 369 hint369 rfl
      simpa [CNF.Clause.eval, hint369, v5783] using hc
    have v5181 : a 5180 = false := by
      have hc := clause_at a localFormula he 370 hint370 rfl
      simpa [CNF.Clause.eval, hint370, v5783] using hc
    have v7845 : a 7844 = false := by
      have hc := clause_at a localFormula he 371 hint371 rfl
      simpa [CNF.Clause.eval, hint371, v5783] using hc
    have v8427 : a 8426 = false := by
      have hc := clause_at a localFormula he 372 hint372 rfl
      simpa [CNF.Clause.eval, hint372, v5783] using hc
    have v9689 : a 9688 = false := by
      have hc := clause_at a localFormula he 373 hint373 rfl
      simpa [CNF.Clause.eval, hint373, v5783] using hc
    have v8416 : a 8415 = false := by
      have hc := clause_at a localFormula he 374 hint374 rfl
      simpa [CNF.Clause.eval, hint374, v2636] using hc
    have v9866 : a 9865 = false := by
      have hc := clause_at a localFormula he 375 hint375 rfl
      simpa [CNF.Clause.eval, hint375, v2636] using hc
    have v9518 : a 9517 = false := by
      have hc := clause_at a localFormula he 376 hint376 rfl
      simpa [CNF.Clause.eval, hint376, v2636] using hc
    have v6104 : a 6103 = false := by
      have hc := clause_at a localFormula he 377 hint377 rfl
      simpa [CNF.Clause.eval, hint377, v2636] using hc
    have v6213 : a 6212 = false := by
      have hc := clause_at a localFormula he 378 hint378 rfl
      simpa [CNF.Clause.eval, hint378, v2636] using hc
    have v6759 : a 6758 = false := by
      have hc := clause_at a localFormula he 379 hint379 rfl
      simpa [CNF.Clause.eval, hint379, v2636] using hc
    have v11682 : a 11681 = true := by
      have hc := clause_at a localFormula he 380 hint380 rfl
      simpa [CNF.Clause.eval, hint380, v2636] using hc
    have v10447 : a 10446 = false := by
      have hc := clause_at a localFormula he 381 hint381 rfl
      simpa [CNF.Clause.eval, hint381, v2636, v11675] using hc
    have v10445 : a 10444 = false := by
      have hc := clause_at a localFormula he 382 hint382 rfl
      simpa [CNF.Clause.eval, hint382, v5290] using hc
    have v11553 : a 11552 = false := by
      have hc := clause_at a localFormula he 383 hint383 rfl
      simpa [CNF.Clause.eval, hint383, v6010] using hc
    have v10495 : a 10494 = false := by
      have hc := clause_at a localFormula he 384 hint384 rfl
      simpa [CNF.Clause.eval, hint384, v6035] using hc
    have v5595 : a 5594 = false := by
      have hc := clause_at a localFormula he 385 hint385 rfl
      simpa [CNF.Clause.eval, hint385, v5618] using hc
    have v11516 : a 11515 = false := by
      have hc := clause_at a localFormula he 386 hint386 rfl
      simpa [CNF.Clause.eval, hint386, v881, v11966] using hc
    have v1804 : a 1803 = false := by
      have hc := clause_at a localFormula he 387 hint387 rfl
      simpa [CNF.Clause.eval, hint387, v7135] using hc
    have v263 : a 262 = false := by
      have hc := clause_at a localFormula he 388 hint388 rfl
      simpa [CNF.Clause.eval, hint388, v5181] using hc
    have v5178 : a 5177 = true := by
      have hc := clause_at a localFormula he 389 hint389 rfl
      simpa [CNF.Clause.eval, hint389, v5181, v5164, v5182, v5204] using hc
    have v4276 : a 4275 = false := by
      have hc := clause_at a localFormula he 390 hint390 rfl
      simpa [CNF.Clause.eval, hint390, v5849, v9689] using hc
    have v2851 : a 2850 = false := by
      have hc := clause_at a localFormula he 391 hint391 rfl
      simpa [CNF.Clause.eval, hint391, v9866] using hc
    have v4046 : a 4045 = false := by
      have hc := clause_at a localFormula he 392 hint392 rfl
      simpa [CNF.Clause.eval, hint392, v9518] using hc
    have v3181 : a 3180 = false := by
      have hc := clause_at a localFormula he 393 hint393 rfl
      simpa [CNF.Clause.eval, hint393, v6104] using hc
    have v3401 : a 3400 = false := by
      have hc := clause_at a localFormula he 394 hint394 rfl
      simpa [CNF.Clause.eval, hint394, v6213] using hc
    have v3291 : a 3290 = false := by
      have hc := clause_at a localFormula he 395 hint395 rfl
      simpa [CNF.Clause.eval, hint395, v6759] using hc
    have v10862 : a 10861 = false := by
      have hc := clause_at a localFormula he 396 hint396 rfl
      simpa [CNF.Clause.eval, hint396, v10447] using hc
    have v11648 : a 11647 = false := by
      have hc := clause_at a localFormula he 397 hint397 rfl
      simpa [CNF.Clause.eval, hint397, v5849, v5582, v5587, v5595, v5600] using hc
    have v5599 : a 5598 = true := by
      have hc := clause_at a localFormula he 398 hint398 rfl
      simpa [CNF.Clause.eval, hint398, v5587, v5582, v5595, v5598, v5600] using hc
    have v11365 : a 11364 = false := by
      have hc := clause_at a localFormula he 399 hint399 rfl
      simpa [CNF.Clause.eval, hint399, v5773, v4034, v5582, v5595, v5849] using hc
    have v260 : a 259 = true := by
      have hc := clause_at a localFormula he 400 hint400 rfl
      simpa [CNF.Clause.eval, hint400, v245, v246, v247, v249, v254, v255, v261, v263, v264] using hc
    have v3867 : a 3866 = false := by
      have hc := clause_at a localFormula he 401 hint401 rfl
      simpa [CNF.Clause.eval, hint401, v5178] using hc
    have v3869 : a 3868 = false := by
      have hc := clause_at a localFormula he 402 hint402 rfl
      simpa [CNF.Clause.eval, hint402, v5178] using hc
    have v3872 : a 3871 = false := by
      have hc := clause_at a localFormula he 403 hint403 rfl
      simpa [CNF.Clause.eval, hint403, v5178] using hc
    have v3823 : a 3822 = false := by
      have hc := clause_at a localFormula he 404 hint404 rfl
      simpa [CNF.Clause.eval, hint404, v5178] using hc
    have v3825 : a 3824 = false := by
      have hc := clause_at a localFormula he 405 hint405 rfl
      simpa [CNF.Clause.eval, hint405, v5178] using hc
    have v3873 : a 3872 = false := by
      have hc := clause_at a localFormula he 406 hint406 rfl
      simpa [CNF.Clause.eval, hint406, v5178] using hc
    have v3828 : a 3827 = false := by
      have hc := clause_at a localFormula he 407 hint407 rfl
      simpa [CNF.Clause.eval, hint407, v5178] using hc
    have v3829 : a 3828 = false := by
      have hc := clause_at a localFormula he 408 hint408 rfl
      simpa [CNF.Clause.eval, hint408, v5178] using hc
    have v3831 : a 3830 = false := by
      have hc := clause_at a localFormula he 409 hint409 rfl
      simpa [CNF.Clause.eval, hint409, v5178] using hc
    have v3879 : a 3878 = false := by
      have hc := clause_at a localFormula he 410 hint410 rfl
      simpa [CNF.Clause.eval, hint410, v5178, v7438] using hc
    have v3834 : a 3833 = false := by
      have hc := clause_at a localFormula he 411 hint411 rfl
      simpa [CNF.Clause.eval, hint411, v5178] using hc
    have v3875 : a 3874 = false := by
      have hc := clause_at a localFormula he 412 hint412 rfl
      simpa [CNF.Clause.eval, hint412, v5178] using hc
    have v3878 : a 3877 = false := by
      have hc := clause_at a localFormula he 413 hint413 rfl
      simpa [CNF.Clause.eval, hint413, v5178] using hc
    have v5896 : a 5895 = false := by
      have hc := clause_at a localFormula he 414 hint414 rfl
      simpa [CNF.Clause.eval, hint414, v5041, v5178] using hc
    have v3859 : a 3858 = false := by
      have hc := clause_at a localFormula he 415 hint415 rfl
      simpa [CNF.Clause.eval, hint415, v5178, v7431] using hc
    have v3815 : a 3814 = false := by
      have hc := clause_at a localFormula he 416 hint416 rfl
      simpa [CNF.Clause.eval, hint416, v5178, v7525] using hc
    have v11768 : a 11767 = false := by
      have hc := clause_at a localFormula he 417 hint417 rfl
      simpa [CNF.Clause.eval, hint417, v2851, v2860, v11581] using hc
    have v11720 : a 11719 = false := by
      have hc := clause_at a localFormula he 418 hint418 rfl
      simpa [CNF.Clause.eval, hint418, v4039, v4046, v4047, v4055, v11504, v11506, v11507, v11515, v11518, v11520] using hc
    have v11880 : a 11879 = false := by
      have hc := clause_at a localFormula he 419 hint419 rfl
      simpa [CNF.Clause.eval, hint419, v3283, v3291, v3292, v3300, v11017] using hc
    have v11705 : a 11704 = false := by
      have hc := clause_at a localFormula he 420 hint420 rfl
      simpa [CNF.Clause.eval, hint420, v3291, v5020, v5040, v11387, v11390] using hc
    have v5622 : a 5621 = true := by
      have hc := clause_at a localFormula he 421 hint421 rfl
      simpa [CNF.Clause.eval, hint421, v5599] using hc
    have v10450 : a 10449 = true := by
      have hc := clause_at a localFormula he 422 hint422 rfl
      simpa [CNF.Clause.eval, hint422, v260] using hc
    have v5818 : a 5817 = false := by
      have hc := clause_at a localFormula he 423 hint423 rfl
      simpa [CNF.Clause.eval, hint423, v3859, v3867, v3869, v3872, v3873, v3875, v3878, v3879, v5041] using hc
    have v11593 : a 11592 = false := by
      have hc := clause_at a localFormula he 424 hint424 rfl
      simpa [CNF.Clause.eval, hint424, v5896] using hc
    have v10686 : a 10685 = false := by
      have hc := clause_at a localFormula he 425 hint425 rfl
      simpa [CNF.Clause.eval, hint425, v11880] using hc
    have v10513 : a 10512 = false := by
      have hc := clause_at a localFormula he 426 hint426 rfl
      simpa [CNF.Clause.eval, hint426, v5622] using hc
    have v6219 : a 6218 = false := by
      have hc := clause_at a localFormula he 427 hint427 rfl
      simpa [CNF.Clause.eval, hint427, v5622] using hc
    have v7533 : a 7532 = false := by
      have hc := clause_at a localFormula he 428 hint428 rfl
      simpa [CNF.Clause.eval, hint428, v5622] using hc
    have v7761 : a 7760 = false := by
      have hc := clause_at a localFormula he 429 hint429 rfl
      simpa [CNF.Clause.eval, hint429, v5622] using hc
    have v11629 : a 11628 = false := by
      have hc := clause_at a localFormula he 430 hint430 rfl
      simpa [CNF.Clause.eval, hint430, v5622] using hc
    have v11631 : a 11630 = false := by
      have hc := clause_at a localFormula he 431 hint431 rfl
      simpa [CNF.Clause.eval, hint431, v5622] using hc
    have v11632 : a 11631 = false := by
      have hc := clause_at a localFormula he 432 hint432 rfl
      simpa [CNF.Clause.eval, hint432, v5622] using hc
    have v11633 : a 11632 = false := by
      have hc := clause_at a localFormula he 433 hint433 rfl
      simpa [CNF.Clause.eval, hint433, v5622] using hc
    have v11634 : a 11633 = false := by
      have hc := clause_at a localFormula he 434 hint434 rfl
      simpa [CNF.Clause.eval, hint434, v5622] using hc
    have v11635 : a 11634 = false := by
      have hc := clause_at a localFormula he 435 hint435 rfl
      simpa [CNF.Clause.eval, hint435, v5622] using hc
    have v11636 : a 11635 = false := by
      have hc := clause_at a localFormula he 436 hint436 rfl
      simpa [CNF.Clause.eval, hint436, v5622] using hc
    have v11637 : a 11636 = false := by
      have hc := clause_at a localFormula he 437 hint437 rfl
      simpa [CNF.Clause.eval, hint437, v5622] using hc
    have v11638 : a 11637 = false := by
      have hc := clause_at a localFormula he 438 hint438 rfl
      simpa [CNF.Clause.eval, hint438, v5622] using hc
    have v11640 : a 11639 = false := by
      have hc := clause_at a localFormula he 439 hint439 rfl
      simpa [CNF.Clause.eval, hint439, v5622] using hc
    have v11641 : a 11640 = false := by
      have hc := clause_at a localFormula he 440 hint440 rfl
      simpa [CNF.Clause.eval, hint440, v5622] using hc
    have v11642 : a 11641 = false := by
      have hc := clause_at a localFormula he 441 hint441 rfl
      simpa [CNF.Clause.eval, hint441, v5622] using hc
    have v11643 : a 11642 = false := by
      have hc := clause_at a localFormula he 442 hint442 rfl
      simpa [CNF.Clause.eval, hint442, v5622] using hc
    have v11644 : a 11643 = false := by
      have hc := clause_at a localFormula he 443 hint443 rfl
      simpa [CNF.Clause.eval, hint443, v5622] using hc
    have v11646 : a 11645 = false := by
      have hc := clause_at a localFormula he 444 hint444 rfl
      simpa [CNF.Clause.eval, hint444, v5622] using hc
    have v11647 : a 11646 = false := by
      have hc := clause_at a localFormula he 445 hint445 rfl
      simpa [CNF.Clause.eval, hint445, v5622] using hc
    have v10525 : a 10524 = false := by
      have hc := clause_at a localFormula he 446 hint446 rfl
      simpa [CNF.Clause.eval, hint446, v5622] using hc
    have v10522 : a 10521 = false := by
      have hc := clause_at a localFormula he 447 hint447 rfl
      simpa [CNF.Clause.eval, hint447, v5622] using hc
    have v11639 : a 11638 = false := by
      have hc := clause_at a localFormula he 448 hint448 rfl
      simpa [CNF.Clause.eval, hint448, v5622, v5818] using hc
    have v11650 : a 11649 = false := by
      have hc := clause_at a localFormula he 449 hint449 rfl
      simpa [CNF.Clause.eval, hint449, v5622, v5829] using hc
    have v11630 : a 11629 = false := by
      have hc := clause_at a localFormula he 450 hint450 rfl
      simpa [CNF.Clause.eval, hint450, v5622, v5809] using hc
    have v4864 : a 4863 = true := by
      have hc := clause_at a localFormula he 451 hint451 rfl
      simpa [CNF.Clause.eval, hint451, v38, v49, v881, v3198, v4034, v4866, v5040, v5143, v5441, v5462, v5622, v7845, v8427, v10836, v11393, v11400, v11639, v11648, v11682] using hc
    have v11718 : a 11717 = true := by
      have hc := clause_at a localFormula he 452 hint452 rfl
      simpa [CNF.Clause.eval, hint452, v10450, v2903] using hc
    have v3410 : a 3409 = false := by
      have hc := clause_at a localFormula he 453 hint453 rfl
      simpa [CNF.Clause.eval, hint453, v6219] using hc
    have v3835 : a 3834 = false := by
      have hc := clause_at a localFormula he 454 hint454 rfl
      simpa [CNF.Clause.eval, hint454, v5178, v7533] using hc
    have v1936 : a 1935 = false := by
      have hc := clause_at a localFormula he 455 hint455 rfl
      simpa [CNF.Clause.eval, hint455, v7761] using hc
    have v11994 : a 11993 = false := by
      have hc := clause_at a localFormula he 456 hint456 rfl
      simpa [CNF.Clause.eval, hint456, v11641] using hc
    have v3367 : a 3366 = false := by
      have hc := clause_at a localFormula he 457 hint457 rfl
      simpa [CNF.Clause.eval, hint457, v4864] using hc
    have v8385 : a 8384 = false := by
      have hc := clause_at a localFormula he 458 hint458 rfl
      simpa [CNF.Clause.eval, hint458, v4864] using hc
    have v6060 : a 6059 = false := by
      have hc := clause_at a localFormula he 459 hint459 rfl
      simpa [CNF.Clause.eval, hint459, v4864] using hc
    have v6153 : a 6152 = false := by
      have hc := clause_at a localFormula he 460 hint460 rfl
      simpa [CNF.Clause.eval, hint460, v4864] using hc
    have v6262 : a 6261 = false := by
      have hc := clause_at a localFormula he 461 hint461 rfl
      simpa [CNF.Clause.eval, hint461, v4864] using hc
    have v10550 : a 10549 = false := by
      have hc := clause_at a localFormula he 462 hint462 rfl
      simpa [CNF.Clause.eval, hint462, v4804, v4864, v10233] using hc
    have v10531 : a 10530 = false := by
      have hc := clause_at a localFormula he 463 hint463 rfl
      simpa [CNF.Clause.eval, hint463, v4864, v11737] using hc
    have v10535 : a 10534 = false := by
      have hc := clause_at a localFormula he 464 hint464 rfl
      simpa [CNF.Clause.eval, hint464, v4864, v11752] using hc
    have v10533 : a 10532 = false := by
      have hc := clause_at a localFormula he 465 hint465 rfl
      simpa [CNF.Clause.eval, hint465, v4864, v11744] using hc
    have v10538 : a 10537 = false := by
      have hc := clause_at a localFormula he 466 hint466 rfl
      simpa [CNF.Clause.eval, hint466, v4864, v11760] using hc
    have v10547 : a 10546 = false := by
      have hc := clause_at a localFormula he 467 hint467 rfl
      simpa [CNF.Clause.eval, hint467, v4864, v11788] using hc
    have v10541 : a 10540 = false := by
      have hc := clause_at a localFormula he 468 hint468 rfl
      simpa [CNF.Clause.eval, hint468, v4864, v11768] using hc
    have v10540 : a 10539 = false := by
      have hc := clause_at a localFormula he 469 hint469 rfl
      simpa [CNF.Clause.eval, hint469, v4864, v11764] using hc
    have v11782 : a 11781 = false := by
      have hc := clause_at a localFormula he 470 hint470 rfl
      simpa [CNF.Clause.eval, hint470, v3815, v3823, v3825, v3828, v3829, v3831, v3834, v3835, v11581] using hc
    have v11783 : a 11782 = false := by
      have hc := clause_at a localFormula he 471 hint471 rfl
      simpa [CNF.Clause.eval, hint471, v3815, v3823, v3825, v3828, v3829, v3831, v3834, v3835, v11604] using hc
    have v11756 : a 11755 = false := by
      have hc := clause_at a localFormula he 472 hint472 rfl
      simpa [CNF.Clause.eval, hint472, v1916, v1936, v11581] using hc
    have v11607 : a 11606 = false := by
      have hc := clause_at a localFormula he 473 hint473 rfl
      simpa [CNF.Clause.eval, hint473, v11581, v11994, v12021] using hc
    have v11776 : a 11775 = false := by
      have hc := clause_at a localFormula he 474 hint474 rfl
      simpa [CNF.Clause.eval, hint474, v3349, v3358, v3366, v3367] using hc
    have v10867 : a 10866 = false := by
      have hc := clause_at a localFormula he 475 hint475 rfl
      simpa [CNF.Clause.eval, hint475, v3349, v3357, v3358, v3366, v3367, v10393, v10395, v10401] using hc
    have v66 : a 65 = false := by
      have hc := clause_at a localFormula he 476 hint476 rfl
      simpa [CNF.Clause.eval, hint476, v8385] using hc
    have v3169 : a 3168 = false := by
      have hc := clause_at a localFormula he 477 hint477 rfl
      simpa [CNF.Clause.eval, hint477, v6060] using hc
    have v3389 : a 3388 = false := by
      have hc := clause_at a localFormula he 478 hint478 rfl
      simpa [CNF.Clause.eval, hint478, v6153] using hc
    have v3433 : a 3432 = false := by
      have hc := clause_at a localFormula he 479 hint479 rfl
      simpa [CNF.Clause.eval, hint479, v6262] using hc
    have v1805 : a 1804 = false := by
      have hc := clause_at a localFormula he 480 hint480 rfl
      simpa [CNF.Clause.eval, hint480, v10891, v10550] using hc
    have v1786 : a 1785 = false := by
      have hc := clause_at a localFormula he 481 hint481 rfl
      simpa [CNF.Clause.eval, hint481, v10891, v10531] using hc
    have v1790 : a 1789 = false := by
      have hc := clause_at a localFormula he 482 hint482 rfl
      simpa [CNF.Clause.eval, hint482, v10891, v10535] using hc
    have v1788 : a 1787 = false := by
      have hc := clause_at a localFormula he 483 hint483 rfl
      simpa [CNF.Clause.eval, hint483, v10891, v10533] using hc
    have v1793 : a 1792 = false := by
      have hc := clause_at a localFormula he 484 hint484 rfl
      simpa [CNF.Clause.eval, hint484, v10891, v10538] using hc
    have v1802 : a 1801 = false := by
      have hc := clause_at a localFormula he 485 hint485 rfl
      simpa [CNF.Clause.eval, hint485, v10891, v10547] using hc
    have v1796 : a 1795 = false := by
      have hc := clause_at a localFormula he 486 hint486 rfl
      simpa [CNF.Clause.eval, hint486, v10891, v10541] using hc
    have v1795 : a 1794 = false := by
      have hc := clause_at a localFormula he 487 hint487 rfl
      simpa [CNF.Clause.eval, hint487, v10891, v10540] using hc
    have v10546 : a 10545 = false := by
      have hc := clause_at a localFormula he 488 hint488 rfl
      simpa [CNF.Clause.eval, hint488, v4864, v11782] using hc
    have v10423 : a 10422 = false := by
      have hc := clause_at a localFormula he 489 hint489 rfl
      simpa [CNF.Clause.eval, hint489, v11783] using hc
    have v10536 : a 10535 = false := by
      have hc := clause_at a localFormula he 490 hint490 rfl
      simpa [CNF.Clause.eval, hint490, v4864, v11756] using hc
    have v3771 : a 3770 = false := by
      have hc := clause_at a localFormula he 491 hint491 rfl
      simpa [CNF.Clause.eval, hint491, v11718, v11607] using hc
    have v11894 : a 11893 = false := by
      have hc := clause_at a localFormula he 492 hint492 rfl
      simpa [CNF.Clause.eval, hint492, v4253, v11607, v11627, v11628] using hc
    have v10544 : a 10543 = false := by
      have hc := clause_at a localFormula he 493 hint493 rfl
      simpa [CNF.Clause.eval, hint493, v4864, v11776] using hc
    have v3240 : a 3239 = false := by
      have hc := clause_at a localFormula he 494 hint494 rfl
      simpa [CNF.Clause.eval, hint494, v10315, v10867] using hc
    have v4814 : a 4813 = false := by
      have hc := clause_at a localFormula he 495 hint495 rfl
      simpa [CNF.Clause.eval, hint495, v49, v56, v65, v66, v2903, v3151, v3159, v3168, v3371, v3379, v3385, v3388, v3458, v4034, v11365, v11393, v11395, v11400] using hc
    have v11348 : a 11347 = false := by
      have hc := clause_at a localFormula he 496 hint496 rfl
      simpa [CNF.Clause.eval, hint496, v881, v3159, v3160, v3168, v3169, v10232, v10345, v11393, v11400] using hc
    have v10904 : a 10903 = false := by
      have hc := clause_at a localFormula he 497 hint497 rfl
      simpa [CNF.Clause.eval, hint497, v3415, v3419, v3423, v3424, v3429, v3432, v3433, v10531, v10533, v10535, v10544, v10547] using hc
    have v1801 : a 1800 = false := by
      have hc := clause_at a localFormula he 498 hint498 rfl
      simpa [CNF.Clause.eval, hint498, v10891, v10546] using hc
    have v1791 : a 1790 = false := by
      have hc := clause_at a localFormula he 499 hint499 rfl
      simpa [CNF.Clause.eval, hint499, v10891, v10536] using hc
    have v3790 : a 3789 = true := by
      have hc := clause_at a localFormula he 500 hint500 rfl
      simpa [CNF.Clause.eval, hint500, v3771, v3791, v3792] using hc
    have v1799 : a 1798 = false := by
      have hc := clause_at a localFormula he 501 hint501 rfl
      simpa [CNF.Clause.eval, hint501, v10891, v10544] using hc
    have v10871 : a 10870 = false := by
      have hc := clause_at a localFormula he 502 hint502 rfl
      simpa [CNF.Clause.eval, hint502, v3349, v3357, v3358, v3366, v3367, v10533, v10535, v10544, v10547] using hc
    have v10877 : a 10876 = false := by
      have hc := clause_at a localFormula he 503 hint503 rfl
      simpa [CNF.Clause.eval, hint503, v3401, v3402, v3407, v3410, v10531, v10533, v10535, v10544, v10547, v10550] using hc
    have v10482 : a 10481 = false := by
      have hc := clause_at a localFormula he 504 hint504 rfl
      simpa [CNF.Clause.eval, hint504, v3371, v3379, v3380, v3385, v3388, v3389, v3458, v11348, v11393, v11399, v11400] using hc
    have v10322 : a 10321 = false := by
      have hc := clause_at a localFormula he 505 hint505 rfl
      simpa [CNF.Clause.eval, hint505, v4034, v10904] using hc
    have v11626 : a 11625 = true := by
      have hc := clause_at a localFormula he 506 hint506 rfl
      simpa [CNF.Clause.eval, hint506, v11718, v3790] using hc
    have v10430 : a 10429 = false := by
      have hc := clause_at a localFormula he 507 hint507 rfl
      simpa [CNF.Clause.eval, hint507, v1784, v1786, v1788, v1790, v1791, v1793, v1795, v1796, v1799, v1801, v1802, v1804, v1805, v11705, v11706, v11708] using hc
    have v3257 : a 3256 = false := by
      have hc := clause_at a localFormula he 508 hint508 rfl
      simpa [CNF.Clause.eval, hint508, v10315, v10871] using hc
    have v3279 : a 3278 = false := by
      have hc := clause_at a localFormula he 509 hint509 rfl
      simpa [CNF.Clause.eval, hint509, v10315, v10877] using hc
    have v60 : a 59 = false := by
      have hc := clause_at a localFormula he 510 hint510 rfl
      simpa [CNF.Clause.eval, hint510, v10482] using hc
    have v3251 : a 3250 = false := by
      have hc := clause_at a localFormula he 511 hint511 rfl
      simpa [CNF.Clause.eval, hint511, v10848, v10322] using hc
    have v4319 : a 4318 = false := by
      have hc := clause_at a localFormula he 512 hint512 rfl
      simpa [CNF.Clause.eval, hint512, v11626, v11894] using hc
    have v12031 : a 12030 = false := by
      have hc := clause_at a localFormula he 513 hint513 rfl
      simpa [CNF.Clause.eval, hint513, v3261, v3269, v3278, v3279, v10684, v10686, v10687] using hc
    have v63 : a 62 = true := by
      have hc := clause_at a localFormula he 514 hint514 rfl
      simpa [CNF.Clause.eval, hint514, v48, v49, v56, v57, v60, v65, v66] using hc
    have v1785 : a 1784 = false := by
      have hc := clause_at a localFormula he 515 hint515 rfl
      simpa [CNF.Clause.eval, hint515, v12031] using hc
    have v8382 : a 8381 = true := by
      have hc := clause_at a localFormula he 516 hint516 rfl
      simpa [CNF.Clause.eval, hint516, v63] using hc
    have v10556 : a 10555 = true := by
      have hc := clause_at a localFormula he 517 hint517 rfl
      simpa [CNF.Clause.eval, hint517, v63] using hc
    have v4157 : a 4156 = false := by
      have hc := clause_at a localFormula he 518 hint518 rfl
      simpa [CNF.Clause.eval, hint518, v8382, v8416] using hc
    have v10321 : a 10320 = true := by
      have hc := clause_at a localFormula he 519 hint519 rfl
      simpa [CNF.Clause.eval, hint519, v10556] using hc
    have v10899 : a 10898 = true := by
      have hc := clause_at a localFormula he 520 hint520 rfl
      simpa [CNF.Clause.eval, hint520, v10321, v4034] using hc
    have v10548 : a 10547 = true := by
      have hc := clause_at a localFormula he 521 hint521 rfl
      simpa [CNF.Clause.eval, hint521, v10899, v2903] using hc
    have v867 : a 866 = false := by
      have hc := clause_at a localFormula he 522 hint522 rfl
      simpa [CNF.Clause.eval, hint522, v38, v881, v1785, v1791, v1801, v1804, v2851, v3181, v3210, v4034, v4166, v4319, v4864, v5020, v5040, v10217, v10393, v10395, v10401, v10423, v10445, v10495, v10513, v10522, v10525, v10548, v10862, v11604, v11705, v11752] using hc
    have v10908 : a 10907 = false := by
      have hc := clause_at a localFormula he 523 hint523 rfl
      simpa [CNF.Clause.eval, hint523, v867, v3349, v4157, v4166, v4864, v5040, v10212, v10217, v10540, v11581, v11752] using hc
    have v10323 : a 10322 = false := by
      have hc := clause_at a localFormula he 524 hint524 rfl
      simpa [CNF.Clause.eval, hint524, v4034, v10908] using hc
    have v3254 : a 3253 = false := by
      have hc := clause_at a localFormula he 525 hint525 rfl
      simpa [CNF.Clause.eval, hint525, v10848, v10323] using hc
    have v3242 : a 3241 = true := by
      have hc := clause_at a localFormula he 526 hint526 rfl
      simpa [CNF.Clause.eval, hint526, v3251, v3239, v3240, v3247, v3248, v3254, v3256, v3257] using hc
    have v3361 : a 3360 = false := by
      have hc := clause_at a localFormula he 527 hint527 rfl
      simpa [CNF.Clause.eval, hint527, v3239, v3240, v3247, v3248, v3251, v3254, v3256, v10315, v10430, v10544] using hc
    have v10868 : a 10867 = true := by
      have hc := clause_at a localFormula he 528 hint528 rfl
      simpa [CNF.Clause.eval, hint528, v10315, v3242] using hc
    have v12035 : a 12034 = false := by
      have hc := clause_at a localFormula he 529 hint529 rfl
      simpa [CNF.Clause.eval, hint529, v3242, v12025] using hc
    have v1787 : a 1786 = false := by
      have hc := clause_at a localFormula he 530 hint530 rfl
      simpa [CNF.Clause.eval, hint530, v38, v3240, v3251, v3254, v3349, v3361, v3367, v5040, v10547, v10868, v11694, v11697, v11720] using hc
    have v1789 : a 1788 = true := by
      have hc := clause_at a localFormula he 531 hint531 rfl
      simpa [CNF.Clause.eval, hint531, v1788, v1784, v1785, v1786, v1787, v1790, v1791, v1793, v1795, v1796, v1799, v1801, v1802, v1804, v1805] using hc
    have v10534 : a 10533 = true := by
      have hc := clause_at a localFormula he 532 hint532 rfl
      simpa [CNF.Clause.eval, hint532, v10891, v1789] using hc
    have v12033 : a 12032 = true := by
      have hc := clause_at a localFormula he 533 hint533 rfl
      simpa [CNF.Clause.eval, hint533, v1789] using hc
    have v11748 : a 11747 = true := by
      have hc := clause_at a localFormula he 534 hint534 rfl
      simpa [CNF.Clause.eval, hint534, v10534, v4864] using hc
    have v1453 : a 1452 = false := by
      have hc := clause_at a localFormula he 535 hint535 rfl
      simpa [CNF.Clause.eval, hint535, v11748, v11581] using hc
    have v1450 : a 1449 = false := by
      have hc := clause_at a localFormula he 536 hint536 rfl
      simpa [CNF.Clause.eval, hint536, v11748] using hc
    have v1447 : a 1446 = false := by
      have hc := clause_at a localFormula he 537 hint537 rfl
      simpa [CNF.Clause.eval, hint537, v11748] using hc
    have v1446 : a 1445 = false := by
      have hc := clause_at a localFormula he 538 hint538 rfl
      simpa [CNF.Clause.eval, hint538, v11748] using hc
    have v1445 : a 1444 = false := by
      have hc := clause_at a localFormula he 539 hint539 rfl
      simpa [CNF.Clause.eval, hint539, v11748] using hc
    have v1444 : a 1443 = false := by
      have hc := clause_at a localFormula he 540 hint540 rfl
      simpa [CNF.Clause.eval, hint540, v11748] using hc
    have v1443 : a 1442 = false := by
      have hc := clause_at a localFormula he 541 hint541 rfl
      simpa [CNF.Clause.eval, hint541, v11748] using hc
    have v1441 : a 1440 = false := by
      have hc := clause_at a localFormula he 542 hint542 rfl
      simpa [CNF.Clause.eval, hint542, v11748] using hc
    have v1440 : a 1439 = false := by
      have hc := clause_at a localFormula he 543 hint543 rfl
      simpa [CNF.Clause.eval, hint543, v11748] using hc
    have v1438 : a 1437 = false := by
      have hc := clause_at a localFormula he 544 hint544 rfl
      simpa [CNF.Clause.eval, hint544, v11748] using hc
    have v1437 : a 1436 = false := by
      have hc := clause_at a localFormula he 545 hint545 rfl
      simpa [CNF.Clause.eval, hint545, v11748] using hc
    have v1436 : a 1435 = false := by
      have hc := clause_at a localFormula he 546 hint546 rfl
      simpa [CNF.Clause.eval, hint546, v11748] using hc
    have v1435 : a 1434 = false := by
      have hc := clause_at a localFormula he 547 hint547 rfl
      simpa [CNF.Clause.eval, hint547, v11748] using hc
    have v1448 : a 1447 = true := by
      have hc := clause_at a localFormula he 548 hint548 rfl
      simpa [CNF.Clause.eval, hint548, v1432, v1433, v1434, v1435, v1436, v1437, v1438, v1439, v1440, v1441, v1442, v1443, v1444, v1445, v1446, v1447, v1449, v1450, v1451, v1452, v1453] using hc
    have v10714 : a 10713 = false := by
      have hc := clause_at a localFormula he 549 hint549 rfl
      simpa [CNF.Clause.eval, hint549, v1448, v12035] using hc
    have v10228 : a 10227 = true := by
      have hc := clause_at a localFormula he 550 hint550 rfl
      simpa [CNF.Clause.eval, hint550, v10217, v1448] using hc
    have v3273 : a 3272 = false := by
      have hc := clause_at a localFormula he 551 hint551 rfl
      simpa [CNF.Clause.eval, hint551, v12033, v10714] using hc
    have v3564 : a 3563 = false := by
      have hc := clause_at a localFormula he 552 hint552 rfl
      simpa [CNF.Clause.eval, hint552, v10228, v10232] using hc
    have v3614 : a 3613 = false := by
      have hc := clause_at a localFormula he 553 hint553 rfl
      simpa [CNF.Clause.eval, hint553, v10228, v10232] using hc
    have v3611 : a 3610 = false := by
      have hc := clause_at a localFormula he 554 hint554 rfl
      simpa [CNF.Clause.eval, hint554, v10228] using hc
    have v3601 : a 3600 = false := by
      have hc := clause_at a localFormula he 555 hint555 rfl
      simpa [CNF.Clause.eval, hint555, v10228] using hc
    have v3596 : a 3595 = false := by
      have hc := clause_at a localFormula he 556 hint556 rfl
      simpa [CNF.Clause.eval, hint556, v10228] using hc
    have v3595 : a 3594 = false := by
      have hc := clause_at a localFormula he 557 hint557 rfl
      simpa [CNF.Clause.eval, hint557, v10228] using hc
    have v11687 : a 11686 = false := by
      have hc := clause_at a localFormula he 558 hint558 rfl
      simpa [CNF.Clause.eval, hint558, v3544, v3554, v3563, v3564, v10228, v11504, v11505, v11506, v11507, v11509, v11510, v11511, v11512, v11513, v11514, v11515, v11516, v11518, v11520] using hc
    have v10402 : a 10401 = false := by
      have hc := clause_at a localFormula he 559 hint559 rfl
      simpa [CNF.Clause.eval, hint559, v11687] using hc
    have v10872 : a 10871 = false := by
      have hc := clause_at a localFormula he 560 hint560 rfl
      simpa [CNF.Clause.eval, hint560, v2636, v10402] using hc
    have v3262 : a 3261 = false := by
      have hc := clause_at a localFormula he 561 hint561 rfl
      simpa [CNF.Clause.eval, hint561, v10314, v10872] using hc
    have v10715 : a 10714 = false := by
      have hc := clause_at a localFormula he 562 hint562 rfl
      simpa [CNF.Clause.eval, hint562, v1448, v12037] using hc
    have v3276 : a 3275 = false := by
      have hc := clause_at a localFormula he 563 hint563 rfl
      simpa [CNF.Clause.eval, hint563, v12033, v10715] using hc
    have v3264 : a 3263 = true := by
      have hc := clause_at a localFormula he 564 hint564 rfl
      simpa [CNF.Clause.eval, hint564, v3276, v3261, v3262, v3269, v3273, v3278, v3279] using hc
    have v10873 : a 10872 = true := by
      have hc := clause_at a localFormula he 565 hint565 rfl
      simpa [CNF.Clause.eval, hint565, v10314, v3264] using hc
    have v10431 : a 10430 = true := by
      have hc := clause_at a localFormula he 566 hint566 rfl
      simpa [CNF.Clause.eval, hint566, v10873, v2636] using hc
    have v11716 : a 11715 = true := by
      have hc := clause_at a localFormula he 567 hint567 rfl
      simpa [CNF.Clause.eval, hint567, v10431, v1789] using hc
    have v3612 : a 3611 = false := by
      have hc := clause_at a localFormula he 568 hint568 rfl
      simpa [CNF.Clause.eval, hint568, v11716, v11534] using hc
    have v3609 : a 3608 = false := by
      have hc := clause_at a localFormula he 569 hint569 rfl
      simpa [CNF.Clause.eval, hint569, v11716, v11533] using hc
    have v3606 : a 3605 = false := by
      have hc := clause_at a localFormula he 570 hint570 rfl
      simpa [CNF.Clause.eval, hint570, v11716, v11532] using hc
    have v3597 : a 3596 = false := by
      have hc := clause_at a localFormula he 571 hint571 rfl
      simpa [CNF.Clause.eval, hint571, v11716, v11526] using hc
    have v3598 : a 3597 = false := by
      have hc := clause_at a localFormula he 572 hint572 rfl
      simpa [CNF.Clause.eval, hint572, v11716, v11527] using hc
    have v3605 : a 3604 = false := by
      have hc := clause_at a localFormula he 573 hint573 rfl
      simpa [CNF.Clause.eval, hint573, v11716, v11531] using hc
    have v3600 : a 3599 = false := by
      have hc := clause_at a localFormula he 574 hint574 rfl
      simpa [CNF.Clause.eval, hint574, v11716, v11529] using hc
    have v3603 : a 3602 = false := by
      have hc := clause_at a localFormula he 575 hint575 rfl
      simpa [CNF.Clause.eval, hint575, v11716, v11530] using hc
    have v5824 : a 5823 = false := by
      have hc := clause_at a localFormula he 576 hint576 rfl
      simpa [CNF.Clause.eval, hint576, v10228] using hc
    have v11645 : a 11644 = false := by
      have hc := clause_at a localFormula he 577 hint577 rfl
      simpa [CNF.Clause.eval, hint577, v5622, v5824] using hc
    have v11366 : a 11365 = false := by
      have hc := clause_at a localFormula he 578 hint578 rfl
      simpa [CNF.Clause.eval, hint578, v4276, v11629, v11630, v11631, v11632, v11633, v11634, v11635, v11636, v11637, v11638, v11639, v11640, v11641, v11642, v11643, v11644, v11645, v11646, v11647, v11648, v11650] using hc
    have v11925 : a 11924 = false := by
      have hc := clause_at a localFormula he 579 hint579 rfl
      simpa [CNF.Clause.eval, hint579, v1320, v11629, v11630, v11631, v11632, v11633, v11634, v11635, v11636, v11637, v11638, v11639, v11640, v11641, v11642, v11643, v11644, v11645, v11646, v11647, v11650] using hc
    have v4826 : a 4825 = false := by
      have hc := clause_at a localFormula he 580 hint580 rfl
      simpa [CNF.Clause.eval, hint580, v10548, v11366] using hc
    have v12017 : a 12016 = false := by
      have hc := clause_at a localFormula he 581 hint581 rfl
      simpa [CNF.Clause.eval, hint581, v4825, v4814, v4826, v5041, v5181, v11604] using hc
    have v11536 : a 11535 = false := by
      have hc := clause_at a localFormula he 582 hint582 rfl
      simpa [CNF.Clause.eval, hint582, v12017] using hc
    have v3615 : a 3614 = false := by
      have hc := clause_at a localFormula he 583 hint583 rfl
      simpa [CNF.Clause.eval, hint583, v11716, v11536] using hc
    have v3599 : a 3598 = true := by
      have hc := clause_at a localFormula he 584 hint584 rfl
      simpa [CNF.Clause.eval, hint584, v3594, v3595, v3596, v3597, v3598, v3600, v3601, v3602, v3603, v3604, v3605, v3606, v3607, v3608, v3609, v3610, v3611, v3612, v3613, v3614, v3615] using hc
    have v11528 : a 11527 = true := by
      have hc := clause_at a localFormula he 585 hint585 rfl
      simpa [CNF.Clause.eval, hint585, v11716, v3599] using hc
    have v1474 : a 1473 = false := by
      have hc := clause_at a localFormula he 586 hint586 rfl
      simpa [CNF.Clause.eval, hint586, v11528, v11925] using hc
    have v12006 : a 12005 = true := by
      have hc := clause_at a localFormula he 587 hint587 rfl
      simpa [CNF.Clause.eval, hint587, v11528] using hc
    have v1470 : a 1469 = false := by
      have hc := clause_at a localFormula he 588 hint588 rfl
      simpa [CNF.Clause.eval, hint588, v12006] using hc
    have v1467 : a 1466 = false := by
      have hc := clause_at a localFormula he 589 hint589 rfl
      simpa [CNF.Clause.eval, hint589, v12006] using hc
    have v1464 : a 1463 = false := by
      have hc := clause_at a localFormula he 590 hint590 rfl
      simpa [CNF.Clause.eval, hint590, v12006, v11593] using hc
    have v1462 : a 1461 = true := by
      have hc := clause_at a localFormula he 591 hint591 rfl
      simpa [CNF.Clause.eval, hint591, v12006, v1464, v1467, v1470, v1474, v11604] using hc
    have v11922 : a 11921 = true := by
      have hc := clause_at a localFormula he 592 hint592 rfl
      simpa [CNF.Clause.eval, hint592, v11528, v1462] using hc
    have v1316 : a 1315 = true := by
      have hc := clause_at a localFormula he 593 hint593 rfl
      simpa [CNF.Clause.eval, hint593, v11922, v1320, v10217, v11558] using hc
    have hc := clause_at a localFormula he 594 hint594 rfl
    simp [CNF.Clause.eval, hint594, v11922, v1316, v11553] at hc

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct
