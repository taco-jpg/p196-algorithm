import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

/-! Exact local consequence for original saved action 20024.
The original ordered hints, literal signs, and numeric variables are unchanged.
This asserts a local implication, not entailment from the initial compactCore. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20024Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedId : Nat := 20024
def savedHintIds : List Nat := [272, 9582, 9591, 10606, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 20, 1, 10644, 10645, 15644]
def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(4950, true)]
def hint003 : CNF.Clause Nat := [(10233, true)]
def hint004 : CNF.Clause Nat := [(5041, false), (5047, false)]
def hint005 : CNF.Clause Nat := [(5042, false), (5047, false)]
def hint006 : CNF.Clause Nat := [(5043, false), (5047, false)]
def hint007 : CNF.Clause Nat := [(5044, false), (5047, false)]
def hint008 : CNF.Clause Nat := [(5045, false), (5047, false)]
def hint009 : CNF.Clause Nat := [(5046, false), (5047, false)]
def hint010 : CNF.Clause Nat := [(5047, false), (5048, false)]
def hint011 : CNF.Clause Nat := [(5047, false), (5049, false)]
def hint012 : CNF.Clause Nat := [(5047, false), (5050, false)]
def hint013 : CNF.Clause Nat := [(5047, false), (5051, false)]
def hint014 : CNF.Clause Nat := [(5047, false), (5052, false)]
def hint015 : CNF.Clause Nat := [(5047, false), (5053, false)]
def hint016 : CNF.Clause Nat := [(5047, false), (5054, false)]
def hint017 : CNF.Clause Nat := [(5047, false), (5055, false)]
def hint018 : CNF.Clause Nat := [(5047, false), (5056, false)]
def hint019 : CNF.Clause Nat := [(5047, false), (5057, false)]
def hint020 : CNF.Clause Nat := [(5047, false), (5058, false)]
def hint021 : CNF.Clause Nat := [(5047, false), (5059, false)]
def hint022 : CNF.Clause Nat := [(5047, false), (5060, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (5061, false)]
def hint024 : CNF.Clause Nat := [(5047, false), (5062, false)]
def hint025 : CNF.Clause Nat := [(4935, false), (4950, false)]
def hint026 : CNF.Clause Nat := [(4936, false), (4950, false)]
def hint027 : CNF.Clause Nat := [(4937, false), (4950, false)]
def hint028 : CNF.Clause Nat := [(4938, false), (4950, false)]
def hint029 : CNF.Clause Nat := [(4939, false), (4950, false)]
def hint030 : CNF.Clause Nat := [(4940, false), (4950, false)]
def hint031 : CNF.Clause Nat := [(4941, false), (4950, false)]
def hint032 : CNF.Clause Nat := [(4942, false), (4950, false)]
def hint033 : CNF.Clause Nat := [(4943, false), (4950, false)]
def hint034 : CNF.Clause Nat := [(4944, false), (4950, false)]
def hint035 : CNF.Clause Nat := [(4945, false), (4950, false)]
def hint036 : CNF.Clause Nat := [(4946, false), (4950, false)]
def hint037 : CNF.Clause Nat := [(4947, false), (4950, false)]
def hint038 : CNF.Clause Nat := [(4948, false), (4950, false)]
def hint039 : CNF.Clause Nat := [(4949, false), (4950, false)]
def hint040 : CNF.Clause Nat := [(4950, false), (4951, false)]
def hint041 : CNF.Clause Nat := [(4950, false), (4952, false)]
def hint042 : CNF.Clause Nat := [(4950, false), (4953, false)]
def hint043 : CNF.Clause Nat := [(4950, false), (4954, false)]
def hint044 : CNF.Clause Nat := [(4950, false), (4955, false)]
def hint045 : CNF.Clause Nat := [(4950, false), (4956, false)]
def hint046 : CNF.Clause Nat := [(4893, false), (198, false), (5041, true)]
def hint047 : CNF.Clause Nat := [(4893, false), (199, false), (5042, true)]
def hint048 : CNF.Clause Nat := [(4893, false), (200, false), (5043, true)]
def hint049 : CNF.Clause Nat := [(4893, false), (201, false), (5044, true)]
def hint050 : CNF.Clause Nat := [(4893, false), (202, false), (5045, true)]
def hint051 : CNF.Clause Nat := [(4893, false), (203, false), (5046, true)]
def hint052 : CNF.Clause Nat := [(4893, false), (205, false), (5048, true)]
def hint053 : CNF.Clause Nat := [(4893, false), (206, false), (5049, true)]
def hint054 : CNF.Clause Nat := [(4893, false), (207, false), (5050, true)]
def hint055 : CNF.Clause Nat := [(4893, false), (208, false), (5051, true)]
def hint056 : CNF.Clause Nat := [(4893, false), (209, false), (5052, true)]
def hint057 : CNF.Clause Nat := [(4893, false), (210, false), (5053, true)]
def hint058 : CNF.Clause Nat := [(4893, false), (211, false), (5054, true)]
def hint059 : CNF.Clause Nat := [(4893, false), (212, false), (5055, true)]
def hint060 : CNF.Clause Nat := [(4893, false), (213, false), (5056, true)]
def hint061 : CNF.Clause Nat := [(4893, false), (214, false), (5057, true)]
def hint062 : CNF.Clause Nat := [(4893, false), (215, false), (5058, true)]
def hint063 : CNF.Clause Nat := [(4893, false), (216, false), (5059, true)]
def hint064 : CNF.Clause Nat := [(4893, false), (217, false), (5060, true)]
def hint065 : CNF.Clause Nat := [(4893, false), (218, false), (5061, true)]
def hint066 : CNF.Clause Nat := [(4893, false), (219, false), (5062, true)]
def hint067 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]
def hint068 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]
def hint069 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]
def hint070 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]
def hint071 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]
def hint072 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]
def hint073 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]
def hint074 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]
def hint075 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]
def hint076 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]
def hint077 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]
def hint078 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]
def hint079 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]
def hint080 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]
def hint081 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]
def hint082 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]
def hint083 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]
def hint084 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]
def hint085 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]
def hint086 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]
def hint087 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]
def hint088 : CNF.Clause Nat := [(198, true), (199, true), (200, true), (201, true), (202, true), (203, true), (204, true), (205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true)]
def hint089 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]
def hint090 : CNF.Clause Nat := [(10233, false), (204, false), (10561, true)]
def hint091 : CNF.Clause Nat := [(10561, false), (15, false), (10562, true)]
def hint092 : CNF.Clause Nat := [(10562, false), (1696, false), (11874, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092]
def savedLearned : CNF.Clause Nat := [(1696, false), (11874, true)]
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
    have v1697 : a 1696 = true := by
      have hc := clause_at a localFormula he 93 [(1696, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11875 : a 11874 = false := by
      have hc := clause_at a localFormula he 94 [(11874, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v4894 : a 4893 = true := by
      have hc := clause_at a localFormula he 0 hint000 rfl
      simpa [CNF.Clause.eval, hint000] using hc
    have v5048 : a 5047 = true := by
      have hc := clause_at a localFormula he 1 hint001 rfl
      simpa [CNF.Clause.eval, hint001] using hc
    have v4951 : a 4950 = true := by
      have hc := clause_at a localFormula he 2 hint002 rfl
      simpa [CNF.Clause.eval, hint002] using hc
    have v10234 : a 10233 = true := by
      have hc := clause_at a localFormula he 3 hint003 rfl
      simpa [CNF.Clause.eval, hint003] using hc
    have v5042 : a 5041 = false := by
      have hc := clause_at a localFormula he 4 hint004 rfl
      simpa [CNF.Clause.eval, hint004, v5048] using hc
    have v5043 : a 5042 = false := by
      have hc := clause_at a localFormula he 5 hint005 rfl
      simpa [CNF.Clause.eval, hint005, v5048] using hc
    have v5044 : a 5043 = false := by
      have hc := clause_at a localFormula he 6 hint006 rfl
      simpa [CNF.Clause.eval, hint006, v5048] using hc
    have v5045 : a 5044 = false := by
      have hc := clause_at a localFormula he 7 hint007 rfl
      simpa [CNF.Clause.eval, hint007, v5048] using hc
    have v5046 : a 5045 = false := by
      have hc := clause_at a localFormula he 8 hint008 rfl
      simpa [CNF.Clause.eval, hint008, v5048] using hc
    have v5047 : a 5046 = false := by
      have hc := clause_at a localFormula he 9 hint009 rfl
      simpa [CNF.Clause.eval, hint009, v5048] using hc
    have v5049 : a 5048 = false := by
      have hc := clause_at a localFormula he 10 hint010 rfl
      simpa [CNF.Clause.eval, hint010, v5048] using hc
    have v5050 : a 5049 = false := by
      have hc := clause_at a localFormula he 11 hint011 rfl
      simpa [CNF.Clause.eval, hint011, v5048] using hc
    have v5051 : a 5050 = false := by
      have hc := clause_at a localFormula he 12 hint012 rfl
      simpa [CNF.Clause.eval, hint012, v5048] using hc
    have v5052 : a 5051 = false := by
      have hc := clause_at a localFormula he 13 hint013 rfl
      simpa [CNF.Clause.eval, hint013, v5048] using hc
    have v5053 : a 5052 = false := by
      have hc := clause_at a localFormula he 14 hint014 rfl
      simpa [CNF.Clause.eval, hint014, v5048] using hc
    have v5054 : a 5053 = false := by
      have hc := clause_at a localFormula he 15 hint015 rfl
      simpa [CNF.Clause.eval, hint015, v5048] using hc
    have v5055 : a 5054 = false := by
      have hc := clause_at a localFormula he 16 hint016 rfl
      simpa [CNF.Clause.eval, hint016, v5048] using hc
    have v5056 : a 5055 = false := by
      have hc := clause_at a localFormula he 17 hint017 rfl
      simpa [CNF.Clause.eval, hint017, v5048] using hc
    have v5057 : a 5056 = false := by
      have hc := clause_at a localFormula he 18 hint018 rfl
      simpa [CNF.Clause.eval, hint018, v5048] using hc
    have v5058 : a 5057 = false := by
      have hc := clause_at a localFormula he 19 hint019 rfl
      simpa [CNF.Clause.eval, hint019, v5048] using hc
    have v5059 : a 5058 = false := by
      have hc := clause_at a localFormula he 20 hint020 rfl
      simpa [CNF.Clause.eval, hint020, v5048] using hc
    have v5060 : a 5059 = false := by
      have hc := clause_at a localFormula he 21 hint021 rfl
      simpa [CNF.Clause.eval, hint021, v5048] using hc
    have v5061 : a 5060 = false := by
      have hc := clause_at a localFormula he 22 hint022 rfl
      simpa [CNF.Clause.eval, hint022, v5048] using hc
    have v5062 : a 5061 = false := by
      have hc := clause_at a localFormula he 23 hint023 rfl
      simpa [CNF.Clause.eval, hint023, v5048] using hc
    have v5063 : a 5062 = false := by
      have hc := clause_at a localFormula he 24 hint024 rfl
      simpa [CNF.Clause.eval, hint024, v5048] using hc
    have v4936 : a 4935 = false := by
      have hc := clause_at a localFormula he 25 hint025 rfl
      simpa [CNF.Clause.eval, hint025, v4951] using hc
    have v4937 : a 4936 = false := by
      have hc := clause_at a localFormula he 26 hint026 rfl
      simpa [CNF.Clause.eval, hint026, v4951] using hc
    have v4938 : a 4937 = false := by
      have hc := clause_at a localFormula he 27 hint027 rfl
      simpa [CNF.Clause.eval, hint027, v4951] using hc
    have v4939 : a 4938 = false := by
      have hc := clause_at a localFormula he 28 hint028 rfl
      simpa [CNF.Clause.eval, hint028, v4951] using hc
    have v4940 : a 4939 = false := by
      have hc := clause_at a localFormula he 29 hint029 rfl
      simpa [CNF.Clause.eval, hint029, v4951] using hc
    have v4941 : a 4940 = false := by
      have hc := clause_at a localFormula he 30 hint030 rfl
      simpa [CNF.Clause.eval, hint030, v4951] using hc
    have v4942 : a 4941 = false := by
      have hc := clause_at a localFormula he 31 hint031 rfl
      simpa [CNF.Clause.eval, hint031, v4951] using hc
    have v4943 : a 4942 = false := by
      have hc := clause_at a localFormula he 32 hint032 rfl
      simpa [CNF.Clause.eval, hint032, v4951] using hc
    have v4944 : a 4943 = false := by
      have hc := clause_at a localFormula he 33 hint033 rfl
      simpa [CNF.Clause.eval, hint033, v4951] using hc
    have v4945 : a 4944 = false := by
      have hc := clause_at a localFormula he 34 hint034 rfl
      simpa [CNF.Clause.eval, hint034, v4951] using hc
    have v4946 : a 4945 = false := by
      have hc := clause_at a localFormula he 35 hint035 rfl
      simpa [CNF.Clause.eval, hint035, v4951] using hc
    have v4947 : a 4946 = false := by
      have hc := clause_at a localFormula he 36 hint036 rfl
      simpa [CNF.Clause.eval, hint036, v4951] using hc
    have v4948 : a 4947 = false := by
      have hc := clause_at a localFormula he 37 hint037 rfl
      simpa [CNF.Clause.eval, hint037, v4951] using hc
    have v4949 : a 4948 = false := by
      have hc := clause_at a localFormula he 38 hint038 rfl
      simpa [CNF.Clause.eval, hint038, v4951] using hc
    have v4950 : a 4949 = false := by
      have hc := clause_at a localFormula he 39 hint039 rfl
      simpa [CNF.Clause.eval, hint039, v4951] using hc
    have v4952 : a 4951 = false := by
      have hc := clause_at a localFormula he 40 hint040 rfl
      simpa [CNF.Clause.eval, hint040, v4951] using hc
    have v4953 : a 4952 = false := by
      have hc := clause_at a localFormula he 41 hint041 rfl
      simpa [CNF.Clause.eval, hint041, v4951] using hc
    have v4954 : a 4953 = false := by
      have hc := clause_at a localFormula he 42 hint042 rfl
      simpa [CNF.Clause.eval, hint042, v4951] using hc
    have v4955 : a 4954 = false := by
      have hc := clause_at a localFormula he 43 hint043 rfl
      simpa [CNF.Clause.eval, hint043, v4951] using hc
    have v4956 : a 4955 = false := by
      have hc := clause_at a localFormula he 44 hint044 rfl
      simpa [CNF.Clause.eval, hint044, v4951] using hc
    have v4957 : a 4956 = false := by
      have hc := clause_at a localFormula he 45 hint045 rfl
      simpa [CNF.Clause.eval, hint045, v4951] using hc
    have v199 : a 198 = false := by
      have hc := clause_at a localFormula he 46 hint046 rfl
      simpa [CNF.Clause.eval, hint046, v4894, v5042] using hc
    have v200 : a 199 = false := by
      have hc := clause_at a localFormula he 47 hint047 rfl
      simpa [CNF.Clause.eval, hint047, v4894, v5043] using hc
    have v201 : a 200 = false := by
      have hc := clause_at a localFormula he 48 hint048 rfl
      simpa [CNF.Clause.eval, hint048, v4894, v5044] using hc
    have v202 : a 201 = false := by
      have hc := clause_at a localFormula he 49 hint049 rfl
      simpa [CNF.Clause.eval, hint049, v4894, v5045] using hc
    have v203 : a 202 = false := by
      have hc := clause_at a localFormula he 50 hint050 rfl
      simpa [CNF.Clause.eval, hint050, v4894, v5046] using hc
    have v204 : a 203 = false := by
      have hc := clause_at a localFormula he 51 hint051 rfl
      simpa [CNF.Clause.eval, hint051, v4894, v5047] using hc
    have v206 : a 205 = false := by
      have hc := clause_at a localFormula he 52 hint052 rfl
      simpa [CNF.Clause.eval, hint052, v4894, v5049] using hc
    have v207 : a 206 = false := by
      have hc := clause_at a localFormula he 53 hint053 rfl
      simpa [CNF.Clause.eval, hint053, v4894, v5050] using hc
    have v208 : a 207 = false := by
      have hc := clause_at a localFormula he 54 hint054 rfl
      simpa [CNF.Clause.eval, hint054, v4894, v5051] using hc
    have v209 : a 208 = false := by
      have hc := clause_at a localFormula he 55 hint055 rfl
      simpa [CNF.Clause.eval, hint055, v4894, v5052] using hc
    have v210 : a 209 = false := by
      have hc := clause_at a localFormula he 56 hint056 rfl
      simpa [CNF.Clause.eval, hint056, v4894, v5053] using hc
    have v211 : a 210 = false := by
      have hc := clause_at a localFormula he 57 hint057 rfl
      simpa [CNF.Clause.eval, hint057, v4894, v5054] using hc
    have v212 : a 211 = false := by
      have hc := clause_at a localFormula he 58 hint058 rfl
      simpa [CNF.Clause.eval, hint058, v4894, v5055] using hc
    have v213 : a 212 = false := by
      have hc := clause_at a localFormula he 59 hint059 rfl
      simpa [CNF.Clause.eval, hint059, v4894, v5056] using hc
    have v214 : a 213 = false := by
      have hc := clause_at a localFormula he 60 hint060 rfl
      simpa [CNF.Clause.eval, hint060, v4894, v5057] using hc
    have v215 : a 214 = false := by
      have hc := clause_at a localFormula he 61 hint061 rfl
      simpa [CNF.Clause.eval, hint061, v4894, v5058] using hc
    have v216 : a 215 = false := by
      have hc := clause_at a localFormula he 62 hint062 rfl
      simpa [CNF.Clause.eval, hint062, v4894, v5059] using hc
    have v217 : a 216 = false := by
      have hc := clause_at a localFormula he 63 hint063 rfl
      simpa [CNF.Clause.eval, hint063, v4894, v5060] using hc
    have v218 : a 217 = false := by
      have hc := clause_at a localFormula he 64 hint064 rfl
      simpa [CNF.Clause.eval, hint064, v4894, v5061] using hc
    have v219 : a 218 = false := by
      have hc := clause_at a localFormula he 65 hint065 rfl
      simpa [CNF.Clause.eval, hint065, v4894, v5062] using hc
    have v220 : a 219 = false := by
      have hc := clause_at a localFormula he 66 hint066 rfl
      simpa [CNF.Clause.eval, hint066, v4894, v5063] using hc
    have v1 : a 0 = false := by
      have hc := clause_at a localFormula he 67 hint067 rfl
      simpa [CNF.Clause.eval, hint067, v4894, v4936] using hc
    have v2 : a 1 = false := by
      have hc := clause_at a localFormula he 68 hint068 rfl
      simpa [CNF.Clause.eval, hint068, v4894, v4937] using hc
    have v3 : a 2 = false := by
      have hc := clause_at a localFormula he 69 hint069 rfl
      simpa [CNF.Clause.eval, hint069, v4894, v4938] using hc
    have v4 : a 3 = false := by
      have hc := clause_at a localFormula he 70 hint070 rfl
      simpa [CNF.Clause.eval, hint070, v4894, v4939] using hc
    have v5 : a 4 = false := by
      have hc := clause_at a localFormula he 71 hint071 rfl
      simpa [CNF.Clause.eval, hint071, v4894, v4940] using hc
    have v6 : a 5 = false := by
      have hc := clause_at a localFormula he 72 hint072 rfl
      simpa [CNF.Clause.eval, hint072, v4894, v4941] using hc
    have v7 : a 6 = false := by
      have hc := clause_at a localFormula he 73 hint073 rfl
      simpa [CNF.Clause.eval, hint073, v4894, v4942] using hc
    have v8 : a 7 = false := by
      have hc := clause_at a localFormula he 74 hint074 rfl
      simpa [CNF.Clause.eval, hint074, v4894, v4943] using hc
    have v9 : a 8 = false := by
      have hc := clause_at a localFormula he 75 hint075 rfl
      simpa [CNF.Clause.eval, hint075, v4894, v4944] using hc
    have v10 : a 9 = false := by
      have hc := clause_at a localFormula he 76 hint076 rfl
      simpa [CNF.Clause.eval, hint076, v4894, v4945] using hc
    have v11 : a 10 = false := by
      have hc := clause_at a localFormula he 77 hint077 rfl
      simpa [CNF.Clause.eval, hint077, v4894, v4946] using hc
    have v12 : a 11 = false := by
      have hc := clause_at a localFormula he 78 hint078 rfl
      simpa [CNF.Clause.eval, hint078, v4894, v4947] using hc
    have v13 : a 12 = false := by
      have hc := clause_at a localFormula he 79 hint079 rfl
      simpa [CNF.Clause.eval, hint079, v4894, v4948] using hc
    have v14 : a 13 = false := by
      have hc := clause_at a localFormula he 80 hint080 rfl
      simpa [CNF.Clause.eval, hint080, v4894, v4949] using hc
    have v15 : a 14 = false := by
      have hc := clause_at a localFormula he 81 hint081 rfl
      simpa [CNF.Clause.eval, hint081, v4894, v4950] using hc
    have v17 : a 16 = false := by
      have hc := clause_at a localFormula he 82 hint082 rfl
      simpa [CNF.Clause.eval, hint082, v4894, v4952] using hc
    have v18 : a 17 = false := by
      have hc := clause_at a localFormula he 83 hint083 rfl
      simpa [CNF.Clause.eval, hint083, v4894, v4953] using hc
    have v19 : a 18 = false := by
      have hc := clause_at a localFormula he 84 hint084 rfl
      simpa [CNF.Clause.eval, hint084, v4894, v4954] using hc
    have v20 : a 19 = false := by
      have hc := clause_at a localFormula he 85 hint085 rfl
      simpa [CNF.Clause.eval, hint085, v4894, v4955] using hc
    have v21 : a 20 = false := by
      have hc := clause_at a localFormula he 86 hint086 rfl
      simpa [CNF.Clause.eval, hint086, v4894, v4956] using hc
    have v22 : a 21 = false := by
      have hc := clause_at a localFormula he 87 hint087 rfl
      simpa [CNF.Clause.eval, hint087, v4894, v4957] using hc
    have v205 : a 204 = true := by
      have hc := clause_at a localFormula he 88 hint088 rfl
      simpa [CNF.Clause.eval, hint088, v199, v200, v201, v202, v203, v204, v206, v207, v208, v209, v210, v211, v212, v213, v214, v215, v216, v217, v218, v219, v220] using hc
    have v16 : a 15 = true := by
      have hc := clause_at a localFormula he 89 hint089 rfl
      simpa [CNF.Clause.eval, hint089, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v17, v18, v19, v20, v21, v22] using hc
    have v10562 : a 10561 = true := by
      have hc := clause_at a localFormula he 90 hint090 rfl
      simpa [CNF.Clause.eval, hint090, v10234, v205] using hc
    have v10563 : a 10562 = true := by
      have hc := clause_at a localFormula he 91 hint091 rfl
      simpa [CNF.Clause.eval, hint091, v10562, v16] using hc
    have hc := clause_at a localFormula he 92 hint092 rfl
    simp [CNF.Clause.eval, hint092, v10563, v1697, v11875] at hc

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20024Direct

/-! Exact local consequence for original saved action 20031.
The original ordered hints, literal signs, and numeric variables are unchanged.
This asserts a local implication, not entailment from the initial compactCore. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20031Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedId : Nat := 20031
def savedHintIds : List Nat := [272, 617, 2338, 9579, 9580, 9581, 9582, 9591, 9592, 10606, 2337, 615, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 594, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 72, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 95, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 172, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 20, 1, 88, 10644, 10645, 15641, 15643, 15048, 15049, 15718]
def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(4982, true)]
def hint004 : CNF.Clause Nat := [(4961, true)]
def hint005 : CNF.Clause Nat := [(5081, true)]
def hint006 : CNF.Clause Nat := [(5047, true)]
def hint007 : CNF.Clause Nat := [(4950, true)]
def hint008 : CNF.Clause Nat := [(5114, true)]
def hint009 : CNF.Clause Nat := [(10233, true)]
def hint010 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint011 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint012 : CNF.Clause Nat := [(4979, false), (4982, false)]
def hint013 : CNF.Clause Nat := [(4980, false), (4982, false)]
def hint014 : CNF.Clause Nat := [(4981, false), (4982, false)]
def hint015 : CNF.Clause Nat := [(4982, false), (4983, false)]
def hint016 : CNF.Clause Nat := [(4982, false), (4984, false)]
def hint017 : CNF.Clause Nat := [(4982, false), (4985, false)]
def hint018 : CNF.Clause Nat := [(4982, false), (4986, false)]
def hint019 : CNF.Clause Nat := [(4982, false), (4987, false)]
def hint020 : CNF.Clause Nat := [(4982, false), (4988, false)]
def hint021 : CNF.Clause Nat := [(4982, false), (4989, false)]
def hint022 : CNF.Clause Nat := [(4982, false), (4990, false)]
def hint023 : CNF.Clause Nat := [(4982, false), (4991, false)]
def hint024 : CNF.Clause Nat := [(4982, false), (4992, false)]
def hint025 : CNF.Clause Nat := [(4982, false), (4993, false)]
def hint026 : CNF.Clause Nat := [(4982, false), (4994, false)]
def hint027 : CNF.Clause Nat := [(4982, false), (4995, false)]
def hint028 : CNF.Clause Nat := [(4982, false), (4996, false)]
def hint029 : CNF.Clause Nat := [(4982, false), (4997, false)]
def hint030 : CNF.Clause Nat := [(4982, false), (4998, false)]
def hint031 : CNF.Clause Nat := [(4982, false), (4999, false)]
def hint032 : CNF.Clause Nat := [(4982, false), (5000, false)]
def hint033 : CNF.Clause Nat := [(4957, false), (4961, false)]
def hint034 : CNF.Clause Nat := [(4958, false), (4961, false)]
def hint035 : CNF.Clause Nat := [(4959, false), (4961, false)]
def hint036 : CNF.Clause Nat := [(4960, false), (4961, false)]
def hint037 : CNF.Clause Nat := [(4961, false), (4962, false)]
def hint038 : CNF.Clause Nat := [(4961, false), (4963, false)]
def hint039 : CNF.Clause Nat := [(4961, false), (4964, false)]
def hint040 : CNF.Clause Nat := [(4961, false), (4965, false)]
def hint041 : CNF.Clause Nat := [(4961, false), (4966, false)]
def hint042 : CNF.Clause Nat := [(4961, false), (4967, false)]
def hint043 : CNF.Clause Nat := [(4961, false), (4968, false)]
def hint044 : CNF.Clause Nat := [(4961, false), (4969, false)]
def hint045 : CNF.Clause Nat := [(4961, false), (4970, false)]
def hint046 : CNF.Clause Nat := [(4961, false), (4971, false)]
def hint047 : CNF.Clause Nat := [(4961, false), (4972, false)]
def hint048 : CNF.Clause Nat := [(4961, false), (4973, false)]
def hint049 : CNF.Clause Nat := [(4961, false), (4974, false)]
def hint050 : CNF.Clause Nat := [(4961, false), (4975, false)]
def hint051 : CNF.Clause Nat := [(4961, false), (4976, false)]
def hint052 : CNF.Clause Nat := [(4961, false), (4977, false)]
def hint053 : CNF.Clause Nat := [(4961, false), (4978, false)]
def hint054 : CNF.Clause Nat := [(4961, false), (1167, false), (4979, true)]
def hint055 : CNF.Clause Nat := [(4961, false), (1168, false), (4980, true)]
def hint056 : CNF.Clause Nat := [(4961, false), (1169, false), (4981, true)]
def hint057 : CNF.Clause Nat := [(4961, false), (1171, false), (4983, true)]
def hint058 : CNF.Clause Nat := [(4961, false), (1172, false), (4984, true)]
def hint059 : CNF.Clause Nat := [(4961, false), (1173, false), (4985, true)]
def hint060 : CNF.Clause Nat := [(4961, false), (1174, false), (4986, true)]
def hint061 : CNF.Clause Nat := [(4961, false), (1175, false), (4987, true)]
def hint062 : CNF.Clause Nat := [(4961, false), (1176, false), (4988, true)]
def hint063 : CNF.Clause Nat := [(4961, false), (1177, false), (4989, true)]
def hint064 : CNF.Clause Nat := [(4961, false), (1178, false), (4990, true)]
def hint065 : CNF.Clause Nat := [(4961, false), (1179, false), (4991, true)]
def hint066 : CNF.Clause Nat := [(4961, false), (1180, false), (4992, true)]
def hint067 : CNF.Clause Nat := [(4961, false), (1181, false), (4993, true)]
def hint068 : CNF.Clause Nat := [(4961, false), (1182, false), (4994, true)]
def hint069 : CNF.Clause Nat := [(4961, false), (1183, false), (4995, true)]
def hint070 : CNF.Clause Nat := [(4961, false), (1184, false), (4996, true)]
def hint071 : CNF.Clause Nat := [(4961, false), (1185, false), (4997, true)]
def hint072 : CNF.Clause Nat := [(4961, false), (1186, false), (4998, true)]
def hint073 : CNF.Clause Nat := [(4961, false), (1187, false), (4999, true)]
def hint074 : CNF.Clause Nat := [(4961, false), (1188, false), (5000, true)]
def hint075 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint076 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint077 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint078 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint079 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint080 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint081 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint082 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint083 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint084 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint085 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint086 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint087 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint088 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint089 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint090 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint091 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint092 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint093 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint094 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint095 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint096 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint097 : CNF.Clause Nat := [(5041, false), (5047, false)]
def hint098 : CNF.Clause Nat := [(5042, false), (5047, false)]
def hint099 : CNF.Clause Nat := [(5043, false), (5047, false)]
def hint100 : CNF.Clause Nat := [(5044, false), (5047, false)]
def hint101 : CNF.Clause Nat := [(5045, false), (5047, false)]
def hint102 : CNF.Clause Nat := [(5046, false), (5047, false)]
def hint103 : CNF.Clause Nat := [(5047, false), (5048, false)]
def hint104 : CNF.Clause Nat := [(5047, false), (5049, false)]
def hint105 : CNF.Clause Nat := [(5047, false), (5050, false)]
def hint106 : CNF.Clause Nat := [(5047, false), (5051, false)]
def hint107 : CNF.Clause Nat := [(5047, false), (5052, false)]
def hint108 : CNF.Clause Nat := [(5047, false), (5053, false)]
def hint109 : CNF.Clause Nat := [(5047, false), (5054, false)]
def hint110 : CNF.Clause Nat := [(5047, false), (5055, false)]
def hint111 : CNF.Clause Nat := [(5047, false), (5056, false)]
def hint112 : CNF.Clause Nat := [(5047, false), (5057, false)]
def hint113 : CNF.Clause Nat := [(5047, false), (5058, false)]
def hint114 : CNF.Clause Nat := [(5047, false), (5059, false)]
def hint115 : CNF.Clause Nat := [(5047, false), (5060, false)]
def hint116 : CNF.Clause Nat := [(5047, false), (5061, false)]
def hint117 : CNF.Clause Nat := [(5047, false), (5062, false)]
def hint118 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint119 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint120 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint121 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint122 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint123 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint124 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint125 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint126 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint127 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint128 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint129 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint130 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint131 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint132 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint133 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint134 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint135 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint136 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint137 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint138 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint139 : CNF.Clause Nat := [(4935, false), (4950, false)]
def hint140 : CNF.Clause Nat := [(4936, false), (4950, false)]
def hint141 : CNF.Clause Nat := [(4937, false), (4950, false)]
def hint142 : CNF.Clause Nat := [(4938, false), (4950, false)]
def hint143 : CNF.Clause Nat := [(4939, false), (4950, false)]
def hint144 : CNF.Clause Nat := [(4940, false), (4950, false)]
def hint145 : CNF.Clause Nat := [(4941, false), (4950, false)]
def hint146 : CNF.Clause Nat := [(4942, false), (4950, false)]
def hint147 : CNF.Clause Nat := [(4943, false), (4950, false)]
def hint148 : CNF.Clause Nat := [(4944, false), (4950, false)]
def hint149 : CNF.Clause Nat := [(4945, false), (4950, false)]
def hint150 : CNF.Clause Nat := [(4946, false), (4950, false)]
def hint151 : CNF.Clause Nat := [(4947, false), (4950, false)]
def hint152 : CNF.Clause Nat := [(4948, false), (4950, false)]
def hint153 : CNF.Clause Nat := [(4949, false), (4950, false)]
def hint154 : CNF.Clause Nat := [(4950, false), (4951, false)]
def hint155 : CNF.Clause Nat := [(4950, false), (4952, false)]
def hint156 : CNF.Clause Nat := [(4950, false), (4953, false)]
def hint157 : CNF.Clause Nat := [(4950, false), (4954, false)]
def hint158 : CNF.Clause Nat := [(4950, false), (4955, false)]
def hint159 : CNF.Clause Nat := [(4950, false), (4956, false)]
def hint160 : CNF.Clause Nat := [(4950, false), (3301, false), (4957, true)]
def hint161 : CNF.Clause Nat := [(4950, false), (3302, false), (4958, true)]
def hint162 : CNF.Clause Nat := [(4950, false), (3303, false), (4959, true)]
def hint163 : CNF.Clause Nat := [(4950, false), (3304, false), (4960, true)]
def hint164 : CNF.Clause Nat := [(4950, false), (3306, false), (4962, true)]
def hint165 : CNF.Clause Nat := [(4950, false), (3307, false), (4963, true)]
def hint166 : CNF.Clause Nat := [(4950, false), (3308, false), (4964, true)]
def hint167 : CNF.Clause Nat := [(4950, false), (3309, false), (4965, true)]
def hint168 : CNF.Clause Nat := [(4950, false), (3310, false), (4966, true)]
def hint169 : CNF.Clause Nat := [(4950, false), (3311, false), (4967, true)]
def hint170 : CNF.Clause Nat := [(4950, false), (3312, false), (4968, true)]
def hint171 : CNF.Clause Nat := [(4950, false), (3313, false), (4969, true)]
def hint172 : CNF.Clause Nat := [(4950, false), (3314, false), (4970, true)]
def hint173 : CNF.Clause Nat := [(4950, false), (3315, false), (4971, true)]
def hint174 : CNF.Clause Nat := [(4950, false), (3316, false), (4972, true)]
def hint175 : CNF.Clause Nat := [(4950, false), (3317, false), (4973, true)]
def hint176 : CNF.Clause Nat := [(4950, false), (3318, false), (4974, true)]
def hint177 : CNF.Clause Nat := [(4950, false), (3319, false), (4975, true)]
def hint178 : CNF.Clause Nat := [(4950, false), (3320, false), (4976, true)]
def hint179 : CNF.Clause Nat := [(4950, false), (3321, false), (4977, true)]
def hint180 : CNF.Clause Nat := [(4950, false), (3322, false), (4978, true)]
def hint181 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint182 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint183 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint184 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint185 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint186 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint187 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint188 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint189 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint190 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint191 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint192 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint193 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint194 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint195 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint196 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint197 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint198 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint199 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint200 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint201 : CNF.Clause Nat := [(1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true)]
def hint202 : CNF.Clause Nat := [(4893, false), (198, false), (5041, true)]
def hint203 : CNF.Clause Nat := [(4893, false), (199, false), (5042, true)]
def hint204 : CNF.Clause Nat := [(4893, false), (200, false), (5043, true)]
def hint205 : CNF.Clause Nat := [(4893, false), (201, false), (5044, true)]
def hint206 : CNF.Clause Nat := [(4893, false), (202, false), (5045, true)]
def hint207 : CNF.Clause Nat := [(4893, false), (203, false), (5046, true)]
def hint208 : CNF.Clause Nat := [(4893, false), (205, false), (5048, true)]
def hint209 : CNF.Clause Nat := [(4893, false), (206, false), (5049, true)]
def hint210 : CNF.Clause Nat := [(4893, false), (207, false), (5050, true)]
def hint211 : CNF.Clause Nat := [(4893, false), (208, false), (5051, true)]
def hint212 : CNF.Clause Nat := [(4893, false), (209, false), (5052, true)]
def hint213 : CNF.Clause Nat := [(4893, false), (210, false), (5053, true)]
def hint214 : CNF.Clause Nat := [(4893, false), (211, false), (5054, true)]
def hint215 : CNF.Clause Nat := [(4893, false), (212, false), (5055, true)]
def hint216 : CNF.Clause Nat := [(4893, false), (213, false), (5056, true)]
def hint217 : CNF.Clause Nat := [(4893, false), (214, false), (5057, true)]
def hint218 : CNF.Clause Nat := [(4893, false), (215, false), (5058, true)]
def hint219 : CNF.Clause Nat := [(4893, false), (216, false), (5059, true)]
def hint220 : CNF.Clause Nat := [(4893, false), (217, false), (5060, true)]
def hint221 : CNF.Clause Nat := [(4893, false), (218, false), (5061, true)]
def hint222 : CNF.Clause Nat := [(4893, false), (219, false), (5062, true)]
def hint223 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint224 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]
def hint225 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]
def hint226 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]
def hint227 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]
def hint228 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]
def hint229 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]
def hint230 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]
def hint231 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]
def hint232 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]
def hint233 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]
def hint234 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]
def hint235 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]
def hint236 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]
def hint237 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]
def hint238 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]
def hint239 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]
def hint240 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]
def hint241 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]
def hint242 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]
def hint243 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]
def hint244 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]
def hint245 : CNF.Clause Nat := [(3301, true), (3302, true), (3303, true), (3304, true), (3305, true), (3306, true), (3307, true), (3308, true), (3309, true), (3310, true), (3311, true), (3312, true), (3313, true), (3314, true), (3315, true), (3316, true), (3317, true), (3318, true), (3319, true), (3320, true), (3321, true), (3322, true)]
def hint246 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint247 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint248 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint249 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint250 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint251 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint252 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint253 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint254 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint255 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint256 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint257 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint258 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint259 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint260 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint261 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint262 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint263 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint264 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint265 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint266 : CNF.Clause Nat := [(198, true), (199, true), (200, true), (201, true), (202, true), (203, true), (204, true), (205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true)]
def hint267 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]
def hint268 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint269 : CNF.Clause Nat := [(10233, false), (204, false), (10561, true)]
def hint270 : CNF.Clause Nat := [(10561, false), (15, false), (10562, true)]
def hint271 : CNF.Clause Nat := [(10562, false), (1678, false), (11873, true)]
def hint272 : CNF.Clause Nat := [(11873, false), (3305, false), (11155, true)]
def hint273 : CNF.Clause Nat := [(11155, false), (1535, false), (11810, true)]
def hint274 : CNF.Clause Nat := [(11810, false), (1170, false), (10735, true)]
def hint275 : CNF.Clause Nat := [(10735, false), (3521, false), (11883, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092, hint093, hint094, hint095, hint096, hint097, hint098, hint099, hint100, hint101, hint102, hint103, hint104, hint105, hint106, hint107, hint108, hint109, hint110, hint111, hint112, hint113, hint114, hint115, hint116, hint117, hint118, hint119, hint120, hint121, hint122, hint123, hint124, hint125, hint126, hint127, hint128, hint129, hint130, hint131, hint132, hint133, hint134, hint135, hint136, hint137, hint138, hint139, hint140, hint141, hint142, hint143, hint144, hint145, hint146, hint147, hint148, hint149, hint150, hint151, hint152, hint153, hint154, hint155, hint156, hint157, hint158, hint159, hint160, hint161, hint162, hint163, hint164, hint165, hint166, hint167, hint168, hint169, hint170, hint171, hint172, hint173, hint174, hint175, hint176, hint177, hint178, hint179, hint180, hint181, hint182, hint183, hint184, hint185, hint186, hint187, hint188, hint189, hint190, hint191, hint192, hint193, hint194, hint195, hint196, hint197, hint198, hint199, hint200, hint201, hint202, hint203, hint204, hint205, hint206, hint207, hint208, hint209, hint210, hint211, hint212, hint213, hint214, hint215, hint216, hint217, hint218, hint219, hint220, hint221, hint222, hint223, hint224, hint225, hint226, hint227, hint228, hint229, hint230, hint231, hint232, hint233, hint234, hint235, hint236, hint237, hint238, hint239, hint240, hint241, hint242, hint243, hint244, hint245, hint246, hint247, hint248, hint249, hint250, hint251, hint252, hint253, hint254, hint255, hint256, hint257, hint258, hint259, hint260, hint261, hint262, hint263, hint264, hint265, hint266, hint267, hint268, hint269, hint270, hint271, hint272, hint273, hint274, hint275]
def savedLearned : CNF.Clause Nat := [(3521, false), (11883, true)]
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
    have v3522 : a 3521 = true := by
      have hc := clause_at a localFormula he 276 [(3521, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11884 : a 11883 = false := by
      have hc := clause_at a localFormula he 277 [(11883, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v4894 : a 4893 = true := by
      have hc := clause_at a localFormula he 0 hint000 rfl
      simpa [CNF.Clause.eval, hint000] using hc
    have v5121 : a 5120 = true := by
      have hc := clause_at a localFormula he 1 hint001 rfl
      simpa [CNF.Clause.eval, hint001] using hc
    have v6043 : a 6042 = false := by
      have hc := clause_at a localFormula he 2 hint002 rfl
      simpa [CNF.Clause.eval, hint002] using hc
    have v4983 : a 4982 = true := by
      have hc := clause_at a localFormula he 3 hint003 rfl
      simpa [CNF.Clause.eval, hint003] using hc
    have v4962 : a 4961 = true := by
      have hc := clause_at a localFormula he 4 hint004 rfl
      simpa [CNF.Clause.eval, hint004] using hc
    have v5082 : a 5081 = true := by
      have hc := clause_at a localFormula he 5 hint005 rfl
      simpa [CNF.Clause.eval, hint005] using hc
    have v5048 : a 5047 = true := by
      have hc := clause_at a localFormula he 6 hint006 rfl
      simpa [CNF.Clause.eval, hint006] using hc
    have v4951 : a 4950 = true := by
      have hc := clause_at a localFormula he 7 hint007 rfl
      simpa [CNF.Clause.eval, hint007] using hc
    have v5115 : a 5114 = true := by
      have hc := clause_at a localFormula he 8 hint008 rfl
      simpa [CNF.Clause.eval, hint008] using hc
    have v10234 : a 10233 = true := by
      have hc := clause_at a localFormula he 9 hint009 rfl
      simpa [CNF.Clause.eval, hint009] using hc
    have v5122 : a 5121 = false := by
      have hc := clause_at a localFormula he 10 hint010 rfl
      simpa [CNF.Clause.eval, hint010, v4894, v6043] using hc
    have v5099 : a 5098 = false := by
      have hc := clause_at a localFormula he 11 hint011 rfl
      simpa [CNF.Clause.eval, hint011, v5121, v5122] using hc
    have v4980 : a 4979 = false := by
      have hc := clause_at a localFormula he 12 hint012 rfl
      simpa [CNF.Clause.eval, hint012, v4983] using hc
    have v4981 : a 4980 = false := by
      have hc := clause_at a localFormula he 13 hint013 rfl
      simpa [CNF.Clause.eval, hint013, v4983] using hc
    have v4982 : a 4981 = false := by
      have hc := clause_at a localFormula he 14 hint014 rfl
      simpa [CNF.Clause.eval, hint014, v4983] using hc
    have v4984 : a 4983 = false := by
      have hc := clause_at a localFormula he 15 hint015 rfl
      simpa [CNF.Clause.eval, hint015, v4983] using hc
    have v4985 : a 4984 = false := by
      have hc := clause_at a localFormula he 16 hint016 rfl
      simpa [CNF.Clause.eval, hint016, v4983] using hc
    have v4986 : a 4985 = false := by
      have hc := clause_at a localFormula he 17 hint017 rfl
      simpa [CNF.Clause.eval, hint017, v4983] using hc
    have v4987 : a 4986 = false := by
      have hc := clause_at a localFormula he 18 hint018 rfl
      simpa [CNF.Clause.eval, hint018, v4983] using hc
    have v4988 : a 4987 = false := by
      have hc := clause_at a localFormula he 19 hint019 rfl
      simpa [CNF.Clause.eval, hint019, v4983] using hc
    have v4989 : a 4988 = false := by
      have hc := clause_at a localFormula he 20 hint020 rfl
      simpa [CNF.Clause.eval, hint020, v4983] using hc
    have v4990 : a 4989 = false := by
      have hc := clause_at a localFormula he 21 hint021 rfl
      simpa [CNF.Clause.eval, hint021, v4983] using hc
    have v4991 : a 4990 = false := by
      have hc := clause_at a localFormula he 22 hint022 rfl
      simpa [CNF.Clause.eval, hint022, v4983] using hc
    have v4992 : a 4991 = false := by
      have hc := clause_at a localFormula he 23 hint023 rfl
      simpa [CNF.Clause.eval, hint023, v4983] using hc
    have v4993 : a 4992 = false := by
      have hc := clause_at a localFormula he 24 hint024 rfl
      simpa [CNF.Clause.eval, hint024, v4983] using hc
    have v4994 : a 4993 = false := by
      have hc := clause_at a localFormula he 25 hint025 rfl
      simpa [CNF.Clause.eval, hint025, v4983] using hc
    have v4995 : a 4994 = false := by
      have hc := clause_at a localFormula he 26 hint026 rfl
      simpa [CNF.Clause.eval, hint026, v4983] using hc
    have v4996 : a 4995 = false := by
      have hc := clause_at a localFormula he 27 hint027 rfl
      simpa [CNF.Clause.eval, hint027, v4983] using hc
    have v4997 : a 4996 = false := by
      have hc := clause_at a localFormula he 28 hint028 rfl
      simpa [CNF.Clause.eval, hint028, v4983] using hc
    have v4998 : a 4997 = false := by
      have hc := clause_at a localFormula he 29 hint029 rfl
      simpa [CNF.Clause.eval, hint029, v4983] using hc
    have v4999 : a 4998 = false := by
      have hc := clause_at a localFormula he 30 hint030 rfl
      simpa [CNF.Clause.eval, hint030, v4983] using hc
    have v5000 : a 4999 = false := by
      have hc := clause_at a localFormula he 31 hint031 rfl
      simpa [CNF.Clause.eval, hint031, v4983] using hc
    have v5001 : a 5000 = false := by
      have hc := clause_at a localFormula he 32 hint032 rfl
      simpa [CNF.Clause.eval, hint032, v4983] using hc
    have v4958 : a 4957 = false := by
      have hc := clause_at a localFormula he 33 hint033 rfl
      simpa [CNF.Clause.eval, hint033, v4962] using hc
    have v4959 : a 4958 = false := by
      have hc := clause_at a localFormula he 34 hint034 rfl
      simpa [CNF.Clause.eval, hint034, v4962] using hc
    have v4960 : a 4959 = false := by
      have hc := clause_at a localFormula he 35 hint035 rfl
      simpa [CNF.Clause.eval, hint035, v4962] using hc
    have v4961 : a 4960 = false := by
      have hc := clause_at a localFormula he 36 hint036 rfl
      simpa [CNF.Clause.eval, hint036, v4962] using hc
    have v4963 : a 4962 = false := by
      have hc := clause_at a localFormula he 37 hint037 rfl
      simpa [CNF.Clause.eval, hint037, v4962] using hc
    have v4964 : a 4963 = false := by
      have hc := clause_at a localFormula he 38 hint038 rfl
      simpa [CNF.Clause.eval, hint038, v4962] using hc
    have v4965 : a 4964 = false := by
      have hc := clause_at a localFormula he 39 hint039 rfl
      simpa [CNF.Clause.eval, hint039, v4962] using hc
    have v4966 : a 4965 = false := by
      have hc := clause_at a localFormula he 40 hint040 rfl
      simpa [CNF.Clause.eval, hint040, v4962] using hc
    have v4967 : a 4966 = false := by
      have hc := clause_at a localFormula he 41 hint041 rfl
      simpa [CNF.Clause.eval, hint041, v4962] using hc
    have v4968 : a 4967 = false := by
      have hc := clause_at a localFormula he 42 hint042 rfl
      simpa [CNF.Clause.eval, hint042, v4962] using hc
    have v4969 : a 4968 = false := by
      have hc := clause_at a localFormula he 43 hint043 rfl
      simpa [CNF.Clause.eval, hint043, v4962] using hc
    have v4970 : a 4969 = false := by
      have hc := clause_at a localFormula he 44 hint044 rfl
      simpa [CNF.Clause.eval, hint044, v4962] using hc
    have v4971 : a 4970 = false := by
      have hc := clause_at a localFormula he 45 hint045 rfl
      simpa [CNF.Clause.eval, hint045, v4962] using hc
    have v4972 : a 4971 = false := by
      have hc := clause_at a localFormula he 46 hint046 rfl
      simpa [CNF.Clause.eval, hint046, v4962] using hc
    have v4973 : a 4972 = false := by
      have hc := clause_at a localFormula he 47 hint047 rfl
      simpa [CNF.Clause.eval, hint047, v4962] using hc
    have v4974 : a 4973 = false := by
      have hc := clause_at a localFormula he 48 hint048 rfl
      simpa [CNF.Clause.eval, hint048, v4962] using hc
    have v4975 : a 4974 = false := by
      have hc := clause_at a localFormula he 49 hint049 rfl
      simpa [CNF.Clause.eval, hint049, v4962] using hc
    have v4976 : a 4975 = false := by
      have hc := clause_at a localFormula he 50 hint050 rfl
      simpa [CNF.Clause.eval, hint050, v4962] using hc
    have v4977 : a 4976 = false := by
      have hc := clause_at a localFormula he 51 hint051 rfl
      simpa [CNF.Clause.eval, hint051, v4962] using hc
    have v4978 : a 4977 = false := by
      have hc := clause_at a localFormula he 52 hint052 rfl
      simpa [CNF.Clause.eval, hint052, v4962] using hc
    have v4979 : a 4978 = false := by
      have hc := clause_at a localFormula he 53 hint053 rfl
      simpa [CNF.Clause.eval, hint053, v4962] using hc
    have v1168 : a 1167 = false := by
      have hc := clause_at a localFormula he 54 hint054 rfl
      simpa [CNF.Clause.eval, hint054, v4962, v4980] using hc
    have v1169 : a 1168 = false := by
      have hc := clause_at a localFormula he 55 hint055 rfl
      simpa [CNF.Clause.eval, hint055, v4962, v4981] using hc
    have v1170 : a 1169 = false := by
      have hc := clause_at a localFormula he 56 hint056 rfl
      simpa [CNF.Clause.eval, hint056, v4962, v4982] using hc
    have v1172 : a 1171 = false := by
      have hc := clause_at a localFormula he 57 hint057 rfl
      simpa [CNF.Clause.eval, hint057, v4962, v4984] using hc
    have v1173 : a 1172 = false := by
      have hc := clause_at a localFormula he 58 hint058 rfl
      simpa [CNF.Clause.eval, hint058, v4962, v4985] using hc
    have v1174 : a 1173 = false := by
      have hc := clause_at a localFormula he 59 hint059 rfl
      simpa [CNF.Clause.eval, hint059, v4962, v4986] using hc
    have v1175 : a 1174 = false := by
      have hc := clause_at a localFormula he 60 hint060 rfl
      simpa [CNF.Clause.eval, hint060, v4962, v4987] using hc
    have v1176 : a 1175 = false := by
      have hc := clause_at a localFormula he 61 hint061 rfl
      simpa [CNF.Clause.eval, hint061, v4962, v4988] using hc
    have v1177 : a 1176 = false := by
      have hc := clause_at a localFormula he 62 hint062 rfl
      simpa [CNF.Clause.eval, hint062, v4962, v4989] using hc
    have v1178 : a 1177 = false := by
      have hc := clause_at a localFormula he 63 hint063 rfl
      simpa [CNF.Clause.eval, hint063, v4962, v4990] using hc
    have v1179 : a 1178 = false := by
      have hc := clause_at a localFormula he 64 hint064 rfl
      simpa [CNF.Clause.eval, hint064, v4962, v4991] using hc
    have v1180 : a 1179 = false := by
      have hc := clause_at a localFormula he 65 hint065 rfl
      simpa [CNF.Clause.eval, hint065, v4962, v4992] using hc
    have v1181 : a 1180 = false := by
      have hc := clause_at a localFormula he 66 hint066 rfl
      simpa [CNF.Clause.eval, hint066, v4962, v4993] using hc
    have v1182 : a 1181 = false := by
      have hc := clause_at a localFormula he 67 hint067 rfl
      simpa [CNF.Clause.eval, hint067, v4962, v4994] using hc
    have v1183 : a 1182 = false := by
      have hc := clause_at a localFormula he 68 hint068 rfl
      simpa [CNF.Clause.eval, hint068, v4962, v4995] using hc
    have v1184 : a 1183 = false := by
      have hc := clause_at a localFormula he 69 hint069 rfl
      simpa [CNF.Clause.eval, hint069, v4962, v4996] using hc
    have v1185 : a 1184 = false := by
      have hc := clause_at a localFormula he 70 hint070 rfl
      simpa [CNF.Clause.eval, hint070, v4962, v4997] using hc
    have v1186 : a 1185 = false := by
      have hc := clause_at a localFormula he 71 hint071 rfl
      simpa [CNF.Clause.eval, hint071, v4962, v4998] using hc
    have v1187 : a 1186 = false := by
      have hc := clause_at a localFormula he 72 hint072 rfl
      simpa [CNF.Clause.eval, hint072, v4962, v4999] using hc
    have v1188 : a 1187 = false := by
      have hc := clause_at a localFormula he 73 hint073 rfl
      simpa [CNF.Clause.eval, hint073, v4962, v5000] using hc
    have v1189 : a 1188 = false := by
      have hc := clause_at a localFormula he 74 hint074 rfl
      simpa [CNF.Clause.eval, hint074, v4962, v5001] using hc
    have v5077 : a 5076 = false := by
      have hc := clause_at a localFormula he 75 hint075 rfl
      simpa [CNF.Clause.eval, hint075, v5082] using hc
    have v5078 : a 5077 = false := by
      have hc := clause_at a localFormula he 76 hint076 rfl
      simpa [CNF.Clause.eval, hint076, v5082] using hc
    have v5079 : a 5078 = false := by
      have hc := clause_at a localFormula he 77 hint077 rfl
      simpa [CNF.Clause.eval, hint077, v5082] using hc
    have v5080 : a 5079 = false := by
      have hc := clause_at a localFormula he 78 hint078 rfl
      simpa [CNF.Clause.eval, hint078, v5082] using hc
    have v5081 : a 5080 = false := by
      have hc := clause_at a localFormula he 79 hint079 rfl
      simpa [CNF.Clause.eval, hint079, v5082] using hc
    have v5083 : a 5082 = false := by
      have hc := clause_at a localFormula he 80 hint080 rfl
      simpa [CNF.Clause.eval, hint080, v5082] using hc
    have v5084 : a 5083 = false := by
      have hc := clause_at a localFormula he 81 hint081 rfl
      simpa [CNF.Clause.eval, hint081, v5082] using hc
    have v5085 : a 5084 = false := by
      have hc := clause_at a localFormula he 82 hint082 rfl
      simpa [CNF.Clause.eval, hint082, v5082] using hc
    have v5086 : a 5085 = false := by
      have hc := clause_at a localFormula he 83 hint083 rfl
      simpa [CNF.Clause.eval, hint083, v5082] using hc
    have v5087 : a 5086 = false := by
      have hc := clause_at a localFormula he 84 hint084 rfl
      simpa [CNF.Clause.eval, hint084, v5082] using hc
    have v5088 : a 5087 = false := by
      have hc := clause_at a localFormula he 85 hint085 rfl
      simpa [CNF.Clause.eval, hint085, v5082] using hc
    have v5089 : a 5088 = false := by
      have hc := clause_at a localFormula he 86 hint086 rfl
      simpa [CNF.Clause.eval, hint086, v5082] using hc
    have v5090 : a 5089 = false := by
      have hc := clause_at a localFormula he 87 hint087 rfl
      simpa [CNF.Clause.eval, hint087, v5082] using hc
    have v5091 : a 5090 = false := by
      have hc := clause_at a localFormula he 88 hint088 rfl
      simpa [CNF.Clause.eval, hint088, v5082] using hc
    have v5092 : a 5091 = false := by
      have hc := clause_at a localFormula he 89 hint089 rfl
      simpa [CNF.Clause.eval, hint089, v5082] using hc
    have v5093 : a 5092 = false := by
      have hc := clause_at a localFormula he 90 hint090 rfl
      simpa [CNF.Clause.eval, hint090, v5082] using hc
    have v5094 : a 5093 = false := by
      have hc := clause_at a localFormula he 91 hint091 rfl
      simpa [CNF.Clause.eval, hint091, v5082] using hc
    have v5095 : a 5094 = false := by
      have hc := clause_at a localFormula he 92 hint092 rfl
      simpa [CNF.Clause.eval, hint092, v5082] using hc
    have v5096 : a 5095 = false := by
      have hc := clause_at a localFormula he 93 hint093 rfl
      simpa [CNF.Clause.eval, hint093, v5082] using hc
    have v5097 : a 5096 = false := by
      have hc := clause_at a localFormula he 94 hint094 rfl
      simpa [CNF.Clause.eval, hint094, v5082] using hc
    have v5098 : a 5097 = false := by
      have hc := clause_at a localFormula he 95 hint095 rfl
      simpa [CNF.Clause.eval, hint095, v5082] using hc
    have v1520 : a 1519 = false := by
      have hc := clause_at a localFormula he 96 hint096 rfl
      simpa [CNF.Clause.eval, hint096, v5082, v5099] using hc
    have v5042 : a 5041 = false := by
      have hc := clause_at a localFormula he 97 hint097 rfl
      simpa [CNF.Clause.eval, hint097, v5048] using hc
    have v5043 : a 5042 = false := by
      have hc := clause_at a localFormula he 98 hint098 rfl
      simpa [CNF.Clause.eval, hint098, v5048] using hc
    have v5044 : a 5043 = false := by
      have hc := clause_at a localFormula he 99 hint099 rfl
      simpa [CNF.Clause.eval, hint099, v5048] using hc
    have v5045 : a 5044 = false := by
      have hc := clause_at a localFormula he 100 hint100 rfl
      simpa [CNF.Clause.eval, hint100, v5048] using hc
    have v5046 : a 5045 = false := by
      have hc := clause_at a localFormula he 101 hint101 rfl
      simpa [CNF.Clause.eval, hint101, v5048] using hc
    have v5047 : a 5046 = false := by
      have hc := clause_at a localFormula he 102 hint102 rfl
      simpa [CNF.Clause.eval, hint102, v5048] using hc
    have v5049 : a 5048 = false := by
      have hc := clause_at a localFormula he 103 hint103 rfl
      simpa [CNF.Clause.eval, hint103, v5048] using hc
    have v5050 : a 5049 = false := by
      have hc := clause_at a localFormula he 104 hint104 rfl
      simpa [CNF.Clause.eval, hint104, v5048] using hc
    have v5051 : a 5050 = false := by
      have hc := clause_at a localFormula he 105 hint105 rfl
      simpa [CNF.Clause.eval, hint105, v5048] using hc
    have v5052 : a 5051 = false := by
      have hc := clause_at a localFormula he 106 hint106 rfl
      simpa [CNF.Clause.eval, hint106, v5048] using hc
    have v5053 : a 5052 = false := by
      have hc := clause_at a localFormula he 107 hint107 rfl
      simpa [CNF.Clause.eval, hint107, v5048] using hc
    have v5054 : a 5053 = false := by
      have hc := clause_at a localFormula he 108 hint108 rfl
      simpa [CNF.Clause.eval, hint108, v5048] using hc
    have v5055 : a 5054 = false := by
      have hc := clause_at a localFormula he 109 hint109 rfl
      simpa [CNF.Clause.eval, hint109, v5048] using hc
    have v5056 : a 5055 = false := by
      have hc := clause_at a localFormula he 110 hint110 rfl
      simpa [CNF.Clause.eval, hint110, v5048] using hc
    have v5057 : a 5056 = false := by
      have hc := clause_at a localFormula he 111 hint111 rfl
      simpa [CNF.Clause.eval, hint111, v5048] using hc
    have v5058 : a 5057 = false := by
      have hc := clause_at a localFormula he 112 hint112 rfl
      simpa [CNF.Clause.eval, hint112, v5048] using hc
    have v5059 : a 5058 = false := by
      have hc := clause_at a localFormula he 113 hint113 rfl
      simpa [CNF.Clause.eval, hint113, v5048] using hc
    have v5060 : a 5059 = false := by
      have hc := clause_at a localFormula he 114 hint114 rfl
      simpa [CNF.Clause.eval, hint114, v5048] using hc
    have v5061 : a 5060 = false := by
      have hc := clause_at a localFormula he 115 hint115 rfl
      simpa [CNF.Clause.eval, hint115, v5048] using hc
    have v5062 : a 5061 = false := by
      have hc := clause_at a localFormula he 116 hint116 rfl
      simpa [CNF.Clause.eval, hint116, v5048] using hc
    have v5063 : a 5062 = false := by
      have hc := clause_at a localFormula he 117 hint117 rfl
      simpa [CNF.Clause.eval, hint117, v5048] using hc
    have v1674 : a 1673 = false := by
      have hc := clause_at a localFormula he 118 hint118 rfl
      simpa [CNF.Clause.eval, hint118, v5048, v5077] using hc
    have v1675 : a 1674 = false := by
      have hc := clause_at a localFormula he 119 hint119 rfl
      simpa [CNF.Clause.eval, hint119, v5048, v5078] using hc
    have v1676 : a 1675 = false := by
      have hc := clause_at a localFormula he 120 hint120 rfl
      simpa [CNF.Clause.eval, hint120, v5048, v5079] using hc
    have v1677 : a 1676 = false := by
      have hc := clause_at a localFormula he 121 hint121 rfl
      simpa [CNF.Clause.eval, hint121, v5048, v5080] using hc
    have v1678 : a 1677 = false := by
      have hc := clause_at a localFormula he 122 hint122 rfl
      simpa [CNF.Clause.eval, hint122, v5048, v5081] using hc
    have v1695 : a 1694 = false := by
      have hc := clause_at a localFormula he 123 hint123 rfl
      simpa [CNF.Clause.eval, hint123, v5048, v5098] using hc
    have v1680 : a 1679 = false := by
      have hc := clause_at a localFormula he 124 hint124 rfl
      simpa [CNF.Clause.eval, hint124, v5048, v5083] using hc
    have v1681 : a 1680 = false := by
      have hc := clause_at a localFormula he 125 hint125 rfl
      simpa [CNF.Clause.eval, hint125, v5048, v5084] using hc
    have v1682 : a 1681 = false := by
      have hc := clause_at a localFormula he 126 hint126 rfl
      simpa [CNF.Clause.eval, hint126, v5048, v5085] using hc
    have v1683 : a 1682 = false := by
      have hc := clause_at a localFormula he 127 hint127 rfl
      simpa [CNF.Clause.eval, hint127, v5048, v5086] using hc
    have v1684 : a 1683 = false := by
      have hc := clause_at a localFormula he 128 hint128 rfl
      simpa [CNF.Clause.eval, hint128, v5048, v5087] using hc
    have v1685 : a 1684 = false := by
      have hc := clause_at a localFormula he 129 hint129 rfl
      simpa [CNF.Clause.eval, hint129, v5048, v5088] using hc
    have v1686 : a 1685 = false := by
      have hc := clause_at a localFormula he 130 hint130 rfl
      simpa [CNF.Clause.eval, hint130, v5048, v5089] using hc
    have v1687 : a 1686 = false := by
      have hc := clause_at a localFormula he 131 hint131 rfl
      simpa [CNF.Clause.eval, hint131, v5048, v5090] using hc
    have v1688 : a 1687 = false := by
      have hc := clause_at a localFormula he 132 hint132 rfl
      simpa [CNF.Clause.eval, hint132, v5048, v5091] using hc
    have v1689 : a 1688 = false := by
      have hc := clause_at a localFormula he 133 hint133 rfl
      simpa [CNF.Clause.eval, hint133, v5048, v5092] using hc
    have v1690 : a 1689 = false := by
      have hc := clause_at a localFormula he 134 hint134 rfl
      simpa [CNF.Clause.eval, hint134, v5048, v5093] using hc
    have v1691 : a 1690 = false := by
      have hc := clause_at a localFormula he 135 hint135 rfl
      simpa [CNF.Clause.eval, hint135, v5048, v5094] using hc
    have v1692 : a 1691 = false := by
      have hc := clause_at a localFormula he 136 hint136 rfl
      simpa [CNF.Clause.eval, hint136, v5048, v5095] using hc
    have v1693 : a 1692 = false := by
      have hc := clause_at a localFormula he 137 hint137 rfl
      simpa [CNF.Clause.eval, hint137, v5048, v5096] using hc
    have v1694 : a 1693 = false := by
      have hc := clause_at a localFormula he 138 hint138 rfl
      simpa [CNF.Clause.eval, hint138, v5048, v5097] using hc
    have v4936 : a 4935 = false := by
      have hc := clause_at a localFormula he 139 hint139 rfl
      simpa [CNF.Clause.eval, hint139, v4951] using hc
    have v4937 : a 4936 = false := by
      have hc := clause_at a localFormula he 140 hint140 rfl
      simpa [CNF.Clause.eval, hint140, v4951] using hc
    have v4938 : a 4937 = false := by
      have hc := clause_at a localFormula he 141 hint141 rfl
      simpa [CNF.Clause.eval, hint141, v4951] using hc
    have v4939 : a 4938 = false := by
      have hc := clause_at a localFormula he 142 hint142 rfl
      simpa [CNF.Clause.eval, hint142, v4951] using hc
    have v4940 : a 4939 = false := by
      have hc := clause_at a localFormula he 143 hint143 rfl
      simpa [CNF.Clause.eval, hint143, v4951] using hc
    have v4941 : a 4940 = false := by
      have hc := clause_at a localFormula he 144 hint144 rfl
      simpa [CNF.Clause.eval, hint144, v4951] using hc
    have v4942 : a 4941 = false := by
      have hc := clause_at a localFormula he 145 hint145 rfl
      simpa [CNF.Clause.eval, hint145, v4951] using hc
    have v4943 : a 4942 = false := by
      have hc := clause_at a localFormula he 146 hint146 rfl
      simpa [CNF.Clause.eval, hint146, v4951] using hc
    have v4944 : a 4943 = false := by
      have hc := clause_at a localFormula he 147 hint147 rfl
      simpa [CNF.Clause.eval, hint147, v4951] using hc
    have v4945 : a 4944 = false := by
      have hc := clause_at a localFormula he 148 hint148 rfl
      simpa [CNF.Clause.eval, hint148, v4951] using hc
    have v4946 : a 4945 = false := by
      have hc := clause_at a localFormula he 149 hint149 rfl
      simpa [CNF.Clause.eval, hint149, v4951] using hc
    have v4947 : a 4946 = false := by
      have hc := clause_at a localFormula he 150 hint150 rfl
      simpa [CNF.Clause.eval, hint150, v4951] using hc
    have v4948 : a 4947 = false := by
      have hc := clause_at a localFormula he 151 hint151 rfl
      simpa [CNF.Clause.eval, hint151, v4951] using hc
    have v4949 : a 4948 = false := by
      have hc := clause_at a localFormula he 152 hint152 rfl
      simpa [CNF.Clause.eval, hint152, v4951] using hc
    have v4950 : a 4949 = false := by
      have hc := clause_at a localFormula he 153 hint153 rfl
      simpa [CNF.Clause.eval, hint153, v4951] using hc
    have v4952 : a 4951 = false := by
      have hc := clause_at a localFormula he 154 hint154 rfl
      simpa [CNF.Clause.eval, hint154, v4951] using hc
    have v4953 : a 4952 = false := by
      have hc := clause_at a localFormula he 155 hint155 rfl
      simpa [CNF.Clause.eval, hint155, v4951] using hc
    have v4954 : a 4953 = false := by
      have hc := clause_at a localFormula he 156 hint156 rfl
      simpa [CNF.Clause.eval, hint156, v4951] using hc
    have v4955 : a 4954 = false := by
      have hc := clause_at a localFormula he 157 hint157 rfl
      simpa [CNF.Clause.eval, hint157, v4951] using hc
    have v4956 : a 4955 = false := by
      have hc := clause_at a localFormula he 158 hint158 rfl
      simpa [CNF.Clause.eval, hint158, v4951] using hc
    have v4957 : a 4956 = false := by
      have hc := clause_at a localFormula he 159 hint159 rfl
      simpa [CNF.Clause.eval, hint159, v4951] using hc
    have v3302 : a 3301 = false := by
      have hc := clause_at a localFormula he 160 hint160 rfl
      simpa [CNF.Clause.eval, hint160, v4951, v4958] using hc
    have v3303 : a 3302 = false := by
      have hc := clause_at a localFormula he 161 hint161 rfl
      simpa [CNF.Clause.eval, hint161, v4951, v4959] using hc
    have v3304 : a 3303 = false := by
      have hc := clause_at a localFormula he 162 hint162 rfl
      simpa [CNF.Clause.eval, hint162, v4951, v4960] using hc
    have v3305 : a 3304 = false := by
      have hc := clause_at a localFormula he 163 hint163 rfl
      simpa [CNF.Clause.eval, hint163, v4951, v4961] using hc
    have v3307 : a 3306 = false := by
      have hc := clause_at a localFormula he 164 hint164 rfl
      simpa [CNF.Clause.eval, hint164, v4951, v4963] using hc
    have v3308 : a 3307 = false := by
      have hc := clause_at a localFormula he 165 hint165 rfl
      simpa [CNF.Clause.eval, hint165, v4951, v4964] using hc
    have v3309 : a 3308 = false := by
      have hc := clause_at a localFormula he 166 hint166 rfl
      simpa [CNF.Clause.eval, hint166, v4951, v4965] using hc
    have v3310 : a 3309 = false := by
      have hc := clause_at a localFormula he 167 hint167 rfl
      simpa [CNF.Clause.eval, hint167, v4951, v4966] using hc
    have v3311 : a 3310 = false := by
      have hc := clause_at a localFormula he 168 hint168 rfl
      simpa [CNF.Clause.eval, hint168, v4951, v4967] using hc
    have v3312 : a 3311 = false := by
      have hc := clause_at a localFormula he 169 hint169 rfl
      simpa [CNF.Clause.eval, hint169, v4951, v4968] using hc
    have v3313 : a 3312 = false := by
      have hc := clause_at a localFormula he 170 hint170 rfl
      simpa [CNF.Clause.eval, hint170, v4951, v4969] using hc
    have v3314 : a 3313 = false := by
      have hc := clause_at a localFormula he 171 hint171 rfl
      simpa [CNF.Clause.eval, hint171, v4951, v4970] using hc
    have v3315 : a 3314 = false := by
      have hc := clause_at a localFormula he 172 hint172 rfl
      simpa [CNF.Clause.eval, hint172, v4951, v4971] using hc
    have v3316 : a 3315 = false := by
      have hc := clause_at a localFormula he 173 hint173 rfl
      simpa [CNF.Clause.eval, hint173, v4951, v4972] using hc
    have v3317 : a 3316 = false := by
      have hc := clause_at a localFormula he 174 hint174 rfl
      simpa [CNF.Clause.eval, hint174, v4951, v4973] using hc
    have v3318 : a 3317 = false := by
      have hc := clause_at a localFormula he 175 hint175 rfl
      simpa [CNF.Clause.eval, hint175, v4951, v4974] using hc
    have v3319 : a 3318 = false := by
      have hc := clause_at a localFormula he 176 hint176 rfl
      simpa [CNF.Clause.eval, hint176, v4951, v4975] using hc
    have v3320 : a 3319 = false := by
      have hc := clause_at a localFormula he 177 hint177 rfl
      simpa [CNF.Clause.eval, hint177, v4951, v4976] using hc
    have v3321 : a 3320 = false := by
      have hc := clause_at a localFormula he 178 hint178 rfl
      simpa [CNF.Clause.eval, hint178, v4951, v4977] using hc
    have v3322 : a 3321 = false := by
      have hc := clause_at a localFormula he 179 hint179 rfl
      simpa [CNF.Clause.eval, hint179, v4951, v4978] using hc
    have v3323 : a 3322 = false := by
      have hc := clause_at a localFormula he 180 hint180 rfl
      simpa [CNF.Clause.eval, hint180, v4951, v4979] using hc
    have v5100 : a 5099 = false := by
      have hc := clause_at a localFormula he 181 hint181 rfl
      simpa [CNF.Clause.eval, hint181, v5115] using hc
    have v5101 : a 5100 = false := by
      have hc := clause_at a localFormula he 182 hint182 rfl
      simpa [CNF.Clause.eval, hint182, v5115] using hc
    have v5102 : a 5101 = false := by
      have hc := clause_at a localFormula he 183 hint183 rfl
      simpa [CNF.Clause.eval, hint183, v5115] using hc
    have v5103 : a 5102 = false := by
      have hc := clause_at a localFormula he 184 hint184 rfl
      simpa [CNF.Clause.eval, hint184, v5115] using hc
    have v5104 : a 5103 = false := by
      have hc := clause_at a localFormula he 185 hint185 rfl
      simpa [CNF.Clause.eval, hint185, v5115] using hc
    have v5105 : a 5104 = false := by
      have hc := clause_at a localFormula he 186 hint186 rfl
      simpa [CNF.Clause.eval, hint186, v5115] using hc
    have v5106 : a 5105 = false := by
      have hc := clause_at a localFormula he 187 hint187 rfl
      simpa [CNF.Clause.eval, hint187, v5115] using hc
    have v5107 : a 5106 = false := by
      have hc := clause_at a localFormula he 188 hint188 rfl
      simpa [CNF.Clause.eval, hint188, v5115] using hc
    have v5108 : a 5107 = false := by
      have hc := clause_at a localFormula he 189 hint189 rfl
      simpa [CNF.Clause.eval, hint189, v5115] using hc
    have v5109 : a 5108 = false := by
      have hc := clause_at a localFormula he 190 hint190 rfl
      simpa [CNF.Clause.eval, hint190, v5115] using hc
    have v5110 : a 5109 = false := by
      have hc := clause_at a localFormula he 191 hint191 rfl
      simpa [CNF.Clause.eval, hint191, v5115] using hc
    have v5111 : a 5110 = false := by
      have hc := clause_at a localFormula he 192 hint192 rfl
      simpa [CNF.Clause.eval, hint192, v5115] using hc
    have v5112 : a 5111 = false := by
      have hc := clause_at a localFormula he 193 hint193 rfl
      simpa [CNF.Clause.eval, hint193, v5115] using hc
    have v5113 : a 5112 = false := by
      have hc := clause_at a localFormula he 194 hint194 rfl
      simpa [CNF.Clause.eval, hint194, v5115] using hc
    have v5114 : a 5113 = false := by
      have hc := clause_at a localFormula he 195 hint195 rfl
      simpa [CNF.Clause.eval, hint195, v5115] using hc
    have v5116 : a 5115 = false := by
      have hc := clause_at a localFormula he 196 hint196 rfl
      simpa [CNF.Clause.eval, hint196, v5115] using hc
    have v5117 : a 5116 = false := by
      have hc := clause_at a localFormula he 197 hint197 rfl
      simpa [CNF.Clause.eval, hint197, v5115] using hc
    have v5118 : a 5117 = false := by
      have hc := clause_at a localFormula he 198 hint198 rfl
      simpa [CNF.Clause.eval, hint198, v5115] using hc
    have v5119 : a 5118 = false := by
      have hc := clause_at a localFormula he 199 hint199 rfl
      simpa [CNF.Clause.eval, hint199, v5115] using hc
    have v5120 : a 5119 = false := by
      have hc := clause_at a localFormula he 200 hint200 rfl
      simpa [CNF.Clause.eval, hint200, v5115] using hc
    have v1171 : a 1170 = true := by
      have hc := clause_at a localFormula he 201 hint201 rfl
      simpa [CNF.Clause.eval, hint201, v1168, v1169, v1170, v1172, v1173, v1174, v1175, v1176, v1177, v1178, v1179, v1180, v1181, v1182, v1183, v1184, v1185, v1186, v1187, v1188, v1189] using hc
    have v199 : a 198 = false := by
      have hc := clause_at a localFormula he 202 hint202 rfl
      simpa [CNF.Clause.eval, hint202, v4894, v5042] using hc
    have v200 : a 199 = false := by
      have hc := clause_at a localFormula he 203 hint203 rfl
      simpa [CNF.Clause.eval, hint203, v4894, v5043] using hc
    have v201 : a 200 = false := by
      have hc := clause_at a localFormula he 204 hint204 rfl
      simpa [CNF.Clause.eval, hint204, v4894, v5044] using hc
    have v202 : a 201 = false := by
      have hc := clause_at a localFormula he 205 hint205 rfl
      simpa [CNF.Clause.eval, hint205, v4894, v5045] using hc
    have v203 : a 202 = false := by
      have hc := clause_at a localFormula he 206 hint206 rfl
      simpa [CNF.Clause.eval, hint206, v4894, v5046] using hc
    have v204 : a 203 = false := by
      have hc := clause_at a localFormula he 207 hint207 rfl
      simpa [CNF.Clause.eval, hint207, v4894, v5047] using hc
    have v206 : a 205 = false := by
      have hc := clause_at a localFormula he 208 hint208 rfl
      simpa [CNF.Clause.eval, hint208, v4894, v5049] using hc
    have v207 : a 206 = false := by
      have hc := clause_at a localFormula he 209 hint209 rfl
      simpa [CNF.Clause.eval, hint209, v4894, v5050] using hc
    have v208 : a 207 = false := by
      have hc := clause_at a localFormula he 210 hint210 rfl
      simpa [CNF.Clause.eval, hint210, v4894, v5051] using hc
    have v209 : a 208 = false := by
      have hc := clause_at a localFormula he 211 hint211 rfl
      simpa [CNF.Clause.eval, hint211, v4894, v5052] using hc
    have v210 : a 209 = false := by
      have hc := clause_at a localFormula he 212 hint212 rfl
      simpa [CNF.Clause.eval, hint212, v4894, v5053] using hc
    have v211 : a 210 = false := by
      have hc := clause_at a localFormula he 213 hint213 rfl
      simpa [CNF.Clause.eval, hint213, v4894, v5054] using hc
    have v212 : a 211 = false := by
      have hc := clause_at a localFormula he 214 hint214 rfl
      simpa [CNF.Clause.eval, hint214, v4894, v5055] using hc
    have v213 : a 212 = false := by
      have hc := clause_at a localFormula he 215 hint215 rfl
      simpa [CNF.Clause.eval, hint215, v4894, v5056] using hc
    have v214 : a 213 = false := by
      have hc := clause_at a localFormula he 216 hint216 rfl
      simpa [CNF.Clause.eval, hint216, v4894, v5057] using hc
    have v215 : a 214 = false := by
      have hc := clause_at a localFormula he 217 hint217 rfl
      simpa [CNF.Clause.eval, hint217, v4894, v5058] using hc
    have v216 : a 215 = false := by
      have hc := clause_at a localFormula he 218 hint218 rfl
      simpa [CNF.Clause.eval, hint218, v4894, v5059] using hc
    have v217 : a 216 = false := by
      have hc := clause_at a localFormula he 219 hint219 rfl
      simpa [CNF.Clause.eval, hint219, v4894, v5060] using hc
    have v218 : a 217 = false := by
      have hc := clause_at a localFormula he 220 hint220 rfl
      simpa [CNF.Clause.eval, hint220, v4894, v5061] using hc
    have v219 : a 218 = false := by
      have hc := clause_at a localFormula he 221 hint221 rfl
      simpa [CNF.Clause.eval, hint221, v4894, v5062] using hc
    have v220 : a 219 = false := by
      have hc := clause_at a localFormula he 222 hint222 rfl
      simpa [CNF.Clause.eval, hint222, v4894, v5063] using hc
    have v1679 : a 1678 = true := by
      have hc := clause_at a localFormula he 223 hint223 rfl
      simpa [CNF.Clause.eval, hint223, v1674, v1675, v1676, v1677, v1678, v1680, v1681, v1682, v1683, v1684, v1685, v1686, v1687, v1688, v1689, v1690, v1691, v1692, v1693, v1694, v1695] using hc
    have v1 : a 0 = false := by
      have hc := clause_at a localFormula he 224 hint224 rfl
      simpa [CNF.Clause.eval, hint224, v4894, v4936] using hc
    have v2 : a 1 = false := by
      have hc := clause_at a localFormula he 225 hint225 rfl
      simpa [CNF.Clause.eval, hint225, v4894, v4937] using hc
    have v3 : a 2 = false := by
      have hc := clause_at a localFormula he 226 hint226 rfl
      simpa [CNF.Clause.eval, hint226, v4894, v4938] using hc
    have v4 : a 3 = false := by
      have hc := clause_at a localFormula he 227 hint227 rfl
      simpa [CNF.Clause.eval, hint227, v4894, v4939] using hc
    have v5 : a 4 = false := by
      have hc := clause_at a localFormula he 228 hint228 rfl
      simpa [CNF.Clause.eval, hint228, v4894, v4940] using hc
    have v6 : a 5 = false := by
      have hc := clause_at a localFormula he 229 hint229 rfl
      simpa [CNF.Clause.eval, hint229, v4894, v4941] using hc
    have v7 : a 6 = false := by
      have hc := clause_at a localFormula he 230 hint230 rfl
      simpa [CNF.Clause.eval, hint230, v4894, v4942] using hc
    have v8 : a 7 = false := by
      have hc := clause_at a localFormula he 231 hint231 rfl
      simpa [CNF.Clause.eval, hint231, v4894, v4943] using hc
    have v9 : a 8 = false := by
      have hc := clause_at a localFormula he 232 hint232 rfl
      simpa [CNF.Clause.eval, hint232, v4894, v4944] using hc
    have v10 : a 9 = false := by
      have hc := clause_at a localFormula he 233 hint233 rfl
      simpa [CNF.Clause.eval, hint233, v4894, v4945] using hc
    have v11 : a 10 = false := by
      have hc := clause_at a localFormula he 234 hint234 rfl
      simpa [CNF.Clause.eval, hint234, v4894, v4946] using hc
    have v12 : a 11 = false := by
      have hc := clause_at a localFormula he 235 hint235 rfl
      simpa [CNF.Clause.eval, hint235, v4894, v4947] using hc
    have v13 : a 12 = false := by
      have hc := clause_at a localFormula he 236 hint236 rfl
      simpa [CNF.Clause.eval, hint236, v4894, v4948] using hc
    have v14 : a 13 = false := by
      have hc := clause_at a localFormula he 237 hint237 rfl
      simpa [CNF.Clause.eval, hint237, v4894, v4949] using hc
    have v15 : a 14 = false := by
      have hc := clause_at a localFormula he 238 hint238 rfl
      simpa [CNF.Clause.eval, hint238, v4894, v4950] using hc
    have v17 : a 16 = false := by
      have hc := clause_at a localFormula he 239 hint239 rfl
      simpa [CNF.Clause.eval, hint239, v4894, v4952] using hc
    have v18 : a 17 = false := by
      have hc := clause_at a localFormula he 240 hint240 rfl
      simpa [CNF.Clause.eval, hint240, v4894, v4953] using hc
    have v19 : a 18 = false := by
      have hc := clause_at a localFormula he 241 hint241 rfl
      simpa [CNF.Clause.eval, hint241, v4894, v4954] using hc
    have v20 : a 19 = false := by
      have hc := clause_at a localFormula he 242 hint242 rfl
      simpa [CNF.Clause.eval, hint242, v4894, v4955] using hc
    have v21 : a 20 = false := by
      have hc := clause_at a localFormula he 243 hint243 rfl
      simpa [CNF.Clause.eval, hint243, v4894, v4956] using hc
    have v22 : a 21 = false := by
      have hc := clause_at a localFormula he 244 hint244 rfl
      simpa [CNF.Clause.eval, hint244, v4894, v4957] using hc
    have v3306 : a 3305 = true := by
      have hc := clause_at a localFormula he 245 hint245 rfl
      simpa [CNF.Clause.eval, hint245, v3302, v3303, v3304, v3305, v3307, v3308, v3309, v3310, v3311, v3312, v3313, v3314, v3315, v3316, v3317, v3318, v3319, v3320, v3321, v3322, v3323] using hc
    have v1521 : a 1520 = false := by
      have hc := clause_at a localFormula he 246 hint246 rfl
      simpa [CNF.Clause.eval, hint246, v5082, v5100] using hc
    have v1522 : a 1521 = false := by
      have hc := clause_at a localFormula he 247 hint247 rfl
      simpa [CNF.Clause.eval, hint247, v5082, v5101] using hc
    have v1523 : a 1522 = false := by
      have hc := clause_at a localFormula he 248 hint248 rfl
      simpa [CNF.Clause.eval, hint248, v5082, v5102] using hc
    have v1524 : a 1523 = false := by
      have hc := clause_at a localFormula he 249 hint249 rfl
      simpa [CNF.Clause.eval, hint249, v5082, v5103] using hc
    have v1525 : a 1524 = false := by
      have hc := clause_at a localFormula he 250 hint250 rfl
      simpa [CNF.Clause.eval, hint250, v5082, v5104] using hc
    have v1526 : a 1525 = false := by
      have hc := clause_at a localFormula he 251 hint251 rfl
      simpa [CNF.Clause.eval, hint251, v5082, v5105] using hc
    have v1527 : a 1526 = false := by
      have hc := clause_at a localFormula he 252 hint252 rfl
      simpa [CNF.Clause.eval, hint252, v5082, v5106] using hc
    have v1528 : a 1527 = false := by
      have hc := clause_at a localFormula he 253 hint253 rfl
      simpa [CNF.Clause.eval, hint253, v5082, v5107] using hc
    have v1529 : a 1528 = false := by
      have hc := clause_at a localFormula he 254 hint254 rfl
      simpa [CNF.Clause.eval, hint254, v5082, v5108] using hc
    have v1530 : a 1529 = false := by
      have hc := clause_at a localFormula he 255 hint255 rfl
      simpa [CNF.Clause.eval, hint255, v5082, v5109] using hc
    have v1531 : a 1530 = false := by
      have hc := clause_at a localFormula he 256 hint256 rfl
      simpa [CNF.Clause.eval, hint256, v5082, v5110] using hc
    have v1532 : a 1531 = false := by
      have hc := clause_at a localFormula he 257 hint257 rfl
      simpa [CNF.Clause.eval, hint257, v5082, v5111] using hc
    have v1533 : a 1532 = false := by
      have hc := clause_at a localFormula he 258 hint258 rfl
      simpa [CNF.Clause.eval, hint258, v5082, v5112] using hc
    have v1534 : a 1533 = false := by
      have hc := clause_at a localFormula he 259 hint259 rfl
      simpa [CNF.Clause.eval, hint259, v5082, v5113] using hc
    have v1535 : a 1534 = false := by
      have hc := clause_at a localFormula he 260 hint260 rfl
      simpa [CNF.Clause.eval, hint260, v5082, v5114] using hc
    have v1537 : a 1536 = false := by
      have hc := clause_at a localFormula he 261 hint261 rfl
      simpa [CNF.Clause.eval, hint261, v5082, v5116] using hc
    have v1538 : a 1537 = false := by
      have hc := clause_at a localFormula he 262 hint262 rfl
      simpa [CNF.Clause.eval, hint262, v5082, v5117] using hc
    have v1539 : a 1538 = false := by
      have hc := clause_at a localFormula he 263 hint263 rfl
      simpa [CNF.Clause.eval, hint263, v5082, v5118] using hc
    have v1540 : a 1539 = false := by
      have hc := clause_at a localFormula he 264 hint264 rfl
      simpa [CNF.Clause.eval, hint264, v5082, v5119] using hc
    have v1541 : a 1540 = false := by
      have hc := clause_at a localFormula he 265 hint265 rfl
      simpa [CNF.Clause.eval, hint265, v5082, v5120] using hc
    have v205 : a 204 = true := by
      have hc := clause_at a localFormula he 266 hint266 rfl
      simpa [CNF.Clause.eval, hint266, v199, v200, v201, v202, v203, v204, v206, v207, v208, v209, v210, v211, v212, v213, v214, v215, v216, v217, v218, v219, v220] using hc
    have v16 : a 15 = true := by
      have hc := clause_at a localFormula he 267 hint267 rfl
      simpa [CNF.Clause.eval, hint267, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v17, v18, v19, v20, v21, v22] using hc
    have v1536 : a 1535 = true := by
      have hc := clause_at a localFormula he 268 hint268 rfl
      simpa [CNF.Clause.eval, hint268, v1520, v1521, v1522, v1523, v1524, v1525, v1526, v1527, v1528, v1529, v1530, v1531, v1532, v1533, v1534, v1535, v1537, v1538, v1539, v1540, v1541] using hc
    have v10562 : a 10561 = true := by
      have hc := clause_at a localFormula he 269 hint269 rfl
      simpa [CNF.Clause.eval, hint269, v10234, v205] using hc
    have v10563 : a 10562 = true := by
      have hc := clause_at a localFormula he 270 hint270 rfl
      simpa [CNF.Clause.eval, hint270, v10562, v16] using hc
    have v11874 : a 11873 = true := by
      have hc := clause_at a localFormula he 271 hint271 rfl
      simpa [CNF.Clause.eval, hint271, v10563, v1679] using hc
    have v11156 : a 11155 = true := by
      have hc := clause_at a localFormula he 272 hint272 rfl
      simpa [CNF.Clause.eval, hint272, v11874, v3306] using hc
    have v11811 : a 11810 = true := by
      have hc := clause_at a localFormula he 273 hint273 rfl
      simpa [CNF.Clause.eval, hint273, v11156, v1536] using hc
    have v10736 : a 10735 = true := by
      have hc := clause_at a localFormula he 274 hint274 rfl
      simpa [CNF.Clause.eval, hint274, v11811, v1171] using hc
    have hc := clause_at a localFormula he 275 hint275 rfl
    simp [CNF.Clause.eval, hint275, v10736, v3522, v11884] at hc

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20031Direct

/-! Exact local consequence for original saved action 20035.
The original ordered hints, literal signs, and numeric variables are unchanged.
This asserts a local implication, not entailment from the initial compactCore. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20035Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedId : Nat := 20035
def savedHintIds : List Nat := [272, 9581, 9582, 9585, 9593, 10606, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 2225, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 95, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 2246, 20, 19, 126, 10641, 10643, 15041, 15042, 15767]
def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5081, true)]
def hint002 : CNF.Clause Nat := [(5047, true)]
def hint003 : CNF.Clause Nat := [(5916, true)]
def hint004 : CNF.Clause Nat := [(5946, true)]
def hint005 : CNF.Clause Nat := [(10233, true)]
def hint006 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint008 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint009 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint010 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint023 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint024 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint025 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint026 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint027 : CNF.Clause Nat := [(5041, false), (5047, false)]
def hint028 : CNF.Clause Nat := [(5042, false), (5047, false)]
def hint029 : CNF.Clause Nat := [(5043, false), (5047, false)]
def hint030 : CNF.Clause Nat := [(5044, false), (5047, false)]
def hint031 : CNF.Clause Nat := [(5045, false), (5047, false)]
def hint032 : CNF.Clause Nat := [(5046, false), (5047, false)]
def hint033 : CNF.Clause Nat := [(5047, false), (5048, false)]
def hint034 : CNF.Clause Nat := [(5047, false), (5049, false)]
def hint035 : CNF.Clause Nat := [(5047, false), (5050, false)]
def hint036 : CNF.Clause Nat := [(5047, false), (5051, false)]
def hint037 : CNF.Clause Nat := [(5047, false), (5052, false)]
def hint038 : CNF.Clause Nat := [(5047, false), (5053, false)]
def hint039 : CNF.Clause Nat := [(5047, false), (5054, false)]
def hint040 : CNF.Clause Nat := [(5047, false), (5055, false)]
def hint041 : CNF.Clause Nat := [(5047, false), (5056, false)]
def hint042 : CNF.Clause Nat := [(5047, false), (5057, false)]
def hint043 : CNF.Clause Nat := [(5047, false), (5058, false)]
def hint044 : CNF.Clause Nat := [(5047, false), (5059, false)]
def hint045 : CNF.Clause Nat := [(5047, false), (5060, false)]
def hint046 : CNF.Clause Nat := [(5047, false), (5061, false)]
def hint047 : CNF.Clause Nat := [(5047, false), (5062, false)]
def hint048 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint049 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint050 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint051 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint052 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint053 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint054 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint055 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint056 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint057 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint058 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint059 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint060 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint061 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint062 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint063 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint064 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint065 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint066 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint067 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint068 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint069 : CNF.Clause Nat := [(5907, false), (5916, false)]
def hint070 : CNF.Clause Nat := [(5908, false), (5916, false)]
def hint071 : CNF.Clause Nat := [(5909, false), (5916, false)]
def hint072 : CNF.Clause Nat := [(5910, false), (5916, false)]
def hint073 : CNF.Clause Nat := [(5911, false), (5916, false)]
def hint074 : CNF.Clause Nat := [(5912, false), (5916, false)]
def hint075 : CNF.Clause Nat := [(5913, false), (5916, false)]
def hint076 : CNF.Clause Nat := [(5914, false), (5916, false)]
def hint077 : CNF.Clause Nat := [(5915, false), (5916, false)]
def hint078 : CNF.Clause Nat := [(5916, false), (5917, false)]
def hint079 : CNF.Clause Nat := [(5916, false), (5918, false)]
def hint080 : CNF.Clause Nat := [(5916, false), (5919, false)]
def hint081 : CNF.Clause Nat := [(5916, false), (5920, false)]
def hint082 : CNF.Clause Nat := [(5916, false), (5921, false)]
def hint083 : CNF.Clause Nat := [(5916, false), (5922, false)]
def hint084 : CNF.Clause Nat := [(5916, false), (5923, false)]
def hint085 : CNF.Clause Nat := [(5916, false), (5924, false)]
def hint086 : CNF.Clause Nat := [(5916, false), (5925, false)]
def hint087 : CNF.Clause Nat := [(5916, false), (5926, false)]
def hint088 : CNF.Clause Nat := [(5916, false), (5927, false)]
def hint089 : CNF.Clause Nat := [(5916, false), (5928, false)]
def hint090 : CNF.Clause Nat := [(5929, false), (5946, false)]
def hint091 : CNF.Clause Nat := [(5930, false), (5946, false)]
def hint092 : CNF.Clause Nat := [(5931, false), (5946, false)]
def hint093 : CNF.Clause Nat := [(5932, false), (5946, false)]
def hint094 : CNF.Clause Nat := [(5933, false), (5946, false)]
def hint095 : CNF.Clause Nat := [(5934, false), (5946, false)]
def hint096 : CNF.Clause Nat := [(5935, false), (5946, false)]
def hint097 : CNF.Clause Nat := [(5936, false), (5946, false)]
def hint098 : CNF.Clause Nat := [(5937, false), (5946, false)]
def hint099 : CNF.Clause Nat := [(5938, false), (5946, false)]
def hint100 : CNF.Clause Nat := [(5939, false), (5946, false)]
def hint101 : CNF.Clause Nat := [(5940, false), (5946, false)]
def hint102 : CNF.Clause Nat := [(5941, false), (5946, false)]
def hint103 : CNF.Clause Nat := [(5942, false), (5946, false)]
def hint104 : CNF.Clause Nat := [(5943, false), (5946, false)]
def hint105 : CNF.Clause Nat := [(5944, false), (5946, false)]
def hint106 : CNF.Clause Nat := [(5945, false), (5946, false)]
def hint107 : CNF.Clause Nat := [(5946, false), (5947, false)]
def hint108 : CNF.Clause Nat := [(5946, false), (5948, false)]
def hint109 : CNF.Clause Nat := [(5946, false), (5949, false)]
def hint110 : CNF.Clause Nat := [(5946, false), (5950, false)]
def hint111 : CNF.Clause Nat := [(4893, false), (198, false), (5041, true)]
def hint112 : CNF.Clause Nat := [(4893, false), (199, false), (5042, true)]
def hint113 : CNF.Clause Nat := [(4893, false), (200, false), (5043, true)]
def hint114 : CNF.Clause Nat := [(4893, false), (201, false), (5044, true)]
def hint115 : CNF.Clause Nat := [(4893, false), (202, false), (5045, true)]
def hint116 : CNF.Clause Nat := [(4893, false), (203, false), (5046, true)]
def hint117 : CNF.Clause Nat := [(4893, false), (205, false), (5048, true)]
def hint118 : CNF.Clause Nat := [(4893, false), (206, false), (5049, true)]
def hint119 : CNF.Clause Nat := [(4893, false), (207, false), (5050, true)]
def hint120 : CNF.Clause Nat := [(4893, false), (208, false), (5051, true)]
def hint121 : CNF.Clause Nat := [(4893, false), (209, false), (5052, true)]
def hint122 : CNF.Clause Nat := [(4893, false), (210, false), (5053, true)]
def hint123 : CNF.Clause Nat := [(4893, false), (211, false), (5054, true)]
def hint124 : CNF.Clause Nat := [(4893, false), (212, false), (5055, true)]
def hint125 : CNF.Clause Nat := [(4893, false), (213, false), (5056, true)]
def hint126 : CNF.Clause Nat := [(4893, false), (214, false), (5057, true)]
def hint127 : CNF.Clause Nat := [(4893, false), (215, false), (5058, true)]
def hint128 : CNF.Clause Nat := [(4893, false), (216, false), (5059, true)]
def hint129 : CNF.Clause Nat := [(4893, false), (217, false), (5060, true)]
def hint130 : CNF.Clause Nat := [(4893, false), (218, false), (5061, true)]
def hint131 : CNF.Clause Nat := [(4893, false), (219, false), (5062, true)]
def hint132 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint133 : CNF.Clause Nat := [(4893, false), (176, false), (5907, true)]
def hint134 : CNF.Clause Nat := [(4893, false), (177, false), (5908, true)]
def hint135 : CNF.Clause Nat := [(4893, false), (178, false), (5909, true)]
def hint136 : CNF.Clause Nat := [(4893, false), (179, false), (5910, true)]
def hint137 : CNF.Clause Nat := [(4893, false), (180, false), (5911, true)]
def hint138 : CNF.Clause Nat := [(4893, false), (181, false), (5912, true)]
def hint139 : CNF.Clause Nat := [(4893, false), (182, false), (5913, true)]
def hint140 : CNF.Clause Nat := [(4893, false), (183, false), (5914, true)]
def hint141 : CNF.Clause Nat := [(4893, false), (184, false), (5915, true)]
def hint142 : CNF.Clause Nat := [(4893, false), (186, false), (5917, true)]
def hint143 : CNF.Clause Nat := [(4893, false), (187, false), (5918, true)]
def hint144 : CNF.Clause Nat := [(4893, false), (188, false), (5919, true)]
def hint145 : CNF.Clause Nat := [(4893, false), (189, false), (5920, true)]
def hint146 : CNF.Clause Nat := [(4893, false), (190, false), (5921, true)]
def hint147 : CNF.Clause Nat := [(4893, false), (191, false), (5922, true)]
def hint148 : CNF.Clause Nat := [(4893, false), (192, false), (5923, true)]
def hint149 : CNF.Clause Nat := [(4893, false), (193, false), (5924, true)]
def hint150 : CNF.Clause Nat := [(4893, false), (194, false), (5925, true)]
def hint151 : CNF.Clause Nat := [(4893, false), (195, false), (5926, true)]
def hint152 : CNF.Clause Nat := [(4893, false), (196, false), (5927, true)]
def hint153 : CNF.Clause Nat := [(4893, false), (197, false), (5928, true)]
def hint154 : CNF.Clause Nat := [(5916, false), (2355, false), (5929, true)]
def hint155 : CNF.Clause Nat := [(5916, false), (2356, false), (5930, true)]
def hint156 : CNF.Clause Nat := [(5916, false), (2357, false), (5931, true)]
def hint157 : CNF.Clause Nat := [(5916, false), (2358, false), (5932, true)]
def hint158 : CNF.Clause Nat := [(5916, false), (2359, false), (5933, true)]
def hint159 : CNF.Clause Nat := [(5916, false), (2360, false), (5934, true)]
def hint160 : CNF.Clause Nat := [(5916, false), (2361, false), (5935, true)]
def hint161 : CNF.Clause Nat := [(5916, false), (2362, false), (5936, true)]
def hint162 : CNF.Clause Nat := [(5916, false), (2363, false), (5937, true)]
def hint163 : CNF.Clause Nat := [(5916, false), (2364, false), (5938, true)]
def hint164 : CNF.Clause Nat := [(5916, false), (2365, false), (5939, true)]
def hint165 : CNF.Clause Nat := [(5916, false), (2366, false), (5940, true)]
def hint166 : CNF.Clause Nat := [(5916, false), (2367, false), (5941, true)]
def hint167 : CNF.Clause Nat := [(5916, false), (2368, false), (5942, true)]
def hint168 : CNF.Clause Nat := [(5916, false), (2369, false), (5943, true)]
def hint169 : CNF.Clause Nat := [(5916, false), (2370, false), (5944, true)]
def hint170 : CNF.Clause Nat := [(5916, false), (2371, false), (5945, true)]
def hint171 : CNF.Clause Nat := [(5916, false), (2373, false), (5947, true)]
def hint172 : CNF.Clause Nat := [(5916, false), (2374, false), (5948, true)]
def hint173 : CNF.Clause Nat := [(5916, false), (2375, false), (5949, true)]
def hint174 : CNF.Clause Nat := [(5916, false), (2376, false), (5950, true)]
def hint175 : CNF.Clause Nat := [(198, true), (199, true), (200, true), (201, true), (202, true), (203, true), (204, true), (205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true)]
def hint176 : CNF.Clause Nat := [(176, true), (177, true), (178, true), (179, true), (180, true), (181, true), (182, true), (183, true), (184, true), (185, true), (186, true), (187, true), (188, true), (189, true), (190, true), (191, true), (192, true), (193, true), (194, true), (195, true), (196, true), (197, true)]
def hint177 : CNF.Clause Nat := [(2355, true), (2356, true), (2357, true), (2358, true), (2359, true), (2360, true), (2361, true), (2362, true), (2363, true), (2364, true), (2365, true), (2366, true), (2367, true), (2368, true), (2369, true), (2370, true), (2371, true), (2372, true), (2373, true), (2374, true), (2375, true), (2376, true)]
def hint178 : CNF.Clause Nat := [(10233, false), (185, false), (10559, true)]
def hint179 : CNF.Clause Nat := [(10559, false), (204, false), (10560, true)]
def hint180 : CNF.Clause Nat := [(10560, false), (2372, false), (11807, true)]
def hint181 : CNF.Clause Nat := [(11807, false), (1678, false), (10785, true)]
def hint182 : CNF.Clause Nat := [(10785, false), (3704, false), (11887, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092, hint093, hint094, hint095, hint096, hint097, hint098, hint099, hint100, hint101, hint102, hint103, hint104, hint105, hint106, hint107, hint108, hint109, hint110, hint111, hint112, hint113, hint114, hint115, hint116, hint117, hint118, hint119, hint120, hint121, hint122, hint123, hint124, hint125, hint126, hint127, hint128, hint129, hint130, hint131, hint132, hint133, hint134, hint135, hint136, hint137, hint138, hint139, hint140, hint141, hint142, hint143, hint144, hint145, hint146, hint147, hint148, hint149, hint150, hint151, hint152, hint153, hint154, hint155, hint156, hint157, hint158, hint159, hint160, hint161, hint162, hint163, hint164, hint165, hint166, hint167, hint168, hint169, hint170, hint171, hint172, hint173, hint174, hint175, hint176, hint177, hint178, hint179, hint180, hint181, hint182]
def savedLearned : CNF.Clause Nat := [(3704, false), (11887, true)]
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
    have v3705 : a 3704 = true := by
      have hc := clause_at a localFormula he 183 [(3704, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11888 : a 11887 = false := by
      have hc := clause_at a localFormula he 184 [(11887, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v4894 : a 4893 = true := by
      have hc := clause_at a localFormula he 0 hint000 rfl
      simpa [CNF.Clause.eval, hint000] using hc
    have v5082 : a 5081 = true := by
      have hc := clause_at a localFormula he 1 hint001 rfl
      simpa [CNF.Clause.eval, hint001] using hc
    have v5048 : a 5047 = true := by
      have hc := clause_at a localFormula he 2 hint002 rfl
      simpa [CNF.Clause.eval, hint002] using hc
    have v5917 : a 5916 = true := by
      have hc := clause_at a localFormula he 3 hint003 rfl
      simpa [CNF.Clause.eval, hint003] using hc
    have v5947 : a 5946 = true := by
      have hc := clause_at a localFormula he 4 hint004 rfl
      simpa [CNF.Clause.eval, hint004] using hc
    have v10234 : a 10233 = true := by
      have hc := clause_at a localFormula he 5 hint005 rfl
      simpa [CNF.Clause.eval, hint005] using hc
    have v5077 : a 5076 = false := by
      have hc := clause_at a localFormula he 6 hint006 rfl
      simpa [CNF.Clause.eval, hint006, v5082] using hc
    have v5078 : a 5077 = false := by
      have hc := clause_at a localFormula he 7 hint007 rfl
      simpa [CNF.Clause.eval, hint007, v5082] using hc
    have v5079 : a 5078 = false := by
      have hc := clause_at a localFormula he 8 hint008 rfl
      simpa [CNF.Clause.eval, hint008, v5082] using hc
    have v5080 : a 5079 = false := by
      have hc := clause_at a localFormula he 9 hint009 rfl
      simpa [CNF.Clause.eval, hint009, v5082] using hc
    have v5081 : a 5080 = false := by
      have hc := clause_at a localFormula he 10 hint010 rfl
      simpa [CNF.Clause.eval, hint010, v5082] using hc
    have v5083 : a 5082 = false := by
      have hc := clause_at a localFormula he 11 hint011 rfl
      simpa [CNF.Clause.eval, hint011, v5082] using hc
    have v5084 : a 5083 = false := by
      have hc := clause_at a localFormula he 12 hint012 rfl
      simpa [CNF.Clause.eval, hint012, v5082] using hc
    have v5085 : a 5084 = false := by
      have hc := clause_at a localFormula he 13 hint013 rfl
      simpa [CNF.Clause.eval, hint013, v5082] using hc
    have v5086 : a 5085 = false := by
      have hc := clause_at a localFormula he 14 hint014 rfl
      simpa [CNF.Clause.eval, hint014, v5082] using hc
    have v5087 : a 5086 = false := by
      have hc := clause_at a localFormula he 15 hint015 rfl
      simpa [CNF.Clause.eval, hint015, v5082] using hc
    have v5088 : a 5087 = false := by
      have hc := clause_at a localFormula he 16 hint016 rfl
      simpa [CNF.Clause.eval, hint016, v5082] using hc
    have v5089 : a 5088 = false := by
      have hc := clause_at a localFormula he 17 hint017 rfl
      simpa [CNF.Clause.eval, hint017, v5082] using hc
    have v5090 : a 5089 = false := by
      have hc := clause_at a localFormula he 18 hint018 rfl
      simpa [CNF.Clause.eval, hint018, v5082] using hc
    have v5091 : a 5090 = false := by
      have hc := clause_at a localFormula he 19 hint019 rfl
      simpa [CNF.Clause.eval, hint019, v5082] using hc
    have v5092 : a 5091 = false := by
      have hc := clause_at a localFormula he 20 hint020 rfl
      simpa [CNF.Clause.eval, hint020, v5082] using hc
    have v5093 : a 5092 = false := by
      have hc := clause_at a localFormula he 21 hint021 rfl
      simpa [CNF.Clause.eval, hint021, v5082] using hc
    have v5094 : a 5093 = false := by
      have hc := clause_at a localFormula he 22 hint022 rfl
      simpa [CNF.Clause.eval, hint022, v5082] using hc
    have v5095 : a 5094 = false := by
      have hc := clause_at a localFormula he 23 hint023 rfl
      simpa [CNF.Clause.eval, hint023, v5082] using hc
    have v5096 : a 5095 = false := by
      have hc := clause_at a localFormula he 24 hint024 rfl
      simpa [CNF.Clause.eval, hint024, v5082] using hc
    have v5097 : a 5096 = false := by
      have hc := clause_at a localFormula he 25 hint025 rfl
      simpa [CNF.Clause.eval, hint025, v5082] using hc
    have v5098 : a 5097 = false := by
      have hc := clause_at a localFormula he 26 hint026 rfl
      simpa [CNF.Clause.eval, hint026, v5082] using hc
    have v5042 : a 5041 = false := by
      have hc := clause_at a localFormula he 27 hint027 rfl
      simpa [CNF.Clause.eval, hint027, v5048] using hc
    have v5043 : a 5042 = false := by
      have hc := clause_at a localFormula he 28 hint028 rfl
      simpa [CNF.Clause.eval, hint028, v5048] using hc
    have v5044 : a 5043 = false := by
      have hc := clause_at a localFormula he 29 hint029 rfl
      simpa [CNF.Clause.eval, hint029, v5048] using hc
    have v5045 : a 5044 = false := by
      have hc := clause_at a localFormula he 30 hint030 rfl
      simpa [CNF.Clause.eval, hint030, v5048] using hc
    have v5046 : a 5045 = false := by
      have hc := clause_at a localFormula he 31 hint031 rfl
      simpa [CNF.Clause.eval, hint031, v5048] using hc
    have v5047 : a 5046 = false := by
      have hc := clause_at a localFormula he 32 hint032 rfl
      simpa [CNF.Clause.eval, hint032, v5048] using hc
    have v5049 : a 5048 = false := by
      have hc := clause_at a localFormula he 33 hint033 rfl
      simpa [CNF.Clause.eval, hint033, v5048] using hc
    have v5050 : a 5049 = false := by
      have hc := clause_at a localFormula he 34 hint034 rfl
      simpa [CNF.Clause.eval, hint034, v5048] using hc
    have v5051 : a 5050 = false := by
      have hc := clause_at a localFormula he 35 hint035 rfl
      simpa [CNF.Clause.eval, hint035, v5048] using hc
    have v5052 : a 5051 = false := by
      have hc := clause_at a localFormula he 36 hint036 rfl
      simpa [CNF.Clause.eval, hint036, v5048] using hc
    have v5053 : a 5052 = false := by
      have hc := clause_at a localFormula he 37 hint037 rfl
      simpa [CNF.Clause.eval, hint037, v5048] using hc
    have v5054 : a 5053 = false := by
      have hc := clause_at a localFormula he 38 hint038 rfl
      simpa [CNF.Clause.eval, hint038, v5048] using hc
    have v5055 : a 5054 = false := by
      have hc := clause_at a localFormula he 39 hint039 rfl
      simpa [CNF.Clause.eval, hint039, v5048] using hc
    have v5056 : a 5055 = false := by
      have hc := clause_at a localFormula he 40 hint040 rfl
      simpa [CNF.Clause.eval, hint040, v5048] using hc
    have v5057 : a 5056 = false := by
      have hc := clause_at a localFormula he 41 hint041 rfl
      simpa [CNF.Clause.eval, hint041, v5048] using hc
    have v5058 : a 5057 = false := by
      have hc := clause_at a localFormula he 42 hint042 rfl
      simpa [CNF.Clause.eval, hint042, v5048] using hc
    have v5059 : a 5058 = false := by
      have hc := clause_at a localFormula he 43 hint043 rfl
      simpa [CNF.Clause.eval, hint043, v5048] using hc
    have v5060 : a 5059 = false := by
      have hc := clause_at a localFormula he 44 hint044 rfl
      simpa [CNF.Clause.eval, hint044, v5048] using hc
    have v5061 : a 5060 = false := by
      have hc := clause_at a localFormula he 45 hint045 rfl
      simpa [CNF.Clause.eval, hint045, v5048] using hc
    have v5062 : a 5061 = false := by
      have hc := clause_at a localFormula he 46 hint046 rfl
      simpa [CNF.Clause.eval, hint046, v5048] using hc
    have v5063 : a 5062 = false := by
      have hc := clause_at a localFormula he 47 hint047 rfl
      simpa [CNF.Clause.eval, hint047, v5048] using hc
    have v1674 : a 1673 = false := by
      have hc := clause_at a localFormula he 48 hint048 rfl
      simpa [CNF.Clause.eval, hint048, v5048, v5077] using hc
    have v1675 : a 1674 = false := by
      have hc := clause_at a localFormula he 49 hint049 rfl
      simpa [CNF.Clause.eval, hint049, v5048, v5078] using hc
    have v1676 : a 1675 = false := by
      have hc := clause_at a localFormula he 50 hint050 rfl
      simpa [CNF.Clause.eval, hint050, v5048, v5079] using hc
    have v1677 : a 1676 = false := by
      have hc := clause_at a localFormula he 51 hint051 rfl
      simpa [CNF.Clause.eval, hint051, v5048, v5080] using hc
    have v1678 : a 1677 = false := by
      have hc := clause_at a localFormula he 52 hint052 rfl
      simpa [CNF.Clause.eval, hint052, v5048, v5081] using hc
    have v1695 : a 1694 = false := by
      have hc := clause_at a localFormula he 53 hint053 rfl
      simpa [CNF.Clause.eval, hint053, v5048, v5098] using hc
    have v1680 : a 1679 = false := by
      have hc := clause_at a localFormula he 54 hint054 rfl
      simpa [CNF.Clause.eval, hint054, v5048, v5083] using hc
    have v1681 : a 1680 = false := by
      have hc := clause_at a localFormula he 55 hint055 rfl
      simpa [CNF.Clause.eval, hint055, v5048, v5084] using hc
    have v1682 : a 1681 = false := by
      have hc := clause_at a localFormula he 56 hint056 rfl
      simpa [CNF.Clause.eval, hint056, v5048, v5085] using hc
    have v1683 : a 1682 = false := by
      have hc := clause_at a localFormula he 57 hint057 rfl
      simpa [CNF.Clause.eval, hint057, v5048, v5086] using hc
    have v1684 : a 1683 = false := by
      have hc := clause_at a localFormula he 58 hint058 rfl
      simpa [CNF.Clause.eval, hint058, v5048, v5087] using hc
    have v1685 : a 1684 = false := by
      have hc := clause_at a localFormula he 59 hint059 rfl
      simpa [CNF.Clause.eval, hint059, v5048, v5088] using hc
    have v1686 : a 1685 = false := by
      have hc := clause_at a localFormula he 60 hint060 rfl
      simpa [CNF.Clause.eval, hint060, v5048, v5089] using hc
    have v1687 : a 1686 = false := by
      have hc := clause_at a localFormula he 61 hint061 rfl
      simpa [CNF.Clause.eval, hint061, v5048, v5090] using hc
    have v1688 : a 1687 = false := by
      have hc := clause_at a localFormula he 62 hint062 rfl
      simpa [CNF.Clause.eval, hint062, v5048, v5091] using hc
    have v1689 : a 1688 = false := by
      have hc := clause_at a localFormula he 63 hint063 rfl
      simpa [CNF.Clause.eval, hint063, v5048, v5092] using hc
    have v1690 : a 1689 = false := by
      have hc := clause_at a localFormula he 64 hint064 rfl
      simpa [CNF.Clause.eval, hint064, v5048, v5093] using hc
    have v1691 : a 1690 = false := by
      have hc := clause_at a localFormula he 65 hint065 rfl
      simpa [CNF.Clause.eval, hint065, v5048, v5094] using hc
    have v1692 : a 1691 = false := by
      have hc := clause_at a localFormula he 66 hint066 rfl
      simpa [CNF.Clause.eval, hint066, v5048, v5095] using hc
    have v1693 : a 1692 = false := by
      have hc := clause_at a localFormula he 67 hint067 rfl
      simpa [CNF.Clause.eval, hint067, v5048, v5096] using hc
    have v1694 : a 1693 = false := by
      have hc := clause_at a localFormula he 68 hint068 rfl
      simpa [CNF.Clause.eval, hint068, v5048, v5097] using hc
    have v5908 : a 5907 = false := by
      have hc := clause_at a localFormula he 69 hint069 rfl
      simpa [CNF.Clause.eval, hint069, v5917] using hc
    have v5909 : a 5908 = false := by
      have hc := clause_at a localFormula he 70 hint070 rfl
      simpa [CNF.Clause.eval, hint070, v5917] using hc
    have v5910 : a 5909 = false := by
      have hc := clause_at a localFormula he 71 hint071 rfl
      simpa [CNF.Clause.eval, hint071, v5917] using hc
    have v5911 : a 5910 = false := by
      have hc := clause_at a localFormula he 72 hint072 rfl
      simpa [CNF.Clause.eval, hint072, v5917] using hc
    have v5912 : a 5911 = false := by
      have hc := clause_at a localFormula he 73 hint073 rfl
      simpa [CNF.Clause.eval, hint073, v5917] using hc
    have v5913 : a 5912 = false := by
      have hc := clause_at a localFormula he 74 hint074 rfl
      simpa [CNF.Clause.eval, hint074, v5917] using hc
    have v5914 : a 5913 = false := by
      have hc := clause_at a localFormula he 75 hint075 rfl
      simpa [CNF.Clause.eval, hint075, v5917] using hc
    have v5915 : a 5914 = false := by
      have hc := clause_at a localFormula he 76 hint076 rfl
      simpa [CNF.Clause.eval, hint076, v5917] using hc
    have v5916 : a 5915 = false := by
      have hc := clause_at a localFormula he 77 hint077 rfl
      simpa [CNF.Clause.eval, hint077, v5917] using hc
    have v5918 : a 5917 = false := by
      have hc := clause_at a localFormula he 78 hint078 rfl
      simpa [CNF.Clause.eval, hint078, v5917] using hc
    have v5919 : a 5918 = false := by
      have hc := clause_at a localFormula he 79 hint079 rfl
      simpa [CNF.Clause.eval, hint079, v5917] using hc
    have v5920 : a 5919 = false := by
      have hc := clause_at a localFormula he 80 hint080 rfl
      simpa [CNF.Clause.eval, hint080, v5917] using hc
    have v5921 : a 5920 = false := by
      have hc := clause_at a localFormula he 81 hint081 rfl
      simpa [CNF.Clause.eval, hint081, v5917] using hc
    have v5922 : a 5921 = false := by
      have hc := clause_at a localFormula he 82 hint082 rfl
      simpa [CNF.Clause.eval, hint082, v5917] using hc
    have v5923 : a 5922 = false := by
      have hc := clause_at a localFormula he 83 hint083 rfl
      simpa [CNF.Clause.eval, hint083, v5917] using hc
    have v5924 : a 5923 = false := by
      have hc := clause_at a localFormula he 84 hint084 rfl
      simpa [CNF.Clause.eval, hint084, v5917] using hc
    have v5925 : a 5924 = false := by
      have hc := clause_at a localFormula he 85 hint085 rfl
      simpa [CNF.Clause.eval, hint085, v5917] using hc
    have v5926 : a 5925 = false := by
      have hc := clause_at a localFormula he 86 hint086 rfl
      simpa [CNF.Clause.eval, hint086, v5917] using hc
    have v5927 : a 5926 = false := by
      have hc := clause_at a localFormula he 87 hint087 rfl
      simpa [CNF.Clause.eval, hint087, v5917] using hc
    have v5928 : a 5927 = false := by
      have hc := clause_at a localFormula he 88 hint088 rfl
      simpa [CNF.Clause.eval, hint088, v5917] using hc
    have v5929 : a 5928 = false := by
      have hc := clause_at a localFormula he 89 hint089 rfl
      simpa [CNF.Clause.eval, hint089, v5917] using hc
    have v5930 : a 5929 = false := by
      have hc := clause_at a localFormula he 90 hint090 rfl
      simpa [CNF.Clause.eval, hint090, v5947] using hc
    have v5931 : a 5930 = false := by
      have hc := clause_at a localFormula he 91 hint091 rfl
      simpa [CNF.Clause.eval, hint091, v5947] using hc
    have v5932 : a 5931 = false := by
      have hc := clause_at a localFormula he 92 hint092 rfl
      simpa [CNF.Clause.eval, hint092, v5947] using hc
    have v5933 : a 5932 = false := by
      have hc := clause_at a localFormula he 93 hint093 rfl
      simpa [CNF.Clause.eval, hint093, v5947] using hc
    have v5934 : a 5933 = false := by
      have hc := clause_at a localFormula he 94 hint094 rfl
      simpa [CNF.Clause.eval, hint094, v5947] using hc
    have v5935 : a 5934 = false := by
      have hc := clause_at a localFormula he 95 hint095 rfl
      simpa [CNF.Clause.eval, hint095, v5947] using hc
    have v5936 : a 5935 = false := by
      have hc := clause_at a localFormula he 96 hint096 rfl
      simpa [CNF.Clause.eval, hint096, v5947] using hc
    have v5937 : a 5936 = false := by
      have hc := clause_at a localFormula he 97 hint097 rfl
      simpa [CNF.Clause.eval, hint097, v5947] using hc
    have v5938 : a 5937 = false := by
      have hc := clause_at a localFormula he 98 hint098 rfl
      simpa [CNF.Clause.eval, hint098, v5947] using hc
    have v5939 : a 5938 = false := by
      have hc := clause_at a localFormula he 99 hint099 rfl
      simpa [CNF.Clause.eval, hint099, v5947] using hc
    have v5940 : a 5939 = false := by
      have hc := clause_at a localFormula he 100 hint100 rfl
      simpa [CNF.Clause.eval, hint100, v5947] using hc
    have v5941 : a 5940 = false := by
      have hc := clause_at a localFormula he 101 hint101 rfl
      simpa [CNF.Clause.eval, hint101, v5947] using hc
    have v5942 : a 5941 = false := by
      have hc := clause_at a localFormula he 102 hint102 rfl
      simpa [CNF.Clause.eval, hint102, v5947] using hc
    have v5943 : a 5942 = false := by
      have hc := clause_at a localFormula he 103 hint103 rfl
      simpa [CNF.Clause.eval, hint103, v5947] using hc
    have v5944 : a 5943 = false := by
      have hc := clause_at a localFormula he 104 hint104 rfl
      simpa [CNF.Clause.eval, hint104, v5947] using hc
    have v5945 : a 5944 = false := by
      have hc := clause_at a localFormula he 105 hint105 rfl
      simpa [CNF.Clause.eval, hint105, v5947] using hc
    have v5946 : a 5945 = false := by
      have hc := clause_at a localFormula he 106 hint106 rfl
      simpa [CNF.Clause.eval, hint106, v5947] using hc
    have v5948 : a 5947 = false := by
      have hc := clause_at a localFormula he 107 hint107 rfl
      simpa [CNF.Clause.eval, hint107, v5947] using hc
    have v5949 : a 5948 = false := by
      have hc := clause_at a localFormula he 108 hint108 rfl
      simpa [CNF.Clause.eval, hint108, v5947] using hc
    have v5950 : a 5949 = false := by
      have hc := clause_at a localFormula he 109 hint109 rfl
      simpa [CNF.Clause.eval, hint109, v5947] using hc
    have v5951 : a 5950 = false := by
      have hc := clause_at a localFormula he 110 hint110 rfl
      simpa [CNF.Clause.eval, hint110, v5947] using hc
    have v199 : a 198 = false := by
      have hc := clause_at a localFormula he 111 hint111 rfl
      simpa [CNF.Clause.eval, hint111, v4894, v5042] using hc
    have v200 : a 199 = false := by
      have hc := clause_at a localFormula he 112 hint112 rfl
      simpa [CNF.Clause.eval, hint112, v4894, v5043] using hc
    have v201 : a 200 = false := by
      have hc := clause_at a localFormula he 113 hint113 rfl
      simpa [CNF.Clause.eval, hint113, v4894, v5044] using hc
    have v202 : a 201 = false := by
      have hc := clause_at a localFormula he 114 hint114 rfl
      simpa [CNF.Clause.eval, hint114, v4894, v5045] using hc
    have v203 : a 202 = false := by
      have hc := clause_at a localFormula he 115 hint115 rfl
      simpa [CNF.Clause.eval, hint115, v4894, v5046] using hc
    have v204 : a 203 = false := by
      have hc := clause_at a localFormula he 116 hint116 rfl
      simpa [CNF.Clause.eval, hint116, v4894, v5047] using hc
    have v206 : a 205 = false := by
      have hc := clause_at a localFormula he 117 hint117 rfl
      simpa [CNF.Clause.eval, hint117, v4894, v5049] using hc
    have v207 : a 206 = false := by
      have hc := clause_at a localFormula he 118 hint118 rfl
      simpa [CNF.Clause.eval, hint118, v4894, v5050] using hc
    have v208 : a 207 = false := by
      have hc := clause_at a localFormula he 119 hint119 rfl
      simpa [CNF.Clause.eval, hint119, v4894, v5051] using hc
    have v209 : a 208 = false := by
      have hc := clause_at a localFormula he 120 hint120 rfl
      simpa [CNF.Clause.eval, hint120, v4894, v5052] using hc
    have v210 : a 209 = false := by
      have hc := clause_at a localFormula he 121 hint121 rfl
      simpa [CNF.Clause.eval, hint121, v4894, v5053] using hc
    have v211 : a 210 = false := by
      have hc := clause_at a localFormula he 122 hint122 rfl
      simpa [CNF.Clause.eval, hint122, v4894, v5054] using hc
    have v212 : a 211 = false := by
      have hc := clause_at a localFormula he 123 hint123 rfl
      simpa [CNF.Clause.eval, hint123, v4894, v5055] using hc
    have v213 : a 212 = false := by
      have hc := clause_at a localFormula he 124 hint124 rfl
      simpa [CNF.Clause.eval, hint124, v4894, v5056] using hc
    have v214 : a 213 = false := by
      have hc := clause_at a localFormula he 125 hint125 rfl
      simpa [CNF.Clause.eval, hint125, v4894, v5057] using hc
    have v215 : a 214 = false := by
      have hc := clause_at a localFormula he 126 hint126 rfl
      simpa [CNF.Clause.eval, hint126, v4894, v5058] using hc
    have v216 : a 215 = false := by
      have hc := clause_at a localFormula he 127 hint127 rfl
      simpa [CNF.Clause.eval, hint127, v4894, v5059] using hc
    have v217 : a 216 = false := by
      have hc := clause_at a localFormula he 128 hint128 rfl
      simpa [CNF.Clause.eval, hint128, v4894, v5060] using hc
    have v218 : a 217 = false := by
      have hc := clause_at a localFormula he 129 hint129 rfl
      simpa [CNF.Clause.eval, hint129, v4894, v5061] using hc
    have v219 : a 218 = false := by
      have hc := clause_at a localFormula he 130 hint130 rfl
      simpa [CNF.Clause.eval, hint130, v4894, v5062] using hc
    have v220 : a 219 = false := by
      have hc := clause_at a localFormula he 131 hint131 rfl
      simpa [CNF.Clause.eval, hint131, v4894, v5063] using hc
    have v1679 : a 1678 = true := by
      have hc := clause_at a localFormula he 132 hint132 rfl
      simpa [CNF.Clause.eval, hint132, v1674, v1675, v1676, v1677, v1678, v1680, v1681, v1682, v1683, v1684, v1685, v1686, v1687, v1688, v1689, v1690, v1691, v1692, v1693, v1694, v1695] using hc
    have v177 : a 176 = false := by
      have hc := clause_at a localFormula he 133 hint133 rfl
      simpa [CNF.Clause.eval, hint133, v4894, v5908] using hc
    have v178 : a 177 = false := by
      have hc := clause_at a localFormula he 134 hint134 rfl
      simpa [CNF.Clause.eval, hint134, v4894, v5909] using hc
    have v179 : a 178 = false := by
      have hc := clause_at a localFormula he 135 hint135 rfl
      simpa [CNF.Clause.eval, hint135, v4894, v5910] using hc
    have v180 : a 179 = false := by
      have hc := clause_at a localFormula he 136 hint136 rfl
      simpa [CNF.Clause.eval, hint136, v4894, v5911] using hc
    have v181 : a 180 = false := by
      have hc := clause_at a localFormula he 137 hint137 rfl
      simpa [CNF.Clause.eval, hint137, v4894, v5912] using hc
    have v182 : a 181 = false := by
      have hc := clause_at a localFormula he 138 hint138 rfl
      simpa [CNF.Clause.eval, hint138, v4894, v5913] using hc
    have v183 : a 182 = false := by
      have hc := clause_at a localFormula he 139 hint139 rfl
      simpa [CNF.Clause.eval, hint139, v4894, v5914] using hc
    have v184 : a 183 = false := by
      have hc := clause_at a localFormula he 140 hint140 rfl
      simpa [CNF.Clause.eval, hint140, v4894, v5915] using hc
    have v185 : a 184 = false := by
      have hc := clause_at a localFormula he 141 hint141 rfl
      simpa [CNF.Clause.eval, hint141, v4894, v5916] using hc
    have v187 : a 186 = false := by
      have hc := clause_at a localFormula he 142 hint142 rfl
      simpa [CNF.Clause.eval, hint142, v4894, v5918] using hc
    have v188 : a 187 = false := by
      have hc := clause_at a localFormula he 143 hint143 rfl
      simpa [CNF.Clause.eval, hint143, v4894, v5919] using hc
    have v189 : a 188 = false := by
      have hc := clause_at a localFormula he 144 hint144 rfl
      simpa [CNF.Clause.eval, hint144, v4894, v5920] using hc
    have v190 : a 189 = false := by
      have hc := clause_at a localFormula he 145 hint145 rfl
      simpa [CNF.Clause.eval, hint145, v4894, v5921] using hc
    have v191 : a 190 = false := by
      have hc := clause_at a localFormula he 146 hint146 rfl
      simpa [CNF.Clause.eval, hint146, v4894, v5922] using hc
    have v192 : a 191 = false := by
      have hc := clause_at a localFormula he 147 hint147 rfl
      simpa [CNF.Clause.eval, hint147, v4894, v5923] using hc
    have v193 : a 192 = false := by
      have hc := clause_at a localFormula he 148 hint148 rfl
      simpa [CNF.Clause.eval, hint148, v4894, v5924] using hc
    have v194 : a 193 = false := by
      have hc := clause_at a localFormula he 149 hint149 rfl
      simpa [CNF.Clause.eval, hint149, v4894, v5925] using hc
    have v195 : a 194 = false := by
      have hc := clause_at a localFormula he 150 hint150 rfl
      simpa [CNF.Clause.eval, hint150, v4894, v5926] using hc
    have v196 : a 195 = false := by
      have hc := clause_at a localFormula he 151 hint151 rfl
      simpa [CNF.Clause.eval, hint151, v4894, v5927] using hc
    have v197 : a 196 = false := by
      have hc := clause_at a localFormula he 152 hint152 rfl
      simpa [CNF.Clause.eval, hint152, v4894, v5928] using hc
    have v198 : a 197 = false := by
      have hc := clause_at a localFormula he 153 hint153 rfl
      simpa [CNF.Clause.eval, hint153, v4894, v5929] using hc
    have v2356 : a 2355 = false := by
      have hc := clause_at a localFormula he 154 hint154 rfl
      simpa [CNF.Clause.eval, hint154, v5917, v5930] using hc
    have v2357 : a 2356 = false := by
      have hc := clause_at a localFormula he 155 hint155 rfl
      simpa [CNF.Clause.eval, hint155, v5917, v5931] using hc
    have v2358 : a 2357 = false := by
      have hc := clause_at a localFormula he 156 hint156 rfl
      simpa [CNF.Clause.eval, hint156, v5917, v5932] using hc
    have v2359 : a 2358 = false := by
      have hc := clause_at a localFormula he 157 hint157 rfl
      simpa [CNF.Clause.eval, hint157, v5917, v5933] using hc
    have v2360 : a 2359 = false := by
      have hc := clause_at a localFormula he 158 hint158 rfl
      simpa [CNF.Clause.eval, hint158, v5917, v5934] using hc
    have v2361 : a 2360 = false := by
      have hc := clause_at a localFormula he 159 hint159 rfl
      simpa [CNF.Clause.eval, hint159, v5917, v5935] using hc
    have v2362 : a 2361 = false := by
      have hc := clause_at a localFormula he 160 hint160 rfl
      simpa [CNF.Clause.eval, hint160, v5917, v5936] using hc
    have v2363 : a 2362 = false := by
      have hc := clause_at a localFormula he 161 hint161 rfl
      simpa [CNF.Clause.eval, hint161, v5917, v5937] using hc
    have v2364 : a 2363 = false := by
      have hc := clause_at a localFormula he 162 hint162 rfl
      simpa [CNF.Clause.eval, hint162, v5917, v5938] using hc
    have v2365 : a 2364 = false := by
      have hc := clause_at a localFormula he 163 hint163 rfl
      simpa [CNF.Clause.eval, hint163, v5917, v5939] using hc
    have v2366 : a 2365 = false := by
      have hc := clause_at a localFormula he 164 hint164 rfl
      simpa [CNF.Clause.eval, hint164, v5917, v5940] using hc
    have v2367 : a 2366 = false := by
      have hc := clause_at a localFormula he 165 hint165 rfl
      simpa [CNF.Clause.eval, hint165, v5917, v5941] using hc
    have v2368 : a 2367 = false := by
      have hc := clause_at a localFormula he 166 hint166 rfl
      simpa [CNF.Clause.eval, hint166, v5917, v5942] using hc
    have v2369 : a 2368 = false := by
      have hc := clause_at a localFormula he 167 hint167 rfl
      simpa [CNF.Clause.eval, hint167, v5917, v5943] using hc
    have v2370 : a 2369 = false := by
      have hc := clause_at a localFormula he 168 hint168 rfl
      simpa [CNF.Clause.eval, hint168, v5917, v5944] using hc
    have v2371 : a 2370 = false := by
      have hc := clause_at a localFormula he 169 hint169 rfl
      simpa [CNF.Clause.eval, hint169, v5917, v5945] using hc
    have v2372 : a 2371 = false := by
      have hc := clause_at a localFormula he 170 hint170 rfl
      simpa [CNF.Clause.eval, hint170, v5917, v5946] using hc
    have v2374 : a 2373 = false := by
      have hc := clause_at a localFormula he 171 hint171 rfl
      simpa [CNF.Clause.eval, hint171, v5917, v5948] using hc
    have v2375 : a 2374 = false := by
      have hc := clause_at a localFormula he 172 hint172 rfl
      simpa [CNF.Clause.eval, hint172, v5917, v5949] using hc
    have v2376 : a 2375 = false := by
      have hc := clause_at a localFormula he 173 hint173 rfl
      simpa [CNF.Clause.eval, hint173, v5917, v5950] using hc
    have v2377 : a 2376 = false := by
      have hc := clause_at a localFormula he 174 hint174 rfl
      simpa [CNF.Clause.eval, hint174, v5917, v5951] using hc
    have v205 : a 204 = true := by
      have hc := clause_at a localFormula he 175 hint175 rfl
      simpa [CNF.Clause.eval, hint175, v199, v200, v201, v202, v203, v204, v206, v207, v208, v209, v210, v211, v212, v213, v214, v215, v216, v217, v218, v219, v220] using hc
    have v186 : a 185 = true := by
      have hc := clause_at a localFormula he 176 hint176 rfl
      simpa [CNF.Clause.eval, hint176, v177, v178, v179, v180, v181, v182, v183, v184, v185, v187, v188, v189, v190, v191, v192, v193, v194, v195, v196, v197, v198] using hc
    have v2373 : a 2372 = true := by
      have hc := clause_at a localFormula he 177 hint177 rfl
      simpa [CNF.Clause.eval, hint177, v2356, v2357, v2358, v2359, v2360, v2361, v2362, v2363, v2364, v2365, v2366, v2367, v2368, v2369, v2370, v2371, v2372, v2374, v2375, v2376, v2377] using hc
    have v10560 : a 10559 = true := by
      have hc := clause_at a localFormula he 178 hint178 rfl
      simpa [CNF.Clause.eval, hint178, v10234, v186] using hc
    have v10561 : a 10560 = true := by
      have hc := clause_at a localFormula he 179 hint179 rfl
      simpa [CNF.Clause.eval, hint179, v10560, v205] using hc
    have v11808 : a 11807 = true := by
      have hc := clause_at a localFormula he 180 hint180 rfl
      simpa [CNF.Clause.eval, hint180, v10561, v2373] using hc
    have v10786 : a 10785 = true := by
      have hc := clause_at a localFormula he 181 hint181 rfl
      simpa [CNF.Clause.eval, hint181, v11808, v1679] using hc
    have hc := clause_at a localFormula he 182 hint182 rfl
    simp [CNF.Clause.eval, hint182, v10786, v3705, v11888] at hc

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep20035Direct
