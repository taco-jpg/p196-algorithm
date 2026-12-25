import P196.FoldedDFAMonitor.Native22Refutation.SavedRup20282Literal

/-! The exact original saved20290 local formula:186 ordered initial hints
and two negated learned literals. The accepted20282 theorem is reused
through one fixed variable map. The missing donor unit follows directly
from original clauses9270,9271,9584; all other donor clauses are retained.
No SAT/RUP checker or repeated accepted literal proof is used. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20290Literal
open Std.Sat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def literalFormula : CNF Nat :=
  [[(4893, true)],
   [(10092, false)],
   [(5301, true)],
   [(5977, true)],
   [(5916, true)],
   [(5326, true)],
   [(5946, true)],
   [(10233, true)],
   [(5294, false), (5301, false)],
   [(5295, false), (5301, false)],
   [(5296, false), (5301, false)],
   [(5297, false), (5301, false)],
   [(5298, false), (5301, false)],
   [(5299, false), (5301, false)],
   [(5300, false), (5301, false)],
   [(5301, false), (5302, false)],
   [(5301, false), (5303, false)],
   [(5301, false), (5304, false)],
   [(5301, false), (5305, false)],
   [(5301, false), (5306, false)],
   [(5301, false), (5307, false)],
   [(5301, false), (5308, false)],
   [(5301, false), (5309, false)],
   [(5301, false), (5310, false)],
   [(5301, false), (5311, false)],
   [(5301, false), (5312, false)],
   [(5301, false), (5313, false)],
   [(5301, false), (5314, false)],
   [(5301, false), (5315, false)],
   [(5977, false), (10092, true), (5027, false)],
   [(5907, false), (5916, false)],
   [(5908, false), (5916, false)],
   [(5909, false), (5916, false)],
   [(5910, false), (5916, false)],
   [(5911, false), (5916, false)],
   [(5912, false), (5916, false)],
   [(5913, false), (5916, false)],
   [(5914, false), (5916, false)],
   [(5915, false), (5916, false)],
   [(5916, false), (5917, false)],
   [(5916, false), (5918, false)],
   [(5916, false), (5919, false)],
   [(5916, false), (5920, false)],
   [(5916, false), (5921, false)],
   [(5916, false), (5922, false)],
   [(5916, false), (5923, false)],
   [(5916, false), (5924, false)],
   [(5916, false), (5925, false)],
   [(5916, false), (5926, false)],
   [(5916, false), (5927, false)],
   [(5916, false), (5928, false)],
   [(5316, false), (5326, false)],
   [(5317, false), (5326, false)],
   [(5318, false), (5326, false)],
   [(5319, false), (5326, false)],
   [(5320, false), (5326, false)],
   [(5321, false), (5326, false)],
   [(5322, false), (5326, false)],
   [(5323, false), (5326, false)],
   [(5324, false), (5326, false)],
   [(5325, false), (5326, false)],
   [(5326, false), (5327, false)],
   [(5326, false), (5328, false)],
   [(5326, false), (5329, false)],
   [(5326, false), (5330, false)],
   [(5326, false), (5331, false)],
   [(5326, false), (5332, false)],
   [(5326, false), (5333, false)],
   [(5326, false), (5334, false)],
   [(5326, false), (5335, false)],
   [(5326, false), (5336, false)],
   [(5326, false), (5337, false)],
   [(5929, false), (5946, false)],
   [(5930, false), (5946, false)],
   [(5931, false), (5946, false)],
   [(5932, false), (5946, false)],
   [(5933, false), (5946, false)],
   [(5934, false), (5946, false)],
   [(5935, false), (5946, false)],
   [(5936, false), (5946, false)],
   [(5937, false), (5946, false)],
   [(5938, false), (5946, false)],
   [(5939, false), (5946, false)],
   [(5940, false), (5946, false)],
   [(5941, false), (5946, false)],
   [(5942, false), (5946, false)],
   [(5943, false), (5946, false)],
   [(5944, false), (5946, false)],
   [(5945, false), (5946, false)],
   [(5946, false), (5947, false)],
   [(5946, false), (5948, false)],
   [(5946, false), (5949, false)],
   [(5946, false), (5950, false)],
   [(4893, false), (330, false), (5294, true)],
   [(4893, false), (331, false), (5295, true)],
   [(4893, false), (332, false), (5296, true)],
   [(4893, false), (333, false), (5297, true)],
   [(4893, false), (334, false), (5298, true)],
   [(4893, false), (335, false), (5299, true)],
   [(4893, false), (336, false), (5300, true)],
   [(4893, false), (338, false), (5302, true)],
   [(4893, false), (339, false), (5303, true)],
   [(4893, false), (340, false), (5304, true)],
   [(4893, false), (341, false), (5305, true)],
   [(4893, false), (342, false), (5306, true)],
   [(4893, false), (343, false), (5307, true)],
   [(4893, false), (344, false), (5308, true)],
   [(4893, false), (345, false), (5309, true)],
   [(4893, false), (346, false), (5310, true)],
   [(4893, false), (347, false), (5311, true)],
   [(4893, false), (348, false), (5312, true)],
   [(4893, false), (349, false), (5313, true)],
   [(4893, false), (350, false), (5314, true)],
   [(4893, false), (351, false), (5315, true)],
   [(4893, false), (176, false), (5907, true)],
   [(4893, false), (177, false), (5908, true)],
   [(4893, false), (178, false), (5909, true)],
   [(4893, false), (179, false), (5910, true)],
   [(4893, false), (180, false), (5911, true)],
   [(4893, false), (181, false), (5912, true)],
   [(4893, false), (182, false), (5913, true)],
   [(4893, false), (183, false), (5914, true)],
   [(4893, false), (184, false), (5915, true)],
   [(4893, false), (186, false), (5917, true)],
   [(4893, false), (187, false), (5918, true)],
   [(4893, false), (188, false), (5919, true)],
   [(4893, false), (189, false), (5920, true)],
   [(4893, false), (190, false), (5921, true)],
   [(4893, false), (191, false), (5922, true)],
   [(4893, false), (192, false), (5923, true)],
   [(4893, false), (193, false), (5924, true)],
   [(4893, false), (194, false), (5925, true)],
   [(4893, false), (195, false), (5926, true)],
   [(4893, false), (196, false), (5927, true)],
   [(4893, false), (197, false), (5928, true)],
   [(5301, false), (1893, false), (5316, true)],
   [(5301, false), (1894, false), (5317, true)],
   [(5301, false), (1895, false), (5318, true)],
   [(5301, false), (1896, false), (5319, true)],
   [(5301, false), (1897, false), (5320, true)],
   [(5301, false), (1898, false), (5321, true)],
   [(5301, false), (1899, false), (5322, true)],
   [(5301, false), (1900, false), (5323, true)],
   [(5301, false), (1901, false), (5324, true)],
   [(5301, false), (1902, false), (5325, true)],
   [(5301, false), (1904, false), (5327, true)],
   [(5301, false), (1905, false), (5328, true)],
   [(5301, false), (1906, false), (5329, true)],
   [(5301, false), (1907, false), (5330, true)],
   [(5301, false), (1908, false), (5331, true)],
   [(5301, false), (1909, false), (5332, true)],
   [(5301, false), (1910, false), (5333, true)],
   [(5301, false), (1911, false), (5334, true)],
   [(5301, false), (1912, false), (5335, true)],
   [(5301, false), (1913, false), (5336, true)],
   [(5301, false), (1914, false), (5337, true)],
   [(5916, false), (2355, false), (5929, true)],
   [(5916, false), (2356, false), (5930, true)],
   [(5916, false), (2357, false), (5931, true)],
   [(5916, false), (2358, false), (5932, true)],
   [(5916, false), (2359, false), (5933, true)],
   [(5916, false), (2360, false), (5934, true)],
   [(5916, false), (2361, false), (5935, true)],
   [(5916, false), (2362, false), (5936, true)],
   [(5916, false), (2363, false), (5937, true)],
   [(5916, false), (2364, false), (5938, true)],
   [(5916, false), (2365, false), (5939, true)],
   [(5916, false), (2366, false), (5940, true)],
   [(5916, false), (2367, false), (5941, true)],
   [(5916, false), (2368, false), (5942, true)],
   [(5916, false), (2369, false), (5943, true)],
   [(5916, false), (2370, false), (5944, true)],
   [(5916, false), (2371, false), (5945, true)],
   [(5916, false), (2373, false), (5947, true)],
   [(5916, false), (2374, false), (5948, true)],
   [(5916, false), (2375, false), (5949, true)],
   [(5916, false), (2376, false), (5950, true)],
   [(330, true), (331, true), (332, true), (333, true), (334, true), (335, true), (336, true), (337, true), (338, true), (339, true), (340, true), (341, true), (342, true), (343, true), (344, true), (345, true), (346, true), (347, true), (348, true), (349, true), (350, true), (351, true)],
   [(176, true), (177, true), (178, true), (179, true), (180, true), (181, true), (182, true), (183, true), (184, true), (185, true), (186, true), (187, true), (188, true), (189, true), (190, true), (191, true), (192, true), (193, true), (194, true), (195, true), (196, true), (197, true)],
   [(1893, true), (1894, true), (1895, true), (1896, true), (1897, true), (1898, true), (1899, true), (1900, true), (1901, true), (1902, true), (1903, true), (1904, true), (1905, true), (1906, true), (1907, true), (1908, true), (1909, true), (1910, true), (1911, true), (1912, true), (1913, true), (1914, true)],
   [(2355, true), (2356, true), (2357, true), (2358, true), (2359, true), (2360, true), (2361, true), (2362, true), (2363, true), (2364, true), (2365, true), (2366, true), (2367, true), (2368, true), (2369, true), (2370, true), (2371, true), (2372, true), (2373, true), (2374, true), (2375, true), (2376, true)],
   [(10233, false), (337, false), (10787, true)],
   [(10787, false), (185, false), (10788, true)],
   [(10788, false), (1903, false), (11890, true)],
   [(11890, false), (2372, false), (11164, true)],
   [(11164, false), (5772, false), (3844, false), (5027, true)],
   [(5772, true)],
   [(3844, true)]]

private def donorRename (v : Nat) : Nat :=
  if v = 3836 then 3844 else if v = 5019 then 5027 else v

private def missingUnit : CNF.Clause Nat := [(5027, false)]

private theorem donor_coverage :
    ∀ c ∈ CNF.relabel donorRename SavedRup20282Literal.literalFormula,
      c ∈ literalFormula ∨ c = missingUnit := by
  decide +kernel

theorem literal_unsat : CNF.Unsat literalFormula := by
  intro a
  cases he : CNF.eval a literalFormula with
  | false => rfl
  | true =>
    have hh := List.all_eq_true.mp he
    have n10093 : a 10092 = false := by
      have h := hh [(10092, false)] (by decide +kernel)
      simpa [CNF.Clause.eval] using h
    have u5978 : a 5977 = true := by
      have h := hh [(5977, true)] (by decide +kernel)
      simpa [CNF.Clause.eval] using h
    have n5028 : a 5027 = false := by
      have h := hh [(5977, false), (10092, true), (5027, false)] (by decide +kernel)
      simpa [CNF.Clause.eval, u5978, n10093] using h
    have hd : CNF.eval a
        (CNF.relabel donorRename SavedRup20282Literal.literalFormula) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      rcases donor_coverage c hc with h | h
      · exact hh c h
      · rw [h]
        simp [missingUnit, CNF.Clause.eval, n5028]
    have hn := CNF.unsat_relabel donorRename
      SavedRup20282Literal.literal_unsat a
    rw [hn] at hd
    cases hd

#print axioms literal_unsat
end Agent104.DFASafety.Native22Refutation.SavedRup20290Literal
