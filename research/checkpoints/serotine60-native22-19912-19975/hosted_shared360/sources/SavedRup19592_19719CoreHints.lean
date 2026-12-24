import P196.FoldedDFAMonitor.Native22Refutation.CoreData
import P196.FoldedDFAMonitor.Native22Refutation.RupComposition
import P196.FoldedDFAMonitor.Native22Refutation.SavedRup19528_19591CoreHints

/-! Exact original compact-block memberships; shared researcher21 bindings are reused.
The original accepted CoreData and compactCore remain unchanged. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints
open Std.Sat
open Agent104.DFASafety.Native22Refutation
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def hint1 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]

theorem hint1_binding : compactBlock000[0]? = some hint1 := by
  rfl

theorem hint1_mem : hint1 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock000, ?_, List.mem_of_getElem? hint1_binding⟩
  exact List.mem_of_getElem? (i := 0) rfl

theorem hint1_entailed : EntailsClause compactCore hint1 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1 hint1_mem

def hint15 : CNF.Clause Nat := [(88, true), (89, true), (90, true), (91, true), (92, true), (93, true), (94, true), (95, true), (96, true), (97, true), (98, true), (99, true), (100, true), (101, true), (102, true), (103, true), (104, true), (105, true), (106, true), (107, true), (108, true), (109, true)]

theorem hint15_binding : compactBlock000[14]? = some hint15 := by
  rfl

theorem hint15_mem : hint15 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock000, ?_, List.mem_of_getElem? hint15_binding⟩
  exact List.mem_of_getElem? (i := 0) rfl

theorem hint15_entailed : EntailsClause compactCore hint15 := by
  intro a ha
  exact List.all_eq_true.mp ha hint15 hint15_mem

def hint16 : CNF.Clause Nat := [(110, true), (111, true), (112, true), (113, true), (114, true), (115, true), (116, true), (117, true), (118, true), (119, true), (120, true), (121, true), (122, true), (123, true), (124, true), (125, true), (126, true), (127, true), (128, true), (129, true), (130, true), (131, true)]

theorem hint16_binding : compactBlock000[15]? = some hint16 := by
  rfl

theorem hint16_mem : hint16 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock000, ?_, List.mem_of_getElem? hint16_binding⟩
  exact List.mem_of_getElem? (i := 0) rfl

theorem hint16_entailed : EntailsClause compactCore hint16 := by
  intro a ha
  exact List.all_eq_true.mp ha hint16 hint16_mem

def hint17 : CNF.Clause Nat := [(132, true), (133, true), (134, true), (135, true), (136, true), (137, true), (138, true), (139, true), (140, true), (141, true), (142, true), (143, true), (144, true), (145, true), (146, true), (147, true), (148, true), (149, true), (150, true), (151, true), (152, true), (153, true)]

theorem hint17_binding : compactBlock000[16]? = some hint17 := by
  rfl

theorem hint17_mem : hint17 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock000, ?_, List.mem_of_getElem? hint17_binding⟩
  exact List.mem_of_getElem? (i := 0) rfl

theorem hint17_entailed : EntailsClause compactCore hint17 := by
  intro a ha
  exact List.all_eq_true.mp ha hint17 hint17_mem

def hint105 : CNF.Clause Nat := [(1893, true), (1894, true), (1895, true), (1896, true), (1897, true), (1898, true), (1899, true), (1900, true), (1901, true), (1902, true), (1903, true), (1904, true), (1905, true), (1906, true), (1907, true), (1908, true), (1909, true), (1910, true), (1911, true), (1912, true), (1913, true), (1914, true)]

theorem hint105_binding : compactBlock000[104]? = some hint105 := by
  rfl

theorem hint105_mem : hint105 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock000, ?_, List.mem_of_getElem? hint105_binding⟩
  exact List.mem_of_getElem? (i := 0) rfl

theorem hint105_entailed : EntailsClause compactCore hint105 := by
  intro a ha
  exact List.all_eq_true.mp ha hint105 hint105_mem

def hint273 : CNF.Clause Nat := [(4895, false), (4907, false)]

theorem hint273_binding : compactBlock001[16]? = some hint273 := by
  rfl

theorem hint273_mem : hint273 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint273_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint273_entailed : EntailsClause compactCore hint273 := by
  intro a ha
  exact List.all_eq_true.mp ha hint273 hint273_mem

def hint274 : CNF.Clause Nat := [(4896, false), (4907, false)]

theorem hint274_binding : compactBlock001[17]? = some hint274 := by
  rfl

theorem hint274_mem : hint274 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint274_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint274_entailed : EntailsClause compactCore hint274 := by
  intro a ha
  exact List.all_eq_true.mp ha hint274 hint274_mem

def hint275 : CNF.Clause Nat := [(4897, false), (4907, false)]

theorem hint275_binding : compactBlock001[18]? = some hint275 := by
  rfl

theorem hint275_mem : hint275 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint275_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint275_entailed : EntailsClause compactCore hint275 := by
  intro a ha
  exact List.all_eq_true.mp ha hint275 hint275_mem

def hint276 : CNF.Clause Nat := [(4898, false), (4907, false)]

theorem hint276_binding : compactBlock001[19]? = some hint276 := by
  rfl

theorem hint276_mem : hint276 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint276_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint276_entailed : EntailsClause compactCore hint276 := by
  intro a ha
  exact List.all_eq_true.mp ha hint276 hint276_mem

def hint277 : CNF.Clause Nat := [(4899, false), (4907, false)]

theorem hint277_binding : compactBlock001[20]? = some hint277 := by
  rfl

theorem hint277_mem : hint277 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint277_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint277_entailed : EntailsClause compactCore hint277 := by
  intro a ha
  exact List.all_eq_true.mp ha hint277 hint277_mem

def hint278 : CNF.Clause Nat := [(4900, false), (4907, false)]

theorem hint278_binding : compactBlock001[21]? = some hint278 := by
  rfl

theorem hint278_mem : hint278 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint278_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint278_entailed : EntailsClause compactCore hint278 := by
  intro a ha
  exact List.all_eq_true.mp ha hint278 hint278_mem

def hint279 : CNF.Clause Nat := [(4901, false), (4907, false)]

theorem hint279_binding : compactBlock001[22]? = some hint279 := by
  rfl

theorem hint279_mem : hint279 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint279_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint279_entailed : EntailsClause compactCore hint279 := by
  intro a ha
  exact List.all_eq_true.mp ha hint279 hint279_mem

def hint280 : CNF.Clause Nat := [(4902, false), (4907, false)]

theorem hint280_binding : compactBlock001[23]? = some hint280 := by
  rfl

theorem hint280_mem : hint280 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint280_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint280_entailed : EntailsClause compactCore hint280 := by
  intro a ha
  exact List.all_eq_true.mp ha hint280 hint280_mem

def hint281 : CNF.Clause Nat := [(4903, false), (4907, false)]

theorem hint281_binding : compactBlock001[24]? = some hint281 := by
  rfl

theorem hint281_mem : hint281 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint281_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint281_entailed : EntailsClause compactCore hint281 := by
  intro a ha
  exact List.all_eq_true.mp ha hint281 hint281_mem

def hint282 : CNF.Clause Nat := [(4904, false), (4907, false)]

theorem hint282_binding : compactBlock001[25]? = some hint282 := by
  rfl

theorem hint282_mem : hint282 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint282_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint282_entailed : EntailsClause compactCore hint282 := by
  intro a ha
  exact List.all_eq_true.mp ha hint282 hint282_mem

def hint283 : CNF.Clause Nat := [(4905, false), (4907, false)]

theorem hint283_binding : compactBlock001[26]? = some hint283 := by
  rfl

theorem hint283_mem : hint283 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint283_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint283_entailed : EntailsClause compactCore hint283 := by
  intro a ha
  exact List.all_eq_true.mp ha hint283 hint283_mem

def hint284 : CNF.Clause Nat := [(4906, false), (4907, false)]

theorem hint284_binding : compactBlock001[27]? = some hint284 := by
  rfl

theorem hint284_mem : hint284 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint284_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint284_entailed : EntailsClause compactCore hint284 := by
  intro a ha
  exact List.all_eq_true.mp ha hint284 hint284_mem

def hint285 : CNF.Clause Nat := [(4907, false), (4908, false)]

theorem hint285_binding : compactBlock001[28]? = some hint285 := by
  rfl

theorem hint285_mem : hint285 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint285_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint285_entailed : EntailsClause compactCore hint285 := by
  intro a ha
  exact List.all_eq_true.mp ha hint285 hint285_mem

def hint286 : CNF.Clause Nat := [(4907, false), (4909, false)]

theorem hint286_binding : compactBlock001[29]? = some hint286 := by
  rfl

theorem hint286_mem : hint286 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint286_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint286_entailed : EntailsClause compactCore hint286 := by
  intro a ha
  exact List.all_eq_true.mp ha hint286 hint286_mem

def hint287 : CNF.Clause Nat := [(4907, false), (4910, false)]

theorem hint287_binding : compactBlock001[30]? = some hint287 := by
  rfl

theorem hint287_mem : hint287 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint287_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint287_entailed : EntailsClause compactCore hint287 := by
  intro a ha
  exact List.all_eq_true.mp ha hint287 hint287_mem

def hint288 : CNF.Clause Nat := [(4907, false), (4911, false)]

theorem hint288_binding : compactBlock001[31]? = some hint288 := by
  rfl

theorem hint288_mem : hint288 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint288_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint288_entailed : EntailsClause compactCore hint288 := by
  intro a ha
  exact List.all_eq_true.mp ha hint288 hint288_mem

def hint289 : CNF.Clause Nat := [(4907, false), (4912, false)]

theorem hint289_binding : compactBlock001[32]? = some hint289 := by
  rfl

theorem hint289_mem : hint289 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint289_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint289_entailed : EntailsClause compactCore hint289 := by
  intro a ha
  exact List.all_eq_true.mp ha hint289 hint289_mem

def hint290 : CNF.Clause Nat := [(4907, false), (4913, false)]

theorem hint290_binding : compactBlock001[33]? = some hint290 := by
  rfl

theorem hint290_mem : hint290 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint290_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint290_entailed : EntailsClause compactCore hint290 := by
  intro a ha
  exact List.all_eq_true.mp ha hint290 hint290_mem

def hint291 : CNF.Clause Nat := [(4907, false), (4914, false)]

theorem hint291_binding : compactBlock001[34]? = some hint291 := by
  rfl

theorem hint291_mem : hint291 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint291_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint291_entailed : EntailsClause compactCore hint291 := by
  intro a ha
  exact List.all_eq_true.mp ha hint291 hint291_mem

def hint292 : CNF.Clause Nat := [(4907, false), (4915, false)]

theorem hint292_binding : compactBlock001[35]? = some hint292 := by
  rfl

theorem hint292_mem : hint292 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint292_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint292_entailed : EntailsClause compactCore hint292 := by
  intro a ha
  exact List.all_eq_true.mp ha hint292 hint292_mem

def hint293 : CNF.Clause Nat := [(4893, false), (132, false), (4894, true)]

theorem hint293_binding : compactBlock001[36]? = some hint293 := by
  rfl

theorem hint293_mem : hint293 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint293_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint293_entailed : EntailsClause compactCore hint293 := by
  intro a ha
  exact List.all_eq_true.mp ha hint293 hint293_mem

def hint294 : CNF.Clause Nat := [(4893, false), (133, false), (4895, true)]

theorem hint294_binding : compactBlock001[37]? = some hint294 := by
  rfl

theorem hint294_mem : hint294 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint294_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint294_entailed : EntailsClause compactCore hint294 := by
  intro a ha
  exact List.all_eq_true.mp ha hint294 hint294_mem

def hint295 : CNF.Clause Nat := [(4893, false), (134, false), (4896, true)]

theorem hint295_binding : compactBlock001[38]? = some hint295 := by
  rfl

theorem hint295_mem : hint295 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint295_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint295_entailed : EntailsClause compactCore hint295 := by
  intro a ha
  exact List.all_eq_true.mp ha hint295 hint295_mem

def hint296 : CNF.Clause Nat := [(4893, false), (135, false), (4897, true)]

theorem hint296_binding : compactBlock001[39]? = some hint296 := by
  rfl

theorem hint296_mem : hint296 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint296_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint296_entailed : EntailsClause compactCore hint296 := by
  intro a ha
  exact List.all_eq_true.mp ha hint296 hint296_mem

def hint297 : CNF.Clause Nat := [(4893, false), (136, false), (4898, true)]

theorem hint297_binding : compactBlock001[40]? = some hint297 := by
  rfl

theorem hint297_mem : hint297 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint297_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint297_entailed : EntailsClause compactCore hint297 := by
  intro a ha
  exact List.all_eq_true.mp ha hint297 hint297_mem

def hint298 : CNF.Clause Nat := [(4893, false), (137, false), (4899, true)]

theorem hint298_binding : compactBlock001[41]? = some hint298 := by
  rfl

theorem hint298_mem : hint298 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint298_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint298_entailed : EntailsClause compactCore hint298 := by
  intro a ha
  exact List.all_eq_true.mp ha hint298 hint298_mem

def hint299 : CNF.Clause Nat := [(4893, false), (138, false), (4900, true)]

theorem hint299_binding : compactBlock001[42]? = some hint299 := by
  rfl

theorem hint299_mem : hint299 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint299_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint299_entailed : EntailsClause compactCore hint299 := by
  intro a ha
  exact List.all_eq_true.mp ha hint299 hint299_mem

def hint300 : CNF.Clause Nat := [(4893, false), (139, false), (4901, true)]

theorem hint300_binding : compactBlock001[43]? = some hint300 := by
  rfl

theorem hint300_mem : hint300 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint300_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint300_entailed : EntailsClause compactCore hint300 := by
  intro a ha
  exact List.all_eq_true.mp ha hint300 hint300_mem

def hint301 : CNF.Clause Nat := [(4893, false), (140, false), (4902, true)]

theorem hint301_binding : compactBlock001[44]? = some hint301 := by
  rfl

theorem hint301_mem : hint301 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint301_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint301_entailed : EntailsClause compactCore hint301 := by
  intro a ha
  exact List.all_eq_true.mp ha hint301 hint301_mem

def hint302 : CNF.Clause Nat := [(4893, false), (141, false), (4903, true)]

theorem hint302_binding : compactBlock001[45]? = some hint302 := by
  rfl

theorem hint302_mem : hint302 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint302_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint302_entailed : EntailsClause compactCore hint302 := by
  intro a ha
  exact List.all_eq_true.mp ha hint302 hint302_mem

def hint303 : CNF.Clause Nat := [(4893, false), (142, false), (4904, true)]

theorem hint303_binding : compactBlock001[46]? = some hint303 := by
  rfl

theorem hint303_mem : hint303 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint303_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint303_entailed : EntailsClause compactCore hint303 := by
  intro a ha
  exact List.all_eq_true.mp ha hint303 hint303_mem

def hint304 : CNF.Clause Nat := [(4893, false), (143, false), (4905, true)]

theorem hint304_binding : compactBlock001[47]? = some hint304 := by
  rfl

theorem hint304_mem : hint304 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint304_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint304_entailed : EntailsClause compactCore hint304 := by
  intro a ha
  exact List.all_eq_true.mp ha hint304 hint304_mem

def hint305 : CNF.Clause Nat := [(4893, false), (144, false), (4906, true)]

theorem hint305_binding : compactBlock001[48]? = some hint305 := by
  rfl

theorem hint305_mem : hint305 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint305_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint305_entailed : EntailsClause compactCore hint305 := by
  intro a ha
  exact List.all_eq_true.mp ha hint305 hint305_mem

def hint306 : CNF.Clause Nat := [(4893, false), (146, false), (4908, true)]

theorem hint306_binding : compactBlock001[49]? = some hint306 := by
  rfl

theorem hint306_mem : hint306 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint306_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint306_entailed : EntailsClause compactCore hint306 := by
  intro a ha
  exact List.all_eq_true.mp ha hint306 hint306_mem

def hint307 : CNF.Clause Nat := [(4893, false), (147, false), (4909, true)]

theorem hint307_binding : compactBlock001[50]? = some hint307 := by
  rfl

theorem hint307_mem : hint307 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint307_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint307_entailed : EntailsClause compactCore hint307 := by
  intro a ha
  exact List.all_eq_true.mp ha hint307 hint307_mem

def hint308 : CNF.Clause Nat := [(4893, false), (148, false), (4910, true)]

theorem hint308_binding : compactBlock001[51]? = some hint308 := by
  rfl

theorem hint308_mem : hint308 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint308_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint308_entailed : EntailsClause compactCore hint308 := by
  intro a ha
  exact List.all_eq_true.mp ha hint308 hint308_mem

def hint309 : CNF.Clause Nat := [(4893, false), (149, false), (4911, true)]

theorem hint309_binding : compactBlock001[52]? = some hint309 := by
  rfl

theorem hint309_mem : hint309 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint309_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint309_entailed : EntailsClause compactCore hint309 := by
  intro a ha
  exact List.all_eq_true.mp ha hint309 hint309_mem

def hint310 : CNF.Clause Nat := [(4893, false), (150, false), (4912, true)]

theorem hint310_binding : compactBlock001[53]? = some hint310 := by
  rfl

theorem hint310_mem : hint310 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint310_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint310_entailed : EntailsClause compactCore hint310 := by
  intro a ha
  exact List.all_eq_true.mp ha hint310 hint310_mem

def hint311 : CNF.Clause Nat := [(4893, false), (151, false), (4913, true)]

theorem hint311_binding : compactBlock001[54]? = some hint311 := by
  rfl

theorem hint311_mem : hint311 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint311_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint311_entailed : EntailsClause compactCore hint311 := by
  intro a ha
  exact List.all_eq_true.mp ha hint311 hint311_mem

def hint312 : CNF.Clause Nat := [(4893, false), (152, false), (4914, true)]

theorem hint312_binding : compactBlock001[55]? = some hint312 := by
  rfl

theorem hint312_mem : hint312 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint312_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint312_entailed : EntailsClause compactCore hint312 := by
  intro a ha
  exact List.all_eq_true.mp ha hint312 hint312_mem

def hint313 : CNF.Clause Nat := [(4893, false), (153, false), (4915, true)]

theorem hint313_binding : compactBlock001[56]? = some hint313 := by
  rfl

theorem hint313_mem : hint313 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint313_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint313_entailed : EntailsClause compactCore hint313 := by
  intro a ha
  exact List.all_eq_true.mp ha hint313 hint313_mem

def hint314 : CNF.Clause Nat := [(4894, false), (4916, false), (4917, true)]

theorem hint314_binding : compactBlock001[57]? = some hint314 := by
  rfl

theorem hint314_mem : hint314 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint314_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint314_entailed : EntailsClause compactCore hint314 := by
  intro a ha
  exact List.all_eq_true.mp ha hint314 hint314_mem

def hint316 : CNF.Clause Nat := [(4916, true)]

theorem hint316_binding : compactBlock001[59]? = some hint316 := by
  rfl

theorem hint316_mem : hint316 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint316_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint316_entailed : EntailsClause compactCore hint316 := by
  intro a ha
  exact List.all_eq_true.mp ha hint316 hint316_mem

def hint317 : CNF.Clause Nat := [(4935, false), (4950, false)]

theorem hint317_binding : compactBlock001[60]? = some hint317 := by
  rfl

theorem hint317_mem : hint317 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint317_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint317_entailed : EntailsClause compactCore hint317 := by
  intro a ha
  exact List.all_eq_true.mp ha hint317 hint317_mem

def hint318 : CNF.Clause Nat := [(4936, false), (4950, false)]

theorem hint318_binding : compactBlock001[61]? = some hint318 := by
  rfl

theorem hint318_mem : hint318 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint318_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint318_entailed : EntailsClause compactCore hint318 := by
  intro a ha
  exact List.all_eq_true.mp ha hint318 hint318_mem

def hint319 : CNF.Clause Nat := [(4937, false), (4950, false)]

theorem hint319_binding : compactBlock001[62]? = some hint319 := by
  rfl

theorem hint319_mem : hint319 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint319_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint319_entailed : EntailsClause compactCore hint319 := by
  intro a ha
  exact List.all_eq_true.mp ha hint319 hint319_mem

def hint320 : CNF.Clause Nat := [(4938, false), (4950, false)]

theorem hint320_binding : compactBlock001[63]? = some hint320 := by
  rfl

theorem hint320_mem : hint320 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint320_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint320_entailed : EntailsClause compactCore hint320 := by
  intro a ha
  exact List.all_eq_true.mp ha hint320 hint320_mem

def hint321 : CNF.Clause Nat := [(4939, false), (4950, false)]

theorem hint321_binding : compactBlock001[64]? = some hint321 := by
  rfl

theorem hint321_mem : hint321 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint321_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint321_entailed : EntailsClause compactCore hint321 := by
  intro a ha
  exact List.all_eq_true.mp ha hint321 hint321_mem

def hint322 : CNF.Clause Nat := [(4940, false), (4950, false)]

theorem hint322_binding : compactBlock001[65]? = some hint322 := by
  rfl

theorem hint322_mem : hint322 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint322_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint322_entailed : EntailsClause compactCore hint322 := by
  intro a ha
  exact List.all_eq_true.mp ha hint322 hint322_mem

def hint323 : CNF.Clause Nat := [(4941, false), (4950, false)]

theorem hint323_binding : compactBlock001[66]? = some hint323 := by
  rfl

theorem hint323_mem : hint323 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint323_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint323_entailed : EntailsClause compactCore hint323 := by
  intro a ha
  exact List.all_eq_true.mp ha hint323 hint323_mem

def hint324 : CNF.Clause Nat := [(4942, false), (4950, false)]

theorem hint324_binding : compactBlock001[67]? = some hint324 := by
  rfl

theorem hint324_mem : hint324 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint324_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint324_entailed : EntailsClause compactCore hint324 := by
  intro a ha
  exact List.all_eq_true.mp ha hint324 hint324_mem

def hint325 : CNF.Clause Nat := [(4943, false), (4950, false)]

theorem hint325_binding : compactBlock001[68]? = some hint325 := by
  rfl

theorem hint325_mem : hint325 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint325_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint325_entailed : EntailsClause compactCore hint325 := by
  intro a ha
  exact List.all_eq_true.mp ha hint325 hint325_mem

def hint326 : CNF.Clause Nat := [(4944, false), (4950, false)]

theorem hint326_binding : compactBlock001[69]? = some hint326 := by
  rfl

theorem hint326_mem : hint326 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint326_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint326_entailed : EntailsClause compactCore hint326 := by
  intro a ha
  exact List.all_eq_true.mp ha hint326 hint326_mem

def hint327 : CNF.Clause Nat := [(4945, false), (4950, false)]

theorem hint327_binding : compactBlock001[70]? = some hint327 := by
  rfl

theorem hint327_mem : hint327 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint327_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint327_entailed : EntailsClause compactCore hint327 := by
  intro a ha
  exact List.all_eq_true.mp ha hint327 hint327_mem

def hint328 : CNF.Clause Nat := [(4946, false), (4950, false)]

theorem hint328_binding : compactBlock001[71]? = some hint328 := by
  rfl

theorem hint328_mem : hint328 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint328_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint328_entailed : EntailsClause compactCore hint328 := by
  intro a ha
  exact List.all_eq_true.mp ha hint328 hint328_mem

def hint329 : CNF.Clause Nat := [(4947, false), (4950, false)]

theorem hint329_binding : compactBlock001[72]? = some hint329 := by
  rfl

theorem hint329_mem : hint329 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint329_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint329_entailed : EntailsClause compactCore hint329 := by
  intro a ha
  exact List.all_eq_true.mp ha hint329 hint329_mem

def hint330 : CNF.Clause Nat := [(4948, false), (4950, false)]

theorem hint330_binding : compactBlock001[73]? = some hint330 := by
  rfl

theorem hint330_mem : hint330 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint330_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint330_entailed : EntailsClause compactCore hint330 := by
  intro a ha
  exact List.all_eq_true.mp ha hint330 hint330_mem

def hint331 : CNF.Clause Nat := [(4949, false), (4950, false)]

theorem hint331_binding : compactBlock001[74]? = some hint331 := by
  rfl

theorem hint331_mem : hint331 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint331_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint331_entailed : EntailsClause compactCore hint331 := by
  intro a ha
  exact List.all_eq_true.mp ha hint331 hint331_mem

def hint332 : CNF.Clause Nat := [(4950, false), (4951, false)]

theorem hint332_binding : compactBlock001[75]? = some hint332 := by
  rfl

theorem hint332_mem : hint332 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint332_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint332_entailed : EntailsClause compactCore hint332 := by
  intro a ha
  exact List.all_eq_true.mp ha hint332 hint332_mem

def hint333 : CNF.Clause Nat := [(4950, false), (4952, false)]

theorem hint333_binding : compactBlock001[76]? = some hint333 := by
  rfl

theorem hint333_mem : hint333 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint333_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint333_entailed : EntailsClause compactCore hint333 := by
  intro a ha
  exact List.all_eq_true.mp ha hint333 hint333_mem

def hint334 : CNF.Clause Nat := [(4950, false), (4953, false)]

theorem hint334_binding : compactBlock001[77]? = some hint334 := by
  rfl

theorem hint334_mem : hint334 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint334_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint334_entailed : EntailsClause compactCore hint334 := by
  intro a ha
  exact List.all_eq_true.mp ha hint334 hint334_mem

def hint335 : CNF.Clause Nat := [(4950, false), (4954, false)]

theorem hint335_binding : compactBlock001[78]? = some hint335 := by
  rfl

theorem hint335_mem : hint335 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint335_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint335_entailed : EntailsClause compactCore hint335 := by
  intro a ha
  exact List.all_eq_true.mp ha hint335 hint335_mem

def hint336 : CNF.Clause Nat := [(4950, false), (4955, false)]

theorem hint336_binding : compactBlock001[79]? = some hint336 := by
  rfl

theorem hint336_mem : hint336 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint336_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint336_entailed : EntailsClause compactCore hint336 := by
  intro a ha
  exact List.all_eq_true.mp ha hint336 hint336_mem

def hint337 : CNF.Clause Nat := [(4950, false), (4956, false)]

theorem hint337_binding : compactBlock001[80]? = some hint337 := by
  rfl

theorem hint337_mem : hint337 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint337_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint337_entailed : EntailsClause compactCore hint337 := by
  intro a ha
  exact List.all_eq_true.mp ha hint337 hint337_mem

def hint338 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]

theorem hint338_binding : compactBlock001[81]? = some hint338 := by
  rfl

theorem hint338_mem : hint338 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint338_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint338_entailed : EntailsClause compactCore hint338 := by
  intro a ha
  exact List.all_eq_true.mp ha hint338 hint338_mem

def hint339 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]

theorem hint339_binding : compactBlock001[82]? = some hint339 := by
  rfl

theorem hint339_mem : hint339 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint339_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint339_entailed : EntailsClause compactCore hint339 := by
  intro a ha
  exact List.all_eq_true.mp ha hint339 hint339_mem

def hint340 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]

theorem hint340_binding : compactBlock001[83]? = some hint340 := by
  rfl

theorem hint340_mem : hint340 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint340_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint340_entailed : EntailsClause compactCore hint340 := by
  intro a ha
  exact List.all_eq_true.mp ha hint340 hint340_mem

def hint341 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]

theorem hint341_binding : compactBlock001[84]? = some hint341 := by
  rfl

theorem hint341_mem : hint341 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint341_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint341_entailed : EntailsClause compactCore hint341 := by
  intro a ha
  exact List.all_eq_true.mp ha hint341 hint341_mem

def hint342 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]

theorem hint342_binding : compactBlock001[85]? = some hint342 := by
  rfl

theorem hint342_mem : hint342 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint342_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint342_entailed : EntailsClause compactCore hint342 := by
  intro a ha
  exact List.all_eq_true.mp ha hint342 hint342_mem

def hint343 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]

theorem hint343_binding : compactBlock001[86]? = some hint343 := by
  rfl

theorem hint343_mem : hint343 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint343_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint343_entailed : EntailsClause compactCore hint343 := by
  intro a ha
  exact List.all_eq_true.mp ha hint343 hint343_mem

def hint344 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]

theorem hint344_binding : compactBlock001[87]? = some hint344 := by
  rfl

theorem hint344_mem : hint344 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint344_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint344_entailed : EntailsClause compactCore hint344 := by
  intro a ha
  exact List.all_eq_true.mp ha hint344 hint344_mem

def hint345 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]

theorem hint345_binding : compactBlock001[88]? = some hint345 := by
  rfl

theorem hint345_mem : hint345 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint345_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint345_entailed : EntailsClause compactCore hint345 := by
  intro a ha
  exact List.all_eq_true.mp ha hint345 hint345_mem

def hint346 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]

theorem hint346_binding : compactBlock001[89]? = some hint346 := by
  rfl

theorem hint346_mem : hint346 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint346_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint346_entailed : EntailsClause compactCore hint346 := by
  intro a ha
  exact List.all_eq_true.mp ha hint346 hint346_mem

def hint347 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]

theorem hint347_binding : compactBlock001[90]? = some hint347 := by
  rfl

theorem hint347_mem : hint347 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint347_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint347_entailed : EntailsClause compactCore hint347 := by
  intro a ha
  exact List.all_eq_true.mp ha hint347 hint347_mem

def hint348 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]

theorem hint348_binding : compactBlock001[91]? = some hint348 := by
  rfl

theorem hint348_mem : hint348 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint348_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint348_entailed : EntailsClause compactCore hint348 := by
  intro a ha
  exact List.all_eq_true.mp ha hint348 hint348_mem

def hint349 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]

theorem hint349_binding : compactBlock001[92]? = some hint349 := by
  rfl

theorem hint349_mem : hint349 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint349_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint349_entailed : EntailsClause compactCore hint349 := by
  intro a ha
  exact List.all_eq_true.mp ha hint349 hint349_mem

def hint350 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]

theorem hint350_binding : compactBlock001[93]? = some hint350 := by
  rfl

theorem hint350_mem : hint350 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint350_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint350_entailed : EntailsClause compactCore hint350 := by
  intro a ha
  exact List.all_eq_true.mp ha hint350 hint350_mem

def hint351 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]

theorem hint351_binding : compactBlock001[94]? = some hint351 := by
  rfl

theorem hint351_mem : hint351 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint351_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint351_entailed : EntailsClause compactCore hint351 := by
  intro a ha
  exact List.all_eq_true.mp ha hint351 hint351_mem

def hint352 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]

theorem hint352_binding : compactBlock001[95]? = some hint352 := by
  rfl

theorem hint352_mem : hint352 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint352_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint352_entailed : EntailsClause compactCore hint352 := by
  intro a ha
  exact List.all_eq_true.mp ha hint352 hint352_mem

def hint353 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]

theorem hint353_binding : compactBlock001[96]? = some hint353 := by
  rfl

theorem hint353_mem : hint353 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint353_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint353_entailed : EntailsClause compactCore hint353 := by
  intro a ha
  exact List.all_eq_true.mp ha hint353 hint353_mem

def hint354 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]

theorem hint354_binding : compactBlock001[97]? = some hint354 := by
  rfl

theorem hint354_mem : hint354 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint354_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint354_entailed : EntailsClause compactCore hint354 := by
  intro a ha
  exact List.all_eq_true.mp ha hint354 hint354_mem

def hint355 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]

theorem hint355_binding : compactBlock001[98]? = some hint355 := by
  rfl

theorem hint355_mem : hint355 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint355_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint355_entailed : EntailsClause compactCore hint355 := by
  intro a ha
  exact List.all_eq_true.mp ha hint355 hint355_mem

def hint356 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]

theorem hint356_binding : compactBlock001[99]? = some hint356 := by
  rfl

theorem hint356_mem : hint356 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint356_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint356_entailed : EntailsClause compactCore hint356 := by
  intro a ha
  exact List.all_eq_true.mp ha hint356 hint356_mem

def hint357 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]

theorem hint357_binding : compactBlock001[100]? = some hint357 := by
  rfl

theorem hint357_mem : hint357 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint357_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint357_entailed : EntailsClause compactCore hint357 := by
  intro a ha
  exact List.all_eq_true.mp ha hint357 hint357_mem

def hint358 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]

theorem hint358_binding : compactBlock001[101]? = some hint358 := by
  rfl

theorem hint358_mem : hint358 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock001, ?_, List.mem_of_getElem? hint358_binding⟩
  exact List.mem_of_getElem? (i := 1) rfl

theorem hint358_entailed : EntailsClause compactCore hint358 := by
  intro a ha
  exact List.all_eq_true.mp ha hint358 hint358_mem

def hint939 : CNF.Clause Nat := [(5316, false), (5326, false)]

theorem hint939_binding : compactBlock003[170]? = some hint939 := by
  rfl

theorem hint939_mem : hint939 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint939_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint939_entailed : EntailsClause compactCore hint939 := by
  intro a ha
  exact List.all_eq_true.mp ha hint939 hint939_mem

def hint940 : CNF.Clause Nat := [(5317, false), (5326, false)]

theorem hint940_binding : compactBlock003[171]? = some hint940 := by
  rfl

theorem hint940_mem : hint940 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint940_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint940_entailed : EntailsClause compactCore hint940 := by
  intro a ha
  exact List.all_eq_true.mp ha hint940 hint940_mem

def hint941 : CNF.Clause Nat := [(5318, false), (5326, false)]

theorem hint941_binding : compactBlock003[172]? = some hint941 := by
  rfl

theorem hint941_mem : hint941 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint941_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint941_entailed : EntailsClause compactCore hint941 := by
  intro a ha
  exact List.all_eq_true.mp ha hint941 hint941_mem

def hint942 : CNF.Clause Nat := [(5319, false), (5326, false)]

theorem hint942_binding : compactBlock003[173]? = some hint942 := by
  rfl

theorem hint942_mem : hint942 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint942_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint942_entailed : EntailsClause compactCore hint942 := by
  intro a ha
  exact List.all_eq_true.mp ha hint942 hint942_mem

def hint943 : CNF.Clause Nat := [(5320, false), (5326, false)]

theorem hint943_binding : compactBlock003[174]? = some hint943 := by
  rfl

theorem hint943_mem : hint943 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint943_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint943_entailed : EntailsClause compactCore hint943 := by
  intro a ha
  exact List.all_eq_true.mp ha hint943 hint943_mem

def hint944 : CNF.Clause Nat := [(5321, false), (5326, false)]

theorem hint944_binding : compactBlock003[175]? = some hint944 := by
  rfl

theorem hint944_mem : hint944 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint944_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint944_entailed : EntailsClause compactCore hint944 := by
  intro a ha
  exact List.all_eq_true.mp ha hint944 hint944_mem

def hint945 : CNF.Clause Nat := [(5322, false), (5326, false)]

theorem hint945_binding : compactBlock003[176]? = some hint945 := by
  rfl

theorem hint945_mem : hint945 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint945_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint945_entailed : EntailsClause compactCore hint945 := by
  intro a ha
  exact List.all_eq_true.mp ha hint945 hint945_mem

def hint946 : CNF.Clause Nat := [(5323, false), (5326, false)]

theorem hint946_binding : compactBlock003[177]? = some hint946 := by
  rfl

theorem hint946_mem : hint946 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint946_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint946_entailed : EntailsClause compactCore hint946 := by
  intro a ha
  exact List.all_eq_true.mp ha hint946 hint946_mem

def hint947 : CNF.Clause Nat := [(5324, false), (5326, false)]

theorem hint947_binding : compactBlock003[178]? = some hint947 := by
  rfl

theorem hint947_mem : hint947 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint947_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint947_entailed : EntailsClause compactCore hint947 := by
  intro a ha
  exact List.all_eq_true.mp ha hint947 hint947_mem

def hint948 : CNF.Clause Nat := [(5325, false), (5326, false)]

theorem hint948_binding : compactBlock003[179]? = some hint948 := by
  rfl

theorem hint948_mem : hint948 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint948_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint948_entailed : EntailsClause compactCore hint948 := by
  intro a ha
  exact List.all_eq_true.mp ha hint948 hint948_mem

def hint949 : CNF.Clause Nat := [(5326, false), (5327, false)]

theorem hint949_binding : compactBlock003[180]? = some hint949 := by
  rfl

theorem hint949_mem : hint949 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint949_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint949_entailed : EntailsClause compactCore hint949 := by
  intro a ha
  exact List.all_eq_true.mp ha hint949 hint949_mem

def hint950 : CNF.Clause Nat := [(5326, false), (5328, false)]

theorem hint950_binding : compactBlock003[181]? = some hint950 := by
  rfl

theorem hint950_mem : hint950 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint950_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint950_entailed : EntailsClause compactCore hint950 := by
  intro a ha
  exact List.all_eq_true.mp ha hint950 hint950_mem

def hint951 : CNF.Clause Nat := [(5326, false), (5329, false)]

theorem hint951_binding : compactBlock003[182]? = some hint951 := by
  rfl

theorem hint951_mem : hint951 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint951_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint951_entailed : EntailsClause compactCore hint951 := by
  intro a ha
  exact List.all_eq_true.mp ha hint951 hint951_mem

def hint952 : CNF.Clause Nat := [(5326, false), (5330, false)]

theorem hint952_binding : compactBlock003[183]? = some hint952 := by
  rfl

theorem hint952_mem : hint952 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint952_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint952_entailed : EntailsClause compactCore hint952 := by
  intro a ha
  exact List.all_eq_true.mp ha hint952 hint952_mem

def hint953 : CNF.Clause Nat := [(5326, false), (5331, false)]

theorem hint953_binding : compactBlock003[184]? = some hint953 := by
  rfl

theorem hint953_mem : hint953 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint953_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint953_entailed : EntailsClause compactCore hint953 := by
  intro a ha
  exact List.all_eq_true.mp ha hint953 hint953_mem

def hint954 : CNF.Clause Nat := [(5326, false), (5332, false)]

theorem hint954_binding : compactBlock003[185]? = some hint954 := by
  rfl

theorem hint954_mem : hint954 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint954_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint954_entailed : EntailsClause compactCore hint954 := by
  intro a ha
  exact List.all_eq_true.mp ha hint954 hint954_mem

def hint955 : CNF.Clause Nat := [(5326, false), (5333, false)]

theorem hint955_binding : compactBlock003[186]? = some hint955 := by
  rfl

theorem hint955_mem : hint955 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint955_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint955_entailed : EntailsClause compactCore hint955 := by
  intro a ha
  exact List.all_eq_true.mp ha hint955 hint955_mem

def hint956 : CNF.Clause Nat := [(5326, false), (5334, false)]

theorem hint956_binding : compactBlock003[187]? = some hint956 := by
  rfl

theorem hint956_mem : hint956 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint956_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint956_entailed : EntailsClause compactCore hint956 := by
  intro a ha
  exact List.all_eq_true.mp ha hint956 hint956_mem

def hint957 : CNF.Clause Nat := [(5326, false), (5335, false)]

theorem hint957_binding : compactBlock003[188]? = some hint957 := by
  rfl

theorem hint957_mem : hint957 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint957_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint957_entailed : EntailsClause compactCore hint957 := by
  intro a ha
  exact List.all_eq_true.mp ha hint957 hint957_mem

def hint958 : CNF.Clause Nat := [(5326, false), (5336, false)]

theorem hint958_binding : compactBlock003[189]? = some hint958 := by
  rfl

theorem hint958_mem : hint958 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint958_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint958_entailed : EntailsClause compactCore hint958 := by
  intro a ha
  exact List.all_eq_true.mp ha hint958 hint958_mem

def hint959 : CNF.Clause Nat := [(5326, false), (5337, false)]

theorem hint959_binding : compactBlock003[190]? = some hint959 := by
  rfl

theorem hint959_mem : hint959 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint959_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint959_entailed : EntailsClause compactCore hint959 := by
  intro a ha
  exact List.all_eq_true.mp ha hint959 hint959_mem

def hint960 : CNF.Clause Nat := [(5301, false), (1893, false), (5316, true)]

theorem hint960_binding : compactBlock003[191]? = some hint960 := by
  rfl

theorem hint960_mem : hint960 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint960_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint960_entailed : EntailsClause compactCore hint960 := by
  intro a ha
  exact List.all_eq_true.mp ha hint960 hint960_mem

def hint961 : CNF.Clause Nat := [(5301, false), (1894, false), (5317, true)]

theorem hint961_binding : compactBlock003[192]? = some hint961 := by
  rfl

theorem hint961_mem : hint961 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint961_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint961_entailed : EntailsClause compactCore hint961 := by
  intro a ha
  exact List.all_eq_true.mp ha hint961 hint961_mem

def hint962 : CNF.Clause Nat := [(5301, false), (1895, false), (5318, true)]

theorem hint962_binding : compactBlock003[193]? = some hint962 := by
  rfl

theorem hint962_mem : hint962 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint962_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint962_entailed : EntailsClause compactCore hint962 := by
  intro a ha
  exact List.all_eq_true.mp ha hint962 hint962_mem

def hint963 : CNF.Clause Nat := [(5301, false), (1896, false), (5319, true)]

theorem hint963_binding : compactBlock003[194]? = some hint963 := by
  rfl

theorem hint963_mem : hint963 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint963_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint963_entailed : EntailsClause compactCore hint963 := by
  intro a ha
  exact List.all_eq_true.mp ha hint963 hint963_mem

def hint964 : CNF.Clause Nat := [(5301, false), (1897, false), (5320, true)]

theorem hint964_binding : compactBlock003[195]? = some hint964 := by
  rfl

theorem hint964_mem : hint964 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint964_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint964_entailed : EntailsClause compactCore hint964 := by
  intro a ha
  exact List.all_eq_true.mp ha hint964 hint964_mem

def hint965 : CNF.Clause Nat := [(5301, false), (1898, false), (5321, true)]

theorem hint965_binding : compactBlock003[196]? = some hint965 := by
  rfl

theorem hint965_mem : hint965 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint965_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint965_entailed : EntailsClause compactCore hint965 := by
  intro a ha
  exact List.all_eq_true.mp ha hint965 hint965_mem

def hint966 : CNF.Clause Nat := [(5301, false), (1899, false), (5322, true)]

theorem hint966_binding : compactBlock003[197]? = some hint966 := by
  rfl

theorem hint966_mem : hint966 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint966_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint966_entailed : EntailsClause compactCore hint966 := by
  intro a ha
  exact List.all_eq_true.mp ha hint966 hint966_mem

def hint967 : CNF.Clause Nat := [(5301, false), (1900, false), (5323, true)]

theorem hint967_binding : compactBlock003[198]? = some hint967 := by
  rfl

theorem hint967_mem : hint967 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint967_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint967_entailed : EntailsClause compactCore hint967 := by
  intro a ha
  exact List.all_eq_true.mp ha hint967 hint967_mem

def hint968 : CNF.Clause Nat := [(5301, false), (1901, false), (5324, true)]

theorem hint968_binding : compactBlock003[199]? = some hint968 := by
  rfl

theorem hint968_mem : hint968 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint968_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint968_entailed : EntailsClause compactCore hint968 := by
  intro a ha
  exact List.all_eq_true.mp ha hint968 hint968_mem

def hint969 : CNF.Clause Nat := [(5301, false), (1902, false), (5325, true)]

theorem hint969_binding : compactBlock003[200]? = some hint969 := by
  rfl

theorem hint969_mem : hint969 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint969_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint969_entailed : EntailsClause compactCore hint969 := by
  intro a ha
  exact List.all_eq_true.mp ha hint969 hint969_mem

def hint970 : CNF.Clause Nat := [(5301, false), (1904, false), (5327, true)]

theorem hint970_binding : compactBlock003[201]? = some hint970 := by
  rfl

theorem hint970_mem : hint970 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint970_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint970_entailed : EntailsClause compactCore hint970 := by
  intro a ha
  exact List.all_eq_true.mp ha hint970 hint970_mem

def hint971 : CNF.Clause Nat := [(5301, false), (1905, false), (5328, true)]

theorem hint971_binding : compactBlock003[202]? = some hint971 := by
  rfl

theorem hint971_mem : hint971 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint971_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint971_entailed : EntailsClause compactCore hint971 := by
  intro a ha
  exact List.all_eq_true.mp ha hint971 hint971_mem

def hint972 : CNF.Clause Nat := [(5301, false), (1906, false), (5329, true)]

theorem hint972_binding : compactBlock003[203]? = some hint972 := by
  rfl

theorem hint972_mem : hint972 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint972_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint972_entailed : EntailsClause compactCore hint972 := by
  intro a ha
  exact List.all_eq_true.mp ha hint972 hint972_mem

def hint973 : CNF.Clause Nat := [(5301, false), (1907, false), (5330, true)]

theorem hint973_binding : compactBlock003[204]? = some hint973 := by
  rfl

theorem hint973_mem : hint973 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint973_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint973_entailed : EntailsClause compactCore hint973 := by
  intro a ha
  exact List.all_eq_true.mp ha hint973 hint973_mem

def hint974 : CNF.Clause Nat := [(5301, false), (1908, false), (5331, true)]

theorem hint974_binding : compactBlock003[205]? = some hint974 := by
  rfl

theorem hint974_mem : hint974 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint974_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint974_entailed : EntailsClause compactCore hint974 := by
  intro a ha
  exact List.all_eq_true.mp ha hint974 hint974_mem

def hint975 : CNF.Clause Nat := [(5301, false), (1909, false), (5332, true)]

theorem hint975_binding : compactBlock003[206]? = some hint975 := by
  rfl

theorem hint975_mem : hint975 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint975_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint975_entailed : EntailsClause compactCore hint975 := by
  intro a ha
  exact List.all_eq_true.mp ha hint975 hint975_mem

def hint976 : CNF.Clause Nat := [(5301, false), (1910, false), (5333, true)]

theorem hint976_binding : compactBlock003[207]? = some hint976 := by
  rfl

theorem hint976_mem : hint976 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint976_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint976_entailed : EntailsClause compactCore hint976 := by
  intro a ha
  exact List.all_eq_true.mp ha hint976 hint976_mem

def hint977 : CNF.Clause Nat := [(5301, false), (1911, false), (5334, true)]

theorem hint977_binding : compactBlock003[208]? = some hint977 := by
  rfl

theorem hint977_mem : hint977 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint977_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint977_entailed : EntailsClause compactCore hint977 := by
  intro a ha
  exact List.all_eq_true.mp ha hint977 hint977_mem

def hint978 : CNF.Clause Nat := [(5301, false), (1912, false), (5335, true)]

theorem hint978_binding : compactBlock003[209]? = some hint978 := by
  rfl

theorem hint978_mem : hint978 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint978_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint978_entailed : EntailsClause compactCore hint978 := by
  intro a ha
  exact List.all_eq_true.mp ha hint978 hint978_mem

def hint979 : CNF.Clause Nat := [(5301, false), (1913, false), (5336, true)]

theorem hint979_binding : compactBlock003[210]? = some hint979 := by
  rfl

theorem hint979_mem : hint979 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint979_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint979_entailed : EntailsClause compactCore hint979 := by
  intro a ha
  exact List.all_eq_true.mp ha hint979 hint979_mem

def hint980 : CNF.Clause Nat := [(5301, false), (1914, false), (5337, true)]

theorem hint980_binding : compactBlock003[211]? = some hint980 := by
  rfl

theorem hint980_mem : hint980 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint980_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint980_entailed : EntailsClause compactCore hint980 := by
  intro a ha
  exact List.all_eq_true.mp ha hint980 hint980_mem

def hint981 : CNF.Clause Nat := [(5326, false), (5338, false), (5283, true)]

theorem hint981_binding : compactBlock003[212]? = some hint981 := by
  rfl

theorem hint981_mem : hint981 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint981_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint981_entailed : EntailsClause compactCore hint981 := by
  intro a ha
  exact List.all_eq_true.mp ha hint981 hint981_mem

def hint982 : CNF.Clause Nat := [(5338, true)]

theorem hint982_binding : compactBlock003[213]? = some hint982 := by
  rfl

theorem hint982_mem : hint982 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock003, ?_, List.mem_of_getElem? hint982_binding⟩
  exact List.mem_of_getElem? (i := 3) rfl

theorem hint982_entailed : EntailsClause compactCore hint982 := by
  intro a ha
  exact List.all_eq_true.mp ha hint982 hint982_mem

def hint1708 : CNF.Clause Nat := [(5623, false), (5641, false)]

theorem hint1708_binding : compactBlock006[171]? = some hint1708 := by
  rfl

theorem hint1708_mem : hint1708 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1708_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1708_entailed : EntailsClause compactCore hint1708 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1708 hint1708_mem

def hint1709 : CNF.Clause Nat := [(5624, false), (5641, false)]

theorem hint1709_binding : compactBlock006[172]? = some hint1709 := by
  rfl

theorem hint1709_mem : hint1709 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1709_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1709_entailed : EntailsClause compactCore hint1709 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1709 hint1709_mem

def hint1710 : CNF.Clause Nat := [(5625, false), (5641, false)]

theorem hint1710_binding : compactBlock006[173]? = some hint1710 := by
  rfl

theorem hint1710_mem : hint1710 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1710_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1710_entailed : EntailsClause compactCore hint1710 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1710 hint1710_mem

def hint1711 : CNF.Clause Nat := [(5626, false), (5641, false)]

theorem hint1711_binding : compactBlock006[174]? = some hint1711 := by
  rfl

theorem hint1711_mem : hint1711 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1711_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1711_entailed : EntailsClause compactCore hint1711 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1711 hint1711_mem

def hint1712 : CNF.Clause Nat := [(5627, false), (5641, false)]

theorem hint1712_binding : compactBlock006[175]? = some hint1712 := by
  rfl

theorem hint1712_mem : hint1712 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1712_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1712_entailed : EntailsClause compactCore hint1712 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1712 hint1712_mem

def hint1713 : CNF.Clause Nat := [(5628, false), (5641, false)]

theorem hint1713_binding : compactBlock006[176]? = some hint1713 := by
  rfl

theorem hint1713_mem : hint1713 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1713_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1713_entailed : EntailsClause compactCore hint1713 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1713 hint1713_mem

def hint1714 : CNF.Clause Nat := [(5629, false), (5641, false)]

theorem hint1714_binding : compactBlock006[177]? = some hint1714 := by
  rfl

theorem hint1714_mem : hint1714 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1714_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1714_entailed : EntailsClause compactCore hint1714 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1714 hint1714_mem

def hint1715 : CNF.Clause Nat := [(5630, false), (5641, false)]

theorem hint1715_binding : compactBlock006[178]? = some hint1715 := by
  rfl

theorem hint1715_mem : hint1715 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1715_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1715_entailed : EntailsClause compactCore hint1715 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1715 hint1715_mem

def hint1716 : CNF.Clause Nat := [(5631, false), (5641, false)]

theorem hint1716_binding : compactBlock006[179]? = some hint1716 := by
  rfl

theorem hint1716_mem : hint1716 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1716_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1716_entailed : EntailsClause compactCore hint1716 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1716 hint1716_mem

def hint1717 : CNF.Clause Nat := [(5632, false), (5641, false)]

theorem hint1717_binding : compactBlock006[180]? = some hint1717 := by
  rfl

theorem hint1717_mem : hint1717 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1717_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1717_entailed : EntailsClause compactCore hint1717 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1717 hint1717_mem

def hint1718 : CNF.Clause Nat := [(5633, false), (5641, false)]

theorem hint1718_binding : compactBlock006[181]? = some hint1718 := by
  rfl

theorem hint1718_mem : hint1718 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1718_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1718_entailed : EntailsClause compactCore hint1718 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1718 hint1718_mem

def hint1719 : CNF.Clause Nat := [(5634, false), (5641, false)]

theorem hint1719_binding : compactBlock006[182]? = some hint1719 := by
  rfl

theorem hint1719_mem : hint1719 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1719_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1719_entailed : EntailsClause compactCore hint1719 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1719 hint1719_mem

def hint1720 : CNF.Clause Nat := [(5635, false), (5641, false)]

theorem hint1720_binding : compactBlock006[183]? = some hint1720 := by
  rfl

theorem hint1720_mem : hint1720 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1720_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1720_entailed : EntailsClause compactCore hint1720 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1720 hint1720_mem

def hint1721 : CNF.Clause Nat := [(5636, false), (5641, false)]

theorem hint1721_binding : compactBlock006[184]? = some hint1721 := by
  rfl

theorem hint1721_mem : hint1721 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1721_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1721_entailed : EntailsClause compactCore hint1721 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1721 hint1721_mem

def hint1722 : CNF.Clause Nat := [(5637, false), (5641, false)]

theorem hint1722_binding : compactBlock006[185]? = some hint1722 := by
  rfl

theorem hint1722_mem : hint1722 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1722_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1722_entailed : EntailsClause compactCore hint1722 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1722 hint1722_mem

def hint1723 : CNF.Clause Nat := [(5638, false), (5641, false)]

theorem hint1723_binding : compactBlock006[186]? = some hint1723 := by
  rfl

theorem hint1723_mem : hint1723 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1723_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1723_entailed : EntailsClause compactCore hint1723 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1723 hint1723_mem

def hint1724 : CNF.Clause Nat := [(5639, false), (5641, false)]

theorem hint1724_binding : compactBlock006[187]? = some hint1724 := by
  rfl

theorem hint1724_mem : hint1724 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1724_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1724_entailed : EntailsClause compactCore hint1724 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1724 hint1724_mem

def hint1725 : CNF.Clause Nat := [(5640, false), (5641, false)]

theorem hint1725_binding : compactBlock006[188]? = some hint1725 := by
  rfl

theorem hint1725_mem : hint1725 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1725_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1725_entailed : EntailsClause compactCore hint1725 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1725 hint1725_mem

def hint1726 : CNF.Clause Nat := [(5641, false), (5642, false)]

theorem hint1726_binding : compactBlock006[189]? = some hint1726 := by
  rfl

theorem hint1726_mem : hint1726 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1726_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1726_entailed : EntailsClause compactCore hint1726 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1726 hint1726_mem

def hint1727 : CNF.Clause Nat := [(5641, false), (5643, false)]

theorem hint1727_binding : compactBlock006[190]? = some hint1727 := by
  rfl

theorem hint1727_mem : hint1727 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1727_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1727_entailed : EntailsClause compactCore hint1727 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1727 hint1727_mem

def hint1728 : CNF.Clause Nat := [(5641, false), (5644, false)]

theorem hint1728_binding : compactBlock006[191]? = some hint1728 := by
  rfl

theorem hint1728_mem : hint1728 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1728_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1728_entailed : EntailsClause compactCore hint1728 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1728 hint1728_mem

def hint1729 : CNF.Clause Nat := [(4893, false), (88, false), (5623, true)]

theorem hint1729_binding : compactBlock006[192]? = some hint1729 := by
  rfl

theorem hint1729_mem : hint1729 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1729_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1729_entailed : EntailsClause compactCore hint1729 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1729 hint1729_mem

def hint1730 : CNF.Clause Nat := [(4893, false), (89, false), (5624, true)]

theorem hint1730_binding : compactBlock006[193]? = some hint1730 := by
  rfl

theorem hint1730_mem : hint1730 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1730_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1730_entailed : EntailsClause compactCore hint1730 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1730 hint1730_mem

def hint1731 : CNF.Clause Nat := [(4893, false), (90, false), (5625, true)]

theorem hint1731_binding : compactBlock006[194]? = some hint1731 := by
  rfl

theorem hint1731_mem : hint1731 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1731_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1731_entailed : EntailsClause compactCore hint1731 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1731 hint1731_mem

def hint1732 : CNF.Clause Nat := [(4893, false), (91, false), (5626, true)]

theorem hint1732_binding : compactBlock006[195]? = some hint1732 := by
  rfl

theorem hint1732_mem : hint1732 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1732_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1732_entailed : EntailsClause compactCore hint1732 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1732 hint1732_mem

def hint1733 : CNF.Clause Nat := [(4893, false), (92, false), (5627, true)]

theorem hint1733_binding : compactBlock006[196]? = some hint1733 := by
  rfl

theorem hint1733_mem : hint1733 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1733_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1733_entailed : EntailsClause compactCore hint1733 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1733 hint1733_mem

def hint1734 : CNF.Clause Nat := [(4893, false), (93, false), (5628, true)]

theorem hint1734_binding : compactBlock006[197]? = some hint1734 := by
  rfl

theorem hint1734_mem : hint1734 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1734_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1734_entailed : EntailsClause compactCore hint1734 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1734 hint1734_mem

def hint1735 : CNF.Clause Nat := [(4893, false), (94, false), (5629, true)]

theorem hint1735_binding : compactBlock006[198]? = some hint1735 := by
  rfl

theorem hint1735_mem : hint1735 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1735_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1735_entailed : EntailsClause compactCore hint1735 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1735 hint1735_mem

def hint1736 : CNF.Clause Nat := [(4893, false), (95, false), (5630, true)]

theorem hint1736_binding : compactBlock006[199]? = some hint1736 := by
  rfl

theorem hint1736_mem : hint1736 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1736_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1736_entailed : EntailsClause compactCore hint1736 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1736 hint1736_mem

def hint1737 : CNF.Clause Nat := [(4893, false), (96, false), (5631, true)]

theorem hint1737_binding : compactBlock006[200]? = some hint1737 := by
  rfl

theorem hint1737_mem : hint1737 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1737_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1737_entailed : EntailsClause compactCore hint1737 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1737 hint1737_mem

def hint1738 : CNF.Clause Nat := [(4893, false), (97, false), (5632, true)]

theorem hint1738_binding : compactBlock006[201]? = some hint1738 := by
  rfl

theorem hint1738_mem : hint1738 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1738_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1738_entailed : EntailsClause compactCore hint1738 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1738 hint1738_mem

def hint1739 : CNF.Clause Nat := [(4893, false), (98, false), (5633, true)]

theorem hint1739_binding : compactBlock006[202]? = some hint1739 := by
  rfl

theorem hint1739_mem : hint1739 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1739_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1739_entailed : EntailsClause compactCore hint1739 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1739 hint1739_mem

def hint1740 : CNF.Clause Nat := [(4893, false), (99, false), (5634, true)]

theorem hint1740_binding : compactBlock006[203]? = some hint1740 := by
  rfl

theorem hint1740_mem : hint1740 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1740_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1740_entailed : EntailsClause compactCore hint1740 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1740 hint1740_mem

def hint1741 : CNF.Clause Nat := [(4893, false), (100, false), (5635, true)]

theorem hint1741_binding : compactBlock006[204]? = some hint1741 := by
  rfl

theorem hint1741_mem : hint1741 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1741_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1741_entailed : EntailsClause compactCore hint1741 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1741 hint1741_mem

def hint1742 : CNF.Clause Nat := [(4893, false), (101, false), (5636, true)]

theorem hint1742_binding : compactBlock006[205]? = some hint1742 := by
  rfl

theorem hint1742_mem : hint1742 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1742_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1742_entailed : EntailsClause compactCore hint1742 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1742 hint1742_mem

def hint1743 : CNF.Clause Nat := [(4893, false), (102, false), (5637, true)]

theorem hint1743_binding : compactBlock006[206]? = some hint1743 := by
  rfl

theorem hint1743_mem : hint1743 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1743_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1743_entailed : EntailsClause compactCore hint1743 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1743 hint1743_mem

def hint1744 : CNF.Clause Nat := [(4893, false), (103, false), (5638, true)]

theorem hint1744_binding : compactBlock006[207]? = some hint1744 := by
  rfl

theorem hint1744_mem : hint1744 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1744_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1744_entailed : EntailsClause compactCore hint1744 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1744 hint1744_mem

def hint1745 : CNF.Clause Nat := [(4893, false), (104, false), (5639, true)]

theorem hint1745_binding : compactBlock006[208]? = some hint1745 := by
  rfl

theorem hint1745_mem : hint1745 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1745_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1745_entailed : EntailsClause compactCore hint1745 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1745 hint1745_mem

def hint1746 : CNF.Clause Nat := [(4893, false), (105, false), (5640, true)]

theorem hint1746_binding : compactBlock006[209]? = some hint1746 := by
  rfl

theorem hint1746_mem : hint1746 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1746_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1746_entailed : EntailsClause compactCore hint1746 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1746 hint1746_mem

def hint1747 : CNF.Clause Nat := [(4893, false), (107, false), (5642, true)]

theorem hint1747_binding : compactBlock006[210]? = some hint1747 := by
  rfl

theorem hint1747_mem : hint1747 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1747_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1747_entailed : EntailsClause compactCore hint1747 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1747 hint1747_mem

def hint1748 : CNF.Clause Nat := [(4893, false), (108, false), (5643, true)]

theorem hint1748_binding : compactBlock006[211]? = some hint1748 := by
  rfl

theorem hint1748_mem : hint1748 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1748_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1748_entailed : EntailsClause compactCore hint1748 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1748 hint1748_mem

def hint1749 : CNF.Clause Nat := [(4893, false), (109, false), (5644, true)]

theorem hint1749_binding : compactBlock006[212]? = some hint1749 := by
  rfl

theorem hint1749_mem : hint1749 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock006, ?_, List.mem_of_getElem? hint1749_binding⟩
  exact List.mem_of_getElem? (i := 6) rfl

theorem hint1749_entailed : EntailsClause compactCore hint1749 := by
  intro a ha
  exact List.all_eq_true.mp ha hint1749 hint1749_mem

def hint2023 : CNF.Clause Nat := [(5708, false), (5720, false)]

theorem hint2023_binding : compactBlock007[230]? = some hint2023 := by
  rfl

theorem hint2023_mem : hint2023 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2023_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2023_entailed : EntailsClause compactCore hint2023 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2023 hint2023_mem

def hint2024 : CNF.Clause Nat := [(5709, false), (5720, false)]

theorem hint2024_binding : compactBlock007[231]? = some hint2024 := by
  rfl

theorem hint2024_mem : hint2024 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2024_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2024_entailed : EntailsClause compactCore hint2024 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2024 hint2024_mem

def hint2025 : CNF.Clause Nat := [(5710, false), (5720, false)]

theorem hint2025_binding : compactBlock007[232]? = some hint2025 := by
  rfl

theorem hint2025_mem : hint2025 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2025_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2025_entailed : EntailsClause compactCore hint2025 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2025 hint2025_mem

def hint2026 : CNF.Clause Nat := [(5711, false), (5720, false)]

theorem hint2026_binding : compactBlock007[233]? = some hint2026 := by
  rfl

theorem hint2026_mem : hint2026 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2026_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2026_entailed : EntailsClause compactCore hint2026 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2026 hint2026_mem

def hint2027 : CNF.Clause Nat := [(5712, false), (5720, false)]

theorem hint2027_binding : compactBlock007[234]? = some hint2027 := by
  rfl

theorem hint2027_mem : hint2027 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2027_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2027_entailed : EntailsClause compactCore hint2027 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2027 hint2027_mem

def hint2028 : CNF.Clause Nat := [(5713, false), (5720, false)]

theorem hint2028_binding : compactBlock007[235]? = some hint2028 := by
  rfl

theorem hint2028_mem : hint2028 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2028_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2028_entailed : EntailsClause compactCore hint2028 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2028 hint2028_mem

def hint2029 : CNF.Clause Nat := [(5714, false), (5720, false)]

theorem hint2029_binding : compactBlock007[236]? = some hint2029 := by
  rfl

theorem hint2029_mem : hint2029 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2029_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2029_entailed : EntailsClause compactCore hint2029 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2029 hint2029_mem

def hint2030 : CNF.Clause Nat := [(5715, false), (5720, false)]

theorem hint2030_binding : compactBlock007[237]? = some hint2030 := by
  rfl

theorem hint2030_mem : hint2030 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2030_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2030_entailed : EntailsClause compactCore hint2030 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2030 hint2030_mem

def hint2031 : CNF.Clause Nat := [(5716, false), (5720, false)]

theorem hint2031_binding : compactBlock007[238]? = some hint2031 := by
  rfl

theorem hint2031_mem : hint2031 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2031_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2031_entailed : EntailsClause compactCore hint2031 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2031 hint2031_mem

def hint2032 : CNF.Clause Nat := [(5717, false), (5720, false)]

theorem hint2032_binding : compactBlock007[239]? = some hint2032 := by
  rfl

theorem hint2032_mem : hint2032 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2032_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2032_entailed : EntailsClause compactCore hint2032 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2032 hint2032_mem

def hint2033 : CNF.Clause Nat := [(5718, false), (5720, false)]

theorem hint2033_binding : compactBlock007[240]? = some hint2033 := by
  rfl

theorem hint2033_mem : hint2033 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2033_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2033_entailed : EntailsClause compactCore hint2033 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2033 hint2033_mem

def hint2034 : CNF.Clause Nat := [(5719, false), (5720, false)]

theorem hint2034_binding : compactBlock007[241]? = some hint2034 := by
  rfl

theorem hint2034_mem : hint2034 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2034_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2034_entailed : EntailsClause compactCore hint2034 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2034 hint2034_mem

def hint2035 : CNF.Clause Nat := [(5720, false), (5721, false)]

theorem hint2035_binding : compactBlock007[242]? = some hint2035 := by
  rfl

theorem hint2035_mem : hint2035 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2035_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2035_entailed : EntailsClause compactCore hint2035 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2035 hint2035_mem

def hint2036 : CNF.Clause Nat := [(5720, false), (5722, false)]

theorem hint2036_binding : compactBlock007[243]? = some hint2036 := by
  rfl

theorem hint2036_mem : hint2036 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2036_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2036_entailed : EntailsClause compactCore hint2036 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2036 hint2036_mem

def hint2037 : CNF.Clause Nat := [(5720, false), (5723, false)]

theorem hint2037_binding : compactBlock007[244]? = some hint2037 := by
  rfl

theorem hint2037_mem : hint2037 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2037_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2037_entailed : EntailsClause compactCore hint2037 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2037 hint2037_mem

def hint2038 : CNF.Clause Nat := [(5720, false), (5724, false)]

theorem hint2038_binding : compactBlock007[245]? = some hint2038 := by
  rfl

theorem hint2038_mem : hint2038 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2038_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2038_entailed : EntailsClause compactCore hint2038 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2038 hint2038_mem

def hint2039 : CNF.Clause Nat := [(5720, false), (5725, false)]

theorem hint2039_binding : compactBlock007[246]? = some hint2039 := by
  rfl

theorem hint2039_mem : hint2039 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2039_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2039_entailed : EntailsClause compactCore hint2039 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2039 hint2039_mem

def hint2040 : CNF.Clause Nat := [(5720, false), (5726, false)]

theorem hint2040_binding : compactBlock007[247]? = some hint2040 := by
  rfl

theorem hint2040_mem : hint2040 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2040_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2040_entailed : EntailsClause compactCore hint2040 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2040 hint2040_mem

def hint2041 : CNF.Clause Nat := [(5720, false), (5727, false)]

theorem hint2041_binding : compactBlock007[248]? = some hint2041 := by
  rfl

theorem hint2041_mem : hint2041 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2041_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2041_entailed : EntailsClause compactCore hint2041 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2041 hint2041_mem

def hint2042 : CNF.Clause Nat := [(5720, false), (5728, false)]

theorem hint2042_binding : compactBlock007[249]? = some hint2042 := by
  rfl

theorem hint2042_mem : hint2042 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2042_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2042_entailed : EntailsClause compactCore hint2042 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2042 hint2042_mem

def hint2043 : CNF.Clause Nat := [(5720, false), (5729, false)]

theorem hint2043_binding : compactBlock007[250]? = some hint2043 := by
  rfl

theorem hint2043_mem : hint2043 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2043_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2043_entailed : EntailsClause compactCore hint2043 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2043 hint2043_mem

def hint2044 : CNF.Clause Nat := [(4893, false), (110, false), (5708, true)]

theorem hint2044_binding : compactBlock007[251]? = some hint2044 := by
  rfl

theorem hint2044_mem : hint2044 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2044_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2044_entailed : EntailsClause compactCore hint2044 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2044 hint2044_mem

def hint2045 : CNF.Clause Nat := [(4893, false), (111, false), (5709, true)]

theorem hint2045_binding : compactBlock007[252]? = some hint2045 := by
  rfl

theorem hint2045_mem : hint2045 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2045_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2045_entailed : EntailsClause compactCore hint2045 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2045 hint2045_mem

def hint2046 : CNF.Clause Nat := [(4893, false), (112, false), (5710, true)]

theorem hint2046_binding : compactBlock007[253]? = some hint2046 := by
  rfl

theorem hint2046_mem : hint2046 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2046_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2046_entailed : EntailsClause compactCore hint2046 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2046 hint2046_mem

def hint2047 : CNF.Clause Nat := [(4893, false), (113, false), (5711, true)]

theorem hint2047_binding : compactBlock007[254]? = some hint2047 := by
  rfl

theorem hint2047_mem : hint2047 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2047_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2047_entailed : EntailsClause compactCore hint2047 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2047 hint2047_mem

def hint2048 : CNF.Clause Nat := [(4893, false), (114, false), (5712, true)]

theorem hint2048_binding : compactBlock007[255]? = some hint2048 := by
  rfl

theorem hint2048_mem : hint2048 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock007, ?_, List.mem_of_getElem? hint2048_binding⟩
  exact List.mem_of_getElem? (i := 7) rfl

theorem hint2048_entailed : EntailsClause compactCore hint2048 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2048 hint2048_mem

def hint2049 : CNF.Clause Nat := [(4893, false), (115, false), (5713, true)]

theorem hint2049_binding : compactBlock008[0]? = some hint2049 := by
  rfl

theorem hint2049_mem : hint2049 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2049_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2049_entailed : EntailsClause compactCore hint2049 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2049 hint2049_mem

def hint2050 : CNF.Clause Nat := [(4893, false), (116, false), (5714, true)]

theorem hint2050_binding : compactBlock008[1]? = some hint2050 := by
  rfl

theorem hint2050_mem : hint2050 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2050_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2050_entailed : EntailsClause compactCore hint2050 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2050 hint2050_mem

def hint2051 : CNF.Clause Nat := [(4893, false), (117, false), (5715, true)]

theorem hint2051_binding : compactBlock008[2]? = some hint2051 := by
  rfl

theorem hint2051_mem : hint2051 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2051_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2051_entailed : EntailsClause compactCore hint2051 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2051 hint2051_mem

def hint2052 : CNF.Clause Nat := [(4893, false), (118, false), (5716, true)]

theorem hint2052_binding : compactBlock008[3]? = some hint2052 := by
  rfl

theorem hint2052_mem : hint2052 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2052_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2052_entailed : EntailsClause compactCore hint2052 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2052 hint2052_mem

def hint2053 : CNF.Clause Nat := [(4893, false), (119, false), (5717, true)]

theorem hint2053_binding : compactBlock008[4]? = some hint2053 := by
  rfl

theorem hint2053_mem : hint2053 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2053_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2053_entailed : EntailsClause compactCore hint2053 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2053 hint2053_mem

def hint2054 : CNF.Clause Nat := [(4893, false), (120, false), (5718, true)]

theorem hint2054_binding : compactBlock008[5]? = some hint2054 := by
  rfl

theorem hint2054_mem : hint2054 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2054_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2054_entailed : EntailsClause compactCore hint2054 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2054 hint2054_mem

def hint2055 : CNF.Clause Nat := [(4893, false), (121, false), (5719, true)]

theorem hint2055_binding : compactBlock008[6]? = some hint2055 := by
  rfl

theorem hint2055_mem : hint2055 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2055_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2055_entailed : EntailsClause compactCore hint2055 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2055 hint2055_mem

def hint2056 : CNF.Clause Nat := [(4893, false), (123, false), (5721, true)]

theorem hint2056_binding : compactBlock008[7]? = some hint2056 := by
  rfl

theorem hint2056_mem : hint2056 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2056_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2056_entailed : EntailsClause compactCore hint2056 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2056 hint2056_mem

def hint2057 : CNF.Clause Nat := [(4893, false), (124, false), (5722, true)]

theorem hint2057_binding : compactBlock008[8]? = some hint2057 := by
  rfl

theorem hint2057_mem : hint2057 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2057_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2057_entailed : EntailsClause compactCore hint2057 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2057 hint2057_mem

def hint2058 : CNF.Clause Nat := [(4893, false), (125, false), (5723, true)]

theorem hint2058_binding : compactBlock008[9]? = some hint2058 := by
  rfl

theorem hint2058_mem : hint2058 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2058_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2058_entailed : EntailsClause compactCore hint2058 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2058 hint2058_mem

def hint2059 : CNF.Clause Nat := [(4893, false), (126, false), (5724, true)]

theorem hint2059_binding : compactBlock008[10]? = some hint2059 := by
  rfl

theorem hint2059_mem : hint2059 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2059_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2059_entailed : EntailsClause compactCore hint2059 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2059 hint2059_mem

def hint2060 : CNF.Clause Nat := [(4893, false), (127, false), (5725, true)]

theorem hint2060_binding : compactBlock008[11]? = some hint2060 := by
  rfl

theorem hint2060_mem : hint2060 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2060_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2060_entailed : EntailsClause compactCore hint2060 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2060 hint2060_mem

def hint2061 : CNF.Clause Nat := [(4893, false), (128, false), (5726, true)]

theorem hint2061_binding : compactBlock008[12]? = some hint2061 := by
  rfl

theorem hint2061_mem : hint2061 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2061_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2061_entailed : EntailsClause compactCore hint2061 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2061 hint2061_mem

def hint2062 : CNF.Clause Nat := [(4893, false), (129, false), (5727, true)]

theorem hint2062_binding : compactBlock008[13]? = some hint2062 := by
  rfl

theorem hint2062_mem : hint2062 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2062_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2062_entailed : EntailsClause compactCore hint2062 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2062 hint2062_mem

def hint2063 : CNF.Clause Nat := [(4893, false), (130, false), (5728, true)]

theorem hint2063_binding : compactBlock008[14]? = some hint2063 := by
  rfl

theorem hint2063_mem : hint2063 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2063_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2063_entailed : EntailsClause compactCore hint2063 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2063 hint2063_mem

def hint2064 : CNF.Clause Nat := [(4893, false), (131, false), (5729, true)]

theorem hint2064_binding : compactBlock008[15]? = some hint2064 := by
  rfl

theorem hint2064_mem : hint2064 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock008, ?_, List.mem_of_getElem? hint2064_binding⟩
  exact List.mem_of_getElem? (i := 8) rfl

theorem hint2064_entailed : EntailsClause compactCore hint2064 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2064 hint2064_mem

def hint2341 : CNF.Clause Nat := [(4893, false), (6044, true), (4917, false)]

theorem hint2341_binding : compactBlock009[36]? = some hint2341 := by
  rfl

theorem hint2341_mem : hint2341 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock009, ?_, List.mem_of_getElem? hint2341_binding⟩
  exact List.mem_of_getElem? (i := 9) rfl

theorem hint2341_entailed : EntailsClause compactCore hint2341 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2341 hint2341_mem

def hint2342 : CNF.Clause Nat := [(6044, false)]

theorem hint2342_binding : compactBlock009[37]? = some hint2342 := by
  rfl

theorem hint2342_mem : hint2342 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock009, ?_, List.mem_of_getElem? hint2342_binding⟩
  exact List.mem_of_getElem? (i := 9) rfl

theorem hint2342_entailed : EntailsClause compactCore hint2342 := by
  intro a ha
  exact List.all_eq_true.mp ha hint2342 hint2342_mem

def hint9583 : CNF.Clause Nat := [(5301, true)]

theorem hint9583_binding : compactBlock037[110]? = some hint9583 := by
  rfl

theorem hint9583_mem : hint9583 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9583_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9583_entailed : EntailsClause compactCore hint9583 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9583 hint9583_mem

def hint9586 : CNF.Clause Nat := [(5326, true)]

theorem hint9586_binding : compactBlock037[113]? = some hint9586 := by
  rfl

theorem hint9586_mem : hint9586 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9586_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9586_entailed : EntailsClause compactCore hint9586 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9586 hint9586_mem

def hint9588 : CNF.Clause Nat := [(5720, true)]

theorem hint9588_binding : compactBlock037[115]? = some hint9588 := by
  rfl

theorem hint9588_mem : hint9588 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9588_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9588_entailed : EntailsClause compactCore hint9588 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9588 hint9588_mem

def hint9589 : CNF.Clause Nat := [(4907, true)]

theorem hint9589_binding : compactBlock037[116]? = some hint9589 := by
  rfl

theorem hint9589_mem : hint9589 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9589_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9589_entailed : EntailsClause compactCore hint9589 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9589 hint9589_mem

def hint9591 : CNF.Clause Nat := [(4950, true)]

theorem hint9591_binding : compactBlock037[118]? = some hint9591 := by
  rfl

theorem hint9591_mem : hint9591 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9591_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9591_entailed : EntailsClause compactCore hint9591 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9591 hint9591_mem

def hint9594 : CNF.Clause Nat := [(5641, true)]

theorem hint9594_binding : compactBlock037[121]? = some hint9594 := by
  rfl

theorem hint9594_mem : hint9594 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9594_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9594_entailed : EntailsClause compactCore hint9594 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9594 hint9594_mem

def hint9597 : CNF.Clause Nat := [(10210, false), (15, false), (10226, true)]

theorem hint9597_binding : compactBlock037[124]? = some hint9597 := by
  rfl

theorem hint9597_mem : hint9597 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9597_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9597_entailed : EntailsClause compactCore hint9597 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9597 hint9597_mem

def hint9610 : CNF.Clause Nat := [(10210, false), (106, false), (10229, true)]

theorem hint9610_binding : compactBlock037[137]? = some hint9610 := by
  rfl

theorem hint9610_mem : hint9610 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9610_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9610_entailed : EntailsClause compactCore hint9610 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9610 hint9610_mem

def hint9611 : CNF.Clause Nat := [(10210, false), (122, false), (10223, true)]

theorem hint9611_binding : compactBlock037[138]? = some hint9611 := by
  rfl

theorem hint9611_mem : hint9611 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9611_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9611_entailed : EntailsClause compactCore hint9611 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9611 hint9611_mem

def hint9612 : CNF.Clause Nat := [(10210, false), (145, false), (10224, true)]

theorem hint9612_binding : compactBlock037[139]? = some hint9612 := by
  rfl

theorem hint9612_mem : hint9612 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock037, ?_, List.mem_of_getElem? hint9612_binding⟩
  exact List.mem_of_getElem? (i := 37) rfl

theorem hint9612_entailed : EntailsClause compactCore hint9612 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9612 hint9612_mem

def hint9903 : CNF.Clause Nat := [(10218, false), (1903, false), (10221, true)]

theorem hint9903_binding : compactBlock038[174]? = some hint9903 := by
  rfl

theorem hint9903_mem : hint9903 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock038, ?_, List.mem_of_getElem? hint9903_binding⟩
  exact List.mem_of_getElem? (i := 38) rfl

theorem hint9903_entailed : EntailsClause compactCore hint9903 := by
  intro a ha
  exact List.all_eq_true.mp ha hint9903 hint9903_mem

def hint10030 : CNF.Clause Nat := [(10221, false), (5283, false)]

theorem hint10030_binding : compactBlock039[45]? = some hint10030 := by
  rfl

theorem hint10030_mem : hint10030 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10030_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10030_entailed : EntailsClause compactCore hint10030 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10030 hint10030_mem

def hint10096 : CNF.Clause Nat := [(10222, false), (2573, false), (10231, true)]

theorem hint10096_binding : compactBlock039[111]? = some hint10096 := by
  rfl

theorem hint10096_mem : hint10096 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10096_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10096_entailed : EntailsClause compactCore hint10096 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10096 hint10096_mem

def hint10097 : CNF.Clause Nat := [(10222, false), (2574, false), (10232, true)]

theorem hint10097_binding : compactBlock039[112]? = some hint10097 := by
  rfl

theorem hint10097_mem : hint10097 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10097_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10097_entailed : EntailsClause compactCore hint10097 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10097 hint10097_mem

def hint10098 : CNF.Clause Nat := [(10222, false), (2575, false), (10211, true)]

theorem hint10098_binding : compactBlock039[113]? = some hint10098 := by
  rfl

theorem hint10098_mem : hint10098 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10098_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10098_entailed : EntailsClause compactCore hint10098 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10098 hint10098_mem

def hint10101 : CNF.Clause Nat := [(10222, false), (2578, false), (10214, true)]

theorem hint10101_binding : compactBlock039[116]? = some hint10101 := by
  rfl

theorem hint10101_mem : hint10101 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10101_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10101_entailed : EntailsClause compactCore hint10101 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10101 hint10101_mem

def hint10102 : CNF.Clause Nat := [(10222, false), (2581, false), (10217, true)]

theorem hint10102_binding : compactBlock039[117]? = some hint10102 := by
  rfl

theorem hint10102_mem : hint10102 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10102_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10102_entailed : EntailsClause compactCore hint10102 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10102 hint10102_mem

def hint10104 : CNF.Clause Nat := [(10222, false), (2592, false), (10228, true)]

theorem hint10104_binding : compactBlock039[119]? = some hint10104 := by
  rfl

theorem hint10104_mem : hint10104 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10104_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10104_entailed : EntailsClause compactCore hint10104 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10104 hint10104_mem

def hint10105 : CNF.Clause Nat := [(10222, false), (2595, false), (10231, true)]

theorem hint10105_binding : compactBlock039[120]? = some hint10105 := by
  rfl

theorem hint10105_mem : hint10105 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10105_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10105_entailed : EntailsClause compactCore hint10105 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10105 hint10105_mem

def hint10106 : CNF.Clause Nat := [(10222, false), (2596, false), (10232, true)]

theorem hint10106_binding : compactBlock039[121]? = some hint10106 := by
  rfl

theorem hint10106_mem : hint10106 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10106_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10106_entailed : EntailsClause compactCore hint10106 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10106 hint10106_mem

def hint10109 : CNF.Clause Nat := [(10223, false), (2691, false), (10217, true)]

theorem hint10109_binding : compactBlock039[124]? = some hint10109 := by
  rfl

theorem hint10109_mem : hint10109 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10109_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10109_entailed : EntailsClause compactCore hint10109 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10109 hint10109_mem

def hint10112 : CNF.Clause Nat := [(10223, false), (2702, false), (10228, true)]

theorem hint10112_binding : compactBlock039[127]? = some hint10112 := by
  rfl

theorem hint10112_mem : hint10112 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10112_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10112_entailed : EntailsClause compactCore hint10112 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10112 hint10112_mem

def hint10113 : CNF.Clause Nat := [(10223, false), (2705, false), (10231, true)]

theorem hint10113_binding : compactBlock039[128]? = some hint10113 := by
  rfl

theorem hint10113_mem : hint10113 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10113_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10113_entailed : EntailsClause compactCore hint10113 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10113 hint10113_mem

def hint10114 : CNF.Clause Nat := [(10223, false), (2706, false), (10232, true)]

theorem hint10114_binding : compactBlock039[129]? = some hint10114 := by
  rfl

theorem hint10114_mem : hint10114 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10114_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10114_entailed : EntailsClause compactCore hint10114 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10114 hint10114_mem

def hint10118 : CNF.Clause Nat := [(10223, false), (2724, false), (10228, true)]

theorem hint10118_binding : compactBlock039[133]? = some hint10118 := by
  rfl

theorem hint10118_mem : hint10118 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10118_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10118_entailed : EntailsClause compactCore hint10118 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10118 hint10118_mem

def hint10119 : CNF.Clause Nat := [(10223, false), (2727, false), (10231, true)]

theorem hint10119_binding : compactBlock039[134]? = some hint10119 := by
  rfl

theorem hint10119_mem : hint10119 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10119_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10119_entailed : EntailsClause compactCore hint10119 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10119 hint10119_mem

def hint10120 : CNF.Clause Nat := [(10223, false), (2728, false), (10232, true)]

theorem hint10120_binding : compactBlock039[135]? = some hint10120 := by
  rfl

theorem hint10120_mem : hint10120 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10120_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10120_entailed : EntailsClause compactCore hint10120 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10120 hint10120_mem

def hint10123 : CNF.Clause Nat := [(10223, false), (2732, false), (10214, true)]

theorem hint10123_binding : compactBlock039[138]? = some hint10123 := by
  rfl

theorem hint10123_mem : hint10123 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10123_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10123_entailed : EntailsClause compactCore hint10123 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10123 hint10123_mem

def hint10124 : CNF.Clause Nat := [(10223, false), (2734, false), (10216, true)]

theorem hint10124_binding : compactBlock039[139]? = some hint10124 := by
  rfl

theorem hint10124_mem : hint10124 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10124_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10124_entailed : EntailsClause compactCore hint10124 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10124 hint10124_mem

def hint10125 : CNF.Clause Nat := [(10223, false), (2735, false), (10217, true)]

theorem hint10125_binding : compactBlock039[140]? = some hint10125 := by
  rfl

theorem hint10125_mem : hint10125 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10125_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10125_entailed : EntailsClause compactCore hint10125 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10125 hint10125_mem

def hint10127 : CNF.Clause Nat := [(10223, false), (2745, false), (10227, true)]

theorem hint10127_binding : compactBlock039[142]? = some hint10127 := by
  rfl

theorem hint10127_mem : hint10127 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10127_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10127_entailed : EntailsClause compactCore hint10127 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10127 hint10127_mem

def hint10128 : CNF.Clause Nat := [(10223, false), (2746, false), (10228, true)]

theorem hint10128_binding : compactBlock039[143]? = some hint10128 := by
  rfl

theorem hint10128_mem : hint10128 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10128_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10128_entailed : EntailsClause compactCore hint10128 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10128 hint10128_mem

def hint10129 : CNF.Clause Nat := [(10223, false), (2749, false), (10231, true)]

theorem hint10129_binding : compactBlock039[144]? = some hint10129 := by
  rfl

theorem hint10129_mem : hint10129 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10129_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10129_entailed : EntailsClause compactCore hint10129 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10129 hint10129_mem

def hint10130 : CNF.Clause Nat := [(10223, false), (2750, false), (10232, true)]

theorem hint10130_binding : compactBlock039[145]? = some hint10130 := by
  rfl

theorem hint10130_mem : hint10130 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10130_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10130_entailed : EntailsClause compactCore hint10130 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10130 hint10130_mem

def hint10134 : CNF.Clause Nat := [(10223, false), (2768, false), (10228, true)]

theorem hint10134_binding : compactBlock039[149]? = some hint10134 := by
  rfl

theorem hint10134_mem : hint10134 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10134_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10134_entailed : EntailsClause compactCore hint10134 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10134 hint10134_mem

def hint10135 : CNF.Clause Nat := [(10223, false), (2771, false), (10231, true)]

theorem hint10135_binding : compactBlock039[150]? = some hint10135 := by
  rfl

theorem hint10135_mem : hint10135 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10135_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10135_entailed : EntailsClause compactCore hint10135 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10135 hint10135_mem

def hint10136 : CNF.Clause Nat := [(10223, false), (2772, false), (10232, true)]

theorem hint10136_binding : compactBlock039[151]? = some hint10136 := by
  rfl

theorem hint10136_mem : hint10136 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10136_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10136_entailed : EntailsClause compactCore hint10136 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10136 hint10136_mem

def hint10140 : CNF.Clause Nat := [(10223, false), (2790, false), (10228, true)]

theorem hint10140_binding : compactBlock039[155]? = some hint10140 := by
  rfl

theorem hint10140_mem : hint10140 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10140_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10140_entailed : EntailsClause compactCore hint10140 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10140 hint10140_mem

def hint10141 : CNF.Clause Nat := [(10223, false), (2793, false), (10231, true)]

theorem hint10141_binding : compactBlock039[156]? = some hint10141 := by
  rfl

theorem hint10141_mem : hint10141 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10141_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10141_entailed : EntailsClause compactCore hint10141 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10141 hint10141_mem

def hint10142 : CNF.Clause Nat := [(10223, false), (2794, false), (10232, true)]

theorem hint10142_binding : compactBlock039[157]? = some hint10142 := by
  rfl

theorem hint10142_mem : hint10142 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10142_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10142_entailed : EntailsClause compactCore hint10142 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10142 hint10142_mem

def hint10145 : CNF.Clause Nat := [(10223, false), (2798, false), (10214, true)]

theorem hint10145_binding : compactBlock039[160]? = some hint10145 := by
  rfl

theorem hint10145_mem : hint10145 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10145_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10145_entailed : EntailsClause compactCore hint10145 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10145 hint10145_mem

def hint10146 : CNF.Clause Nat := [(10223, false), (2800, false), (10216, true)]

theorem hint10146_binding : compactBlock039[161]? = some hint10146 := by
  rfl

theorem hint10146_mem : hint10146 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10146_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10146_entailed : EntailsClause compactCore hint10146 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10146 hint10146_mem

def hint10147 : CNF.Clause Nat := [(10223, false), (2801, false), (10217, true)]

theorem hint10147_binding : compactBlock039[162]? = some hint10147 := by
  rfl

theorem hint10147_mem : hint10147 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10147_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10147_entailed : EntailsClause compactCore hint10147 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10147 hint10147_mem

def hint10148 : CNF.Clause Nat := [(10223, false), (2812, false), (10228, true)]

theorem hint10148_binding : compactBlock039[163]? = some hint10148 := by
  rfl

theorem hint10148_mem : hint10148 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10148_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10148_entailed : EntailsClause compactCore hint10148 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10148 hint10148_mem

def hint10149 : CNF.Clause Nat := [(10223, false), (2815, false), (10231, true)]

theorem hint10149_binding : compactBlock039[164]? = some hint10149 := by
  rfl

theorem hint10149_mem : hint10149 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10149_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10149_entailed : EntailsClause compactCore hint10149 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10149 hint10149_mem

def hint10150 : CNF.Clause Nat := [(10223, false), (2816, false), (10232, true)]

theorem hint10150_binding : compactBlock039[165]? = some hint10150 := by
  rfl

theorem hint10150_mem : hint10150 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10150_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10150_entailed : EntailsClause compactCore hint10150 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10150 hint10150_mem

def hint10153 : CNF.Clause Nat := [(10223, false), (2820, false), (10214, true)]

theorem hint10153_binding : compactBlock039[168]? = some hint10153 := by
  rfl

theorem hint10153_mem : hint10153 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10153_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10153_entailed : EntailsClause compactCore hint10153 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10153 hint10153_mem

def hint10155 : CNF.Clause Nat := [(10223, false), (2834, false), (10228, true)]

theorem hint10155_binding : compactBlock039[170]? = some hint10155 := by
  rfl

theorem hint10155_mem : hint10155 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10155_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10155_entailed : EntailsClause compactCore hint10155 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10155 hint10155_mem

def hint10156 : CNF.Clause Nat := [(10223, false), (2837, false), (10231, true)]

theorem hint10156_binding : compactBlock039[171]? = some hint10156 := by
  rfl

theorem hint10156_mem : hint10156 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10156_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10156_entailed : EntailsClause compactCore hint10156 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10156 hint10156_mem

def hint10157 : CNF.Clause Nat := [(10223, false), (2838, false), (10232, true)]

theorem hint10157_binding : compactBlock039[172]? = some hint10157 := by
  rfl

theorem hint10157_mem : hint10157 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10157_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10157_entailed : EntailsClause compactCore hint10157 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10157 hint10157_mem

def hint10160 : CNF.Clause Nat := [(10223, false), (2842, false), (10214, true)]

theorem hint10160_binding : compactBlock039[175]? = some hint10160 := by
  rfl

theorem hint10160_mem : hint10160 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10160_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10160_entailed : EntailsClause compactCore hint10160 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10160 hint10160_mem

def hint10161 : CNF.Clause Nat := [(10223, false), (2844, false), (10216, true)]

theorem hint10161_binding : compactBlock039[176]? = some hint10161 := by
  rfl

theorem hint10161_mem : hint10161 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10161_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10161_entailed : EntailsClause compactCore hint10161 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10161 hint10161_mem

def hint10162 : CNF.Clause Nat := [(10223, false), (2845, false), (10217, true)]

theorem hint10162_binding : compactBlock039[177]? = some hint10162 := by
  rfl

theorem hint10162_mem : hint10162 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10162_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10162_entailed : EntailsClause compactCore hint10162 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10162 hint10162_mem

def hint10164 : CNF.Clause Nat := [(10223, false), (2856, false), (10228, true)]

theorem hint10164_binding : compactBlock039[179]? = some hint10164 := by
  rfl

theorem hint10164_mem : hint10164 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10164_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10164_entailed : EntailsClause compactCore hint10164 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10164 hint10164_mem

def hint10165 : CNF.Clause Nat := [(10223, false), (2859, false), (10231, true)]

theorem hint10165_binding : compactBlock039[180]? = some hint10165 := by
  rfl

theorem hint10165_mem : hint10165 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10165_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10165_entailed : EntailsClause compactCore hint10165 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10165 hint10165_mem

def hint10166 : CNF.Clause Nat := [(10223, false), (2860, false), (10232, true)]

theorem hint10166_binding : compactBlock039[181]? = some hint10166 := by
  rfl

theorem hint10166_mem : hint10166 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10166_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10166_entailed : EntailsClause compactCore hint10166 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10166 hint10166_mem

def hint10167 : CNF.Clause Nat := [(10224, false), (2927, false), (10211, true)]

theorem hint10167_binding : compactBlock039[182]? = some hint10167 := by
  rfl

theorem hint10167_mem : hint10167 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10167_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10167_entailed : EntailsClause compactCore hint10167 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10167 hint10167_mem

def hint10170 : CNF.Clause Nat := [(10224, false), (2933, false), (10217, true)]

theorem hint10170_binding : compactBlock039[185]? = some hint10170 := by
  rfl

theorem hint10170_mem : hint10170 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10170_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10170_entailed : EntailsClause compactCore hint10170 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10170 hint10170_mem

def hint10172 : CNF.Clause Nat := [(10224, false), (2944, false), (10228, true)]

theorem hint10172_binding : compactBlock039[187]? = some hint10172 := by
  rfl

theorem hint10172_mem : hint10172 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10172_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10172_entailed : EntailsClause compactCore hint10172 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10172 hint10172_mem

def hint10173 : CNF.Clause Nat := [(10224, false), (2947, false), (10231, true)]

theorem hint10173_binding : compactBlock039[188]? = some hint10173 := by
  rfl

theorem hint10173_mem : hint10173 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10173_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10173_entailed : EntailsClause compactCore hint10173 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10173 hint10173_mem

def hint10174 : CNF.Clause Nat := [(10224, false), (2948, false), (10232, true)]

theorem hint10174_binding : compactBlock039[189]? = some hint10174 := by
  rfl

theorem hint10174_mem : hint10174 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10174_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10174_entailed : EntailsClause compactCore hint10174 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10174 hint10174_mem

def hint10175 : CNF.Clause Nat := [(10224, false), (2949, false), (10211, true)]

theorem hint10175_binding : compactBlock039[190]? = some hint10175 := by
  rfl

theorem hint10175_mem : hint10175 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10175_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10175_entailed : EntailsClause compactCore hint10175 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10175 hint10175_mem

def hint10178 : CNF.Clause Nat := [(10224, false), (2955, false), (10217, true)]

theorem hint10178_binding : compactBlock039[193]? = some hint10178 := by
  rfl

theorem hint10178_mem : hint10178 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10178_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10178_entailed : EntailsClause compactCore hint10178 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10178 hint10178_mem

def hint10180 : CNF.Clause Nat := [(10224, false), (2966, false), (10228, true)]

theorem hint10180_binding : compactBlock039[195]? = some hint10180 := by
  rfl

theorem hint10180_mem : hint10180 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10180_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10180_entailed : EntailsClause compactCore hint10180 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10180 hint10180_mem

def hint10181 : CNF.Clause Nat := [(10224, false), (2969, false), (10231, true)]

theorem hint10181_binding : compactBlock039[196]? = some hint10181 := by
  rfl

theorem hint10181_mem : hint10181 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10181_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10181_entailed : EntailsClause compactCore hint10181 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10181 hint10181_mem

def hint10182 : CNF.Clause Nat := [(10224, false), (2970, false), (10232, true)]

theorem hint10182_binding : compactBlock039[197]? = some hint10182 := by
  rfl

theorem hint10182_mem : hint10182 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10182_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10182_entailed : EntailsClause compactCore hint10182 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10182 hint10182_mem

def hint10183 : CNF.Clause Nat := [(10224, false), (2971, false), (10211, true)]

theorem hint10183_binding : compactBlock039[198]? = some hint10183 := by
  rfl

theorem hint10183_mem : hint10183 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10183_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10183_entailed : EntailsClause compactCore hint10183 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10183 hint10183_mem

def hint10187 : CNF.Clause Nat := [(10224, false), (2988, false), (10228, true)]

theorem hint10187_binding : compactBlock039[202]? = some hint10187 := by
  rfl

theorem hint10187_mem : hint10187 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10187_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10187_entailed : EntailsClause compactCore hint10187 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10187 hint10187_mem

def hint10188 : CNF.Clause Nat := [(10224, false), (2991, false), (10231, true)]

theorem hint10188_binding : compactBlock039[203]? = some hint10188 := by
  rfl

theorem hint10188_mem : hint10188 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10188_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10188_entailed : EntailsClause compactCore hint10188 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10188 hint10188_mem

def hint10189 : CNF.Clause Nat := [(10224, false), (2992, false), (10232, true)]

theorem hint10189_binding : compactBlock039[204]? = some hint10189 := by
  rfl

theorem hint10189_mem : hint10189 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10189_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10189_entailed : EntailsClause compactCore hint10189 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10189 hint10189_mem

def hint10190 : CNF.Clause Nat := [(10224, false), (2993, false), (10211, true)]

theorem hint10190_binding : compactBlock039[205]? = some hint10190 := by
  rfl

theorem hint10190_mem : hint10190 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10190_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10190_entailed : EntailsClause compactCore hint10190 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10190 hint10190_mem

def hint10195 : CNF.Clause Nat := [(10224, false), (3010, false), (10228, true)]

theorem hint10195_binding : compactBlock039[210]? = some hint10195 := by
  rfl

theorem hint10195_mem : hint10195 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10195_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10195_entailed : EntailsClause compactCore hint10195 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10195 hint10195_mem

def hint10196 : CNF.Clause Nat := [(10224, false), (3013, false), (10231, true)]

theorem hint10196_binding : compactBlock039[211]? = some hint10196 := by
  rfl

theorem hint10196_mem : hint10196 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10196_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10196_entailed : EntailsClause compactCore hint10196 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10196 hint10196_mem

def hint10197 : CNF.Clause Nat := [(10224, false), (3015, false), (10211, true)]

theorem hint10197_binding : compactBlock039[212]? = some hint10197 := by
  rfl

theorem hint10197_mem : hint10197 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10197_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10197_entailed : EntailsClause compactCore hint10197 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10197 hint10197_mem

def hint10200 : CNF.Clause Nat := [(10224, false), (3018, false), (10214, true)]

theorem hint10200_binding : compactBlock039[215]? = some hint10200 := by
  rfl

theorem hint10200_mem : hint10200 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10200_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10200_entailed : EntailsClause compactCore hint10200 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10200 hint10200_mem

def hint10201 : CNF.Clause Nat := [(10224, false), (3021, false), (10217, true)]

theorem hint10201_binding : compactBlock039[216]? = some hint10201 := by
  rfl

theorem hint10201_mem : hint10201 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10201_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10201_entailed : EntailsClause compactCore hint10201 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10201 hint10201_mem

def hint10203 : CNF.Clause Nat := [(10224, false), (3032, false), (10228, true)]

theorem hint10203_binding : compactBlock039[218]? = some hint10203 := by
  rfl

theorem hint10203_mem : hint10203 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10203_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10203_entailed : EntailsClause compactCore hint10203 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10203 hint10203_mem

def hint10204 : CNF.Clause Nat := [(10224, false), (3035, false), (10231, true)]

theorem hint10204_binding : compactBlock039[219]? = some hint10204 := by
  rfl

theorem hint10204_mem : hint10204 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10204_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10204_entailed : EntailsClause compactCore hint10204 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10204 hint10204_mem

def hint10205 : CNF.Clause Nat := [(10224, false), (3036, false), (10232, true)]

theorem hint10205_binding : compactBlock039[220]? = some hint10205 := by
  rfl

theorem hint10205_mem : hint10205 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10205_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10205_entailed : EntailsClause compactCore hint10205 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10205 hint10205_mem

def hint10206 : CNF.Clause Nat := [(10224, false), (3037, false), (10211, true)]

theorem hint10206_binding : compactBlock039[221]? = some hint10206 := by
  rfl

theorem hint10206_mem : hint10206 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10206_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10206_entailed : EntailsClause compactCore hint10206 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10206 hint10206_mem

def hint10209 : CNF.Clause Nat := [(10224, false), (3040, false), (10214, true)]

theorem hint10209_binding : compactBlock039[224]? = some hint10209 := by
  rfl

theorem hint10209_mem : hint10209 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10209_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10209_entailed : EntailsClause compactCore hint10209 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10209 hint10209_mem

def hint10210 : CNF.Clause Nat := [(10224, false), (3043, false), (10217, true)]

theorem hint10210_binding : compactBlock039[225]? = some hint10210 := by
  rfl

theorem hint10210_mem : hint10210 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10210_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10210_entailed : EntailsClause compactCore hint10210 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10210 hint10210_mem

def hint10212 : CNF.Clause Nat := [(10224, false), (3054, false), (10228, true)]

theorem hint10212_binding : compactBlock039[227]? = some hint10212 := by
  rfl

theorem hint10212_mem : hint10212 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10212_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10212_entailed : EntailsClause compactCore hint10212 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10212 hint10212_mem

def hint10213 : CNF.Clause Nat := [(10224, false), (3057, false), (10231, true)]

theorem hint10213_binding : compactBlock039[228]? = some hint10213 := by
  rfl

theorem hint10213_mem : hint10213 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10213_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10213_entailed : EntailsClause compactCore hint10213 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10213 hint10213_mem

def hint10214 : CNF.Clause Nat := [(10224, false), (3058, false), (10232, true)]

theorem hint10214_binding : compactBlock039[229]? = some hint10214 := by
  rfl

theorem hint10214_mem : hint10214 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10214_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10214_entailed : EntailsClause compactCore hint10214 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10214 hint10214_mem

def hint10217 : CNF.Clause Nat := [(10226, false), (3150, false), (10214, true)]

theorem hint10217_binding : compactBlock039[232]? = some hint10217 := by
  rfl

theorem hint10217_mem : hint10217 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10217_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10217_entailed : EntailsClause compactCore hint10217 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10217 hint10217_mem

def hint10218 : CNF.Clause Nat := [(10226, false), (3153, false), (10217, true)]

theorem hint10218_binding : compactBlock039[233]? = some hint10218 := by
  rfl

theorem hint10218_mem : hint10218 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10218_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10218_entailed : EntailsClause compactCore hint10218 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10218 hint10218_mem

def hint10219 : CNF.Clause Nat := [(10226, false), (3164, false), (10228, true)]

theorem hint10219_binding : compactBlock039[234]? = some hint10219 := by
  rfl

theorem hint10219_mem : hint10219 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10219_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10219_entailed : EntailsClause compactCore hint10219 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10219 hint10219_mem

def hint10220 : CNF.Clause Nat := [(10226, false), (3167, false), (10231, true)]

theorem hint10220_binding : compactBlock039[235]? = some hint10220 := by
  rfl

theorem hint10220_mem : hint10220 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10220_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10220_entailed : EntailsClause compactCore hint10220 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10220 hint10220_mem

def hint10221 : CNF.Clause Nat := [(10226, false), (3168, false), (10232, true)]

theorem hint10221_binding : compactBlock039[236]? = some hint10221 := by
  rfl

theorem hint10221_mem : hint10221 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10221_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10221_entailed : EntailsClause compactCore hint10221 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10221 hint10221_mem

def hint10224 : CNF.Clause Nat := [(10226, false), (3172, false), (10214, true)]

theorem hint10224_binding : compactBlock039[239]? = some hint10224 := by
  rfl

theorem hint10224_mem : hint10224 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10224_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10224_entailed : EntailsClause compactCore hint10224 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10224 hint10224_mem

def hint10225 : CNF.Clause Nat := [(10226, false), (3175, false), (10217, true)]

theorem hint10225_binding : compactBlock039[240]? = some hint10225 := by
  rfl

theorem hint10225_mem : hint10225 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10225_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10225_entailed : EntailsClause compactCore hint10225 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10225 hint10225_mem

def hint10227 : CNF.Clause Nat := [(10226, false), (3186, false), (10228, true)]

theorem hint10227_binding : compactBlock039[242]? = some hint10227 := by
  rfl

theorem hint10227_mem : hint10227 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10227_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10227_entailed : EntailsClause compactCore hint10227 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10227 hint10227_mem

def hint10228 : CNF.Clause Nat := [(10226, false), (3189, false), (10231, true)]

theorem hint10228_binding : compactBlock039[243]? = some hint10228 := by
  rfl

theorem hint10228_mem : hint10228 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10228_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10228_entailed : EntailsClause compactCore hint10228 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10228 hint10228_mem

def hint10229 : CNF.Clause Nat := [(10226, false), (3190, false), (10232, true)]

theorem hint10229_binding : compactBlock039[244]? = some hint10229 := by
  rfl

theorem hint10229_mem : hint10229 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10229_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10229_entailed : EntailsClause compactCore hint10229 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10229 hint10229_mem

def hint10232 : CNF.Clause Nat := [(10226, false), (3194, false), (10214, true)]

theorem hint10232_binding : compactBlock039[247]? = some hint10232 := by
  rfl

theorem hint10232_mem : hint10232 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10232_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10232_entailed : EntailsClause compactCore hint10232 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10232 hint10232_mem

def hint10233 : CNF.Clause Nat := [(10226, false), (3197, false), (10217, true)]

theorem hint10233_binding : compactBlock039[248]? = some hint10233 := by
  rfl

theorem hint10233_mem : hint10233 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10233_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10233_entailed : EntailsClause compactCore hint10233 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10233 hint10233_mem

def hint10235 : CNF.Clause Nat := [(10226, false), (3208, false), (10228, true)]

theorem hint10235_binding : compactBlock039[250]? = some hint10235 := by
  rfl

theorem hint10235_mem : hint10235 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10235_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10235_entailed : EntailsClause compactCore hint10235 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10235 hint10235_mem

def hint10236 : CNF.Clause Nat := [(10226, false), (3211, false), (10231, true)]

theorem hint10236_binding : compactBlock039[251]? = some hint10236 := by
  rfl

theorem hint10236_mem : hint10236 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10236_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10236_entailed : EntailsClause compactCore hint10236 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10236 hint10236_mem

def hint10237 : CNF.Clause Nat := [(10226, false), (3212, false), (10232, true)]

theorem hint10237_binding : compactBlock039[252]? = some hint10237 := by
  rfl

theorem hint10237_mem : hint10237 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10237_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10237_entailed : EntailsClause compactCore hint10237 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10237 hint10237_mem

def hint10240 : CNF.Clause Nat := [(10226, false), (3216, false), (10214, true)]

theorem hint10240_binding : compactBlock039[255]? = some hint10240 := by
  rfl

theorem hint10240_mem : hint10240 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock039, ?_, List.mem_of_getElem? hint10240_binding⟩
  exact List.mem_of_getElem? (i := 39) rfl

theorem hint10240_entailed : EntailsClause compactCore hint10240 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10240 hint10240_mem

def hint10241 : CNF.Clause Nat := [(10226, false), (3219, false), (10217, true)]

theorem hint10241_binding : compactBlock040[0]? = some hint10241 := by
  rfl

theorem hint10241_mem : hint10241 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10241_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10241_entailed : EntailsClause compactCore hint10241 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10241 hint10241_mem

def hint10243 : CNF.Clause Nat := [(10226, false), (3230, false), (10228, true)]

theorem hint10243_binding : compactBlock040[2]? = some hint10243 := by
  rfl

theorem hint10243_mem : hint10243 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10243_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10243_entailed : EntailsClause compactCore hint10243 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10243 hint10243_mem

def hint10244 : CNF.Clause Nat := [(10226, false), (3233, false), (10231, true)]

theorem hint10244_binding : compactBlock040[3]? = some hint10244 := by
  rfl

theorem hint10244_mem : hint10244 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10244_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10244_entailed : EntailsClause compactCore hint10244 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10244 hint10244_mem

def hint10245 : CNF.Clause Nat := [(10226, false), (3234, false), (10232, true)]

theorem hint10245_binding : compactBlock040[4]? = some hint10245 := by
  rfl

theorem hint10245_mem : hint10245 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10245_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10245_entailed : EntailsClause compactCore hint10245 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10245 hint10245_mem

def hint10248 : CNF.Clause Nat := [(10226, false), (3241, false), (10217, true)]

theorem hint10248_binding : compactBlock040[7]? = some hint10248 := by
  rfl

theorem hint10248_mem : hint10248 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10248_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10248_entailed : EntailsClause compactCore hint10248 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10248 hint10248_mem

def hint10250 : CNF.Clause Nat := [(10226, false), (3252, false), (10228, true)]

theorem hint10250_binding : compactBlock040[9]? = some hint10250 := by
  rfl

theorem hint10250_mem : hint10250 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10250_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10250_entailed : EntailsClause compactCore hint10250 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10250 hint10250_mem

def hint10251 : CNF.Clause Nat := [(10226, false), (3255, false), (10231, true)]

theorem hint10251_binding : compactBlock040[10]? = some hint10251 := by
  rfl

theorem hint10251_mem : hint10251 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10251_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10251_entailed : EntailsClause compactCore hint10251 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10251 hint10251_mem

def hint10252 : CNF.Clause Nat := [(10226, false), (3256, false), (10232, true)]

theorem hint10252_binding : compactBlock040[11]? = some hint10252 := by
  rfl

theorem hint10252_mem : hint10252 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10252_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10252_entailed : EntailsClause compactCore hint10252 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10252 hint10252_mem

def hint10255 : CNF.Clause Nat := [(10226, false), (3263, false), (10217, true)]

theorem hint10255_binding : compactBlock040[14]? = some hint10255 := by
  rfl

theorem hint10255_mem : hint10255 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10255_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10255_entailed : EntailsClause compactCore hint10255 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10255 hint10255_mem

def hint10256 : CNF.Clause Nat := [(10226, false), (3274, false), (10228, true)]

theorem hint10256_binding : compactBlock040[15]? = some hint10256 := by
  rfl

theorem hint10256_mem : hint10256 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10256_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10256_entailed : EntailsClause compactCore hint10256 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10256 hint10256_mem

def hint10257 : CNF.Clause Nat := [(10226, false), (3277, false), (10231, true)]

theorem hint10257_binding : compactBlock040[16]? = some hint10257 := by
  rfl

theorem hint10257_mem : hint10257 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10257_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10257_entailed : EntailsClause compactCore hint10257 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10257 hint10257_mem

def hint10258 : CNF.Clause Nat := [(10226, false), (3278, false), (10232, true)]

theorem hint10258_binding : compactBlock040[17]? = some hint10258 := by
  rfl

theorem hint10258_mem : hint10258 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10258_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10258_entailed : EntailsClause compactCore hint10258 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10258 hint10258_mem

def hint10261 : CNF.Clause Nat := [(10226, false), (3282, false), (10214, true)]

theorem hint10261_binding : compactBlock040[20]? = some hint10261 := by
  rfl

theorem hint10261_mem : hint10261 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10261_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10261_entailed : EntailsClause compactCore hint10261 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10261 hint10261_mem

def hint10262 : CNF.Clause Nat := [(10226, false), (3285, false), (10217, true)]

theorem hint10262_binding : compactBlock040[21]? = some hint10262 := by
  rfl

theorem hint10262_mem : hint10262 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10262_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10262_entailed : EntailsClause compactCore hint10262 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10262 hint10262_mem

def hint10264 : CNF.Clause Nat := [(10226, false), (3296, false), (10228, true)]

theorem hint10264_binding : compactBlock040[23]? = some hint10264 := by
  rfl

theorem hint10264_mem : hint10264 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10264_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10264_entailed : EntailsClause compactCore hint10264 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10264 hint10264_mem

def hint10265 : CNF.Clause Nat := [(10226, false), (3299, false), (10231, true)]

theorem hint10265_binding : compactBlock040[24]? = some hint10265 := by
  rfl

theorem hint10265_mem : hint10265 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10265_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10265_entailed : EntailsClause compactCore hint10265 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10265 hint10265_mem

def hint10266 : CNF.Clause Nat := [(10226, false), (3300, false), (10232, true)]

theorem hint10266_binding : compactBlock040[25]? = some hint10266 := by
  rfl

theorem hint10266_mem : hint10266 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10266_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10266_entailed : EntailsClause compactCore hint10266 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10266 hint10266_mem

def hint10270 : CNF.Clause Nat := [(10226, false), (3329, false), (10217, true)]

theorem hint10270_binding : compactBlock040[29]? = some hint10270 := by
  rfl

theorem hint10270_mem : hint10270 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10270_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10270_entailed : EntailsClause compactCore hint10270 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10270 hint10270_mem

def hint10272 : CNF.Clause Nat := [(10226, false), (3340, false), (10228, true)]

theorem hint10272_binding : compactBlock040[31]? = some hint10272 := by
  rfl

theorem hint10272_mem : hint10272 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10272_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10272_entailed : EntailsClause compactCore hint10272 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10272 hint10272_mem

def hint10273 : CNF.Clause Nat := [(10226, false), (3343, false), (10231, true)]

theorem hint10273_binding : compactBlock040[32]? = some hint10273 := by
  rfl

theorem hint10273_mem : hint10273 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10273_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10273_entailed : EntailsClause compactCore hint10273 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10273 hint10273_mem

def hint10274 : CNF.Clause Nat := [(10226, false), (3344, false), (10232, true)]

theorem hint10274_binding : compactBlock040[33]? = some hint10274 := by
  rfl

theorem hint10274_mem : hint10274 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10274_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10274_entailed : EntailsClause compactCore hint10274 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10274 hint10274_mem

def hint10277 : CNF.Clause Nat := [(10226, false), (3348, false), (10214, true)]

theorem hint10277_binding : compactBlock040[36]? = some hint10277 := by
  rfl

theorem hint10277_mem : hint10277 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10277_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10277_entailed : EntailsClause compactCore hint10277 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10277 hint10277_mem

def hint10278 : CNF.Clause Nat := [(10226, false), (3351, false), (10217, true)]

theorem hint10278_binding : compactBlock040[37]? = some hint10278 := by
  rfl

theorem hint10278_mem : hint10278 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10278_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10278_entailed : EntailsClause compactCore hint10278 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10278 hint10278_mem

def hint10280 : CNF.Clause Nat := [(10226, false), (3362, false), (10228, true)]

theorem hint10280_binding : compactBlock040[39]? = some hint10280 := by
  rfl

theorem hint10280_mem : hint10280 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10280_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10280_entailed : EntailsClause compactCore hint10280 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10280 hint10280_mem

def hint10281 : CNF.Clause Nat := [(10226, false), (3365, false), (10231, true)]

theorem hint10281_binding : compactBlock040[40]? = some hint10281 := by
  rfl

theorem hint10281_mem : hint10281 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10281_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10281_entailed : EntailsClause compactCore hint10281 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10281 hint10281_mem

def hint10282 : CNF.Clause Nat := [(10226, false), (3366, false), (10232, true)]

theorem hint10282_binding : compactBlock040[41]? = some hint10282 := by
  rfl

theorem hint10282_mem : hint10282 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10282_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10282_entailed : EntailsClause compactCore hint10282 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10282 hint10282_mem

def hint10289 : CNF.Clause Nat := [(10227, false), (3550, false), (10218, true)]

theorem hint10289_binding : compactBlock040[48]? = some hint10289 := by
  rfl

theorem hint10289_mem : hint10289 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10289_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10289_entailed : EntailsClause compactCore hint10289 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10289 hint10289_mem

def hint10294 : CNF.Clause Nat := [(10227, false), (3600, false), (10218, true)]

theorem hint10294_binding : compactBlock040[53]? = some hint10294 := by
  rfl

theorem hint10294_mem : hint10294 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10294_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10294_entailed : EntailsClause compactCore hint10294 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10294 hint10294_mem

def hint10307 : CNF.Clause Nat := [(10229, false), (3885, false), (10216, true)]

theorem hint10307_binding : compactBlock040[66]? = some hint10307 := by
  rfl

theorem hint10307_mem : hint10307 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10307_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10307_entailed : EntailsClause compactCore hint10307 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10307 hint10307_mem

def hint10308 : CNF.Clause Nat := [(10229, false), (3886, false), (10217, true)]

theorem hint10308_binding : compactBlock040[67]? = some hint10308 := by
  rfl

theorem hint10308_mem : hint10308 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10308_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10308_entailed : EntailsClause compactCore hint10308 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10308 hint10308_mem

def hint10311 : CNF.Clause Nat := [(10229, false), (3897, false), (10228, true)]

theorem hint10311_binding : compactBlock040[70]? = some hint10311 := by
  rfl

theorem hint10311_mem : hint10311 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10311_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10311_entailed : EntailsClause compactCore hint10311 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10311 hint10311_mem

def hint10312 : CNF.Clause Nat := [(10229, false), (3900, false), (10231, true)]

theorem hint10312_binding : compactBlock040[71]? = some hint10312 := by
  rfl

theorem hint10312_mem : hint10312 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10312_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10312_entailed : EntailsClause compactCore hint10312 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10312 hint10312_mem

def hint10313 : CNF.Clause Nat := [(10229, false), (3901, false), (10232, true)]

theorem hint10313_binding : compactBlock040[72]? = some hint10313 := by
  rfl

theorem hint10313_mem : hint10313 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10313_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10313_entailed : EntailsClause compactCore hint10313 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10313 hint10313_mem

def hint10316 : CNF.Clause Nat := [(10229, false), (3908, false), (10217, true)]

theorem hint10316_binding : compactBlock040[75]? = some hint10316 := by
  rfl

theorem hint10316_mem : hint10316 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10316_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10316_entailed : EntailsClause compactCore hint10316 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10316 hint10316_mem

def hint10318 : CNF.Clause Nat := [(10229, false), (3919, false), (10228, true)]

theorem hint10318_binding : compactBlock040[77]? = some hint10318 := by
  rfl

theorem hint10318_mem : hint10318 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10318_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10318_entailed : EntailsClause compactCore hint10318 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10318 hint10318_mem

def hint10319 : CNF.Clause Nat := [(10229, false), (3922, false), (10231, true)]

theorem hint10319_binding : compactBlock040[78]? = some hint10319 := by
  rfl

theorem hint10319_mem : hint10319 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10319_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10319_entailed : EntailsClause compactCore hint10319 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10319 hint10319_mem

def hint10320 : CNF.Clause Nat := [(10229, false), (3923, false), (10232, true)]

theorem hint10320_binding : compactBlock040[79]? = some hint10320 := by
  rfl

theorem hint10320_mem : hint10320 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10320_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10320_entailed : EntailsClause compactCore hint10320 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10320 hint10320_mem

def hint10323 : CNF.Clause Nat := [(10229, false), (3927, false), (10214, true)]

theorem hint10323_binding : compactBlock040[82]? = some hint10323 := by
  rfl

theorem hint10323_mem : hint10323 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10323_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10323_entailed : EntailsClause compactCore hint10323 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10323 hint10323_mem

def hint10324 : CNF.Clause Nat := [(10229, false), (3929, false), (10216, true)]

theorem hint10324_binding : compactBlock040[83]? = some hint10324 := by
  rfl

theorem hint10324_mem : hint10324 ∈ compactCore := by
  unfold compactCore
  apply List.mem_flatten.mpr
  refine ⟨compactBlock040, ?_, List.mem_of_getElem? hint10324_binding⟩
  exact List.mem_of_getElem? (i := 40) rfl

theorem hint10324_entailed : EntailsClause compactCore hint10324 := by
  intro a ha
  exact List.all_eq_true.mp ha hint10324 hint10324_mem

#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint15_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint15_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint15_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint16_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint16_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint16_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint17_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint17_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint17_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint105_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint105_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint105_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint273_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint273_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint273_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint274_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint274_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint274_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint275_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint275_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint275_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint276_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint276_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint276_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint277_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint277_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint277_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint278_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint278_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint278_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint279_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint279_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint279_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint280_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint280_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint280_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint281_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint281_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint281_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint282_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint282_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint282_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint283_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint283_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint283_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint284_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint284_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint284_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint285_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint285_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint285_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint286_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint286_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint286_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint287_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint287_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint287_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint288_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint288_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint288_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint289_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint289_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint289_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint290_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint290_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint290_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint291_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint291_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint291_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint292_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint292_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint292_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint293_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint293_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint293_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint294_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint294_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint294_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint295_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint295_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint295_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint296_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint296_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint296_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint297_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint297_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint297_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint298_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint298_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint298_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint299_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint299_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint299_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint300_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint300_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint300_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint301_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint301_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint301_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint302_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint302_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint302_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint303_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint303_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint303_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint304_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint304_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint304_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint305_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint305_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint305_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint306_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint306_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint306_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint307_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint307_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint307_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint308_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint308_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint308_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint309_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint309_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint309_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint310_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint310_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint310_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint311_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint311_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint311_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint312_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint312_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint312_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint313_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint313_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint313_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint314_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint314_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint314_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint316_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint316_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint316_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint317_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint317_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint317_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint318_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint318_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint318_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint319_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint319_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint319_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint320_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint320_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint320_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint321_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint321_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint321_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint322_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint322_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint322_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint323_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint323_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint323_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint324_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint324_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint324_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint325_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint325_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint325_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint326_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint326_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint326_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint327_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint327_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint327_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint328_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint328_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint328_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint329_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint329_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint329_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint330_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint330_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint330_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint331_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint331_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint331_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint332_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint332_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint332_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint333_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint333_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint333_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint334_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint334_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint334_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint335_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint335_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint335_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint336_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint336_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint336_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint337_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint337_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint337_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint338_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint338_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint338_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint339_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint339_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint339_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint340_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint340_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint340_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint341_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint341_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint341_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint342_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint342_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint342_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint343_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint343_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint343_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint344_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint344_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint344_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint345_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint345_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint345_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint346_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint346_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint346_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint347_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint347_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint347_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint348_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint348_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint348_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint349_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint349_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint349_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint350_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint350_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint350_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint351_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint351_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint351_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint352_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint352_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint352_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint353_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint353_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint353_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint354_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint354_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint354_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint355_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint355_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint355_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint356_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint356_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint356_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint357_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint357_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint357_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint358_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint358_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint358_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint939_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint939_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint939_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint940_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint940_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint940_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint941_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint941_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint941_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint942_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint942_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint942_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint943_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint943_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint943_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint944_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint944_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint944_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint945_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint945_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint945_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint946_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint946_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint946_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint947_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint947_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint947_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint948_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint948_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint948_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint949_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint949_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint949_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint950_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint950_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint950_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint951_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint951_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint951_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint952_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint952_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint952_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint953_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint953_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint953_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint954_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint954_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint954_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint955_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint955_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint955_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint956_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint956_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint956_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint957_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint957_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint957_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint958_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint958_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint958_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint959_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint959_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint959_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint960_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint960_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint960_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint961_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint961_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint961_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint962_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint962_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint962_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint963_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint963_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint963_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint964_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint964_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint964_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint965_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint965_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint965_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint966_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint966_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint966_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint967_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint967_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint967_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint968_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint968_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint968_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint969_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint969_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint969_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint970_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint970_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint970_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint971_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint971_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint971_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint972_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint972_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint972_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint973_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint973_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint973_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint974_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint974_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint974_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint975_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint975_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint975_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint976_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint976_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint976_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint977_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint977_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint977_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint978_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint978_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint978_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint979_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint979_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint979_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint980_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint980_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint980_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint981_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint981_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint981_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint982_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint982_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint982_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1708_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1708_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1708_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1709_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1709_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1709_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1710_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1710_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1710_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1711_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1711_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1711_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1712_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1712_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1712_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1713_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1713_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1713_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1714_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1714_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1714_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1715_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1715_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1715_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1716_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1716_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1716_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1717_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1717_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1717_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1718_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1718_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1718_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1719_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1719_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1719_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1720_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1720_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1720_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1721_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1721_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1721_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1722_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1722_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1722_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1723_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1723_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1723_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1724_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1724_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1724_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1725_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1725_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1725_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1726_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1726_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1726_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1727_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1727_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1727_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1728_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1728_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1728_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1729_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1729_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1729_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1730_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1730_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1730_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1731_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1731_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1731_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1732_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1732_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1732_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1733_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1733_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1733_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1734_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1734_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1734_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1735_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1735_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1735_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1736_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1736_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1736_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1737_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1737_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1737_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1738_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1738_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1738_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1739_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1739_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1739_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1740_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1740_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1740_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1741_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1741_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1741_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1742_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1742_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1742_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1743_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1743_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1743_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1744_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1744_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1744_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1745_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1745_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1745_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1746_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1746_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1746_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1747_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1747_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1747_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1748_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1748_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1748_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1749_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1749_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint1749_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2023_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2023_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2023_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2024_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2024_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2024_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2025_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2025_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2025_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2026_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2026_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2026_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2027_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2027_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2027_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2028_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2028_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2028_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2029_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2029_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2029_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2030_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2030_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2030_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2031_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2031_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2031_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2032_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2032_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2032_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2033_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2033_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2033_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2034_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2034_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2034_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2035_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2035_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2035_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2036_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2036_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2036_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2037_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2037_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2037_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2038_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2038_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2038_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2039_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2039_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2039_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2040_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2040_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2040_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2041_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2041_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2041_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2042_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2042_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2042_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2043_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2043_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2043_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2044_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2044_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2044_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2045_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2045_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2045_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2046_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2046_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2046_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2047_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2047_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2047_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2048_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2048_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2048_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2049_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2049_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2049_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2050_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2050_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2050_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2051_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2051_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2051_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2052_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2052_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2052_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2053_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2053_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2053_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2054_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2054_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2054_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2055_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2055_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2055_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2056_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2056_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2056_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2057_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2057_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2057_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2058_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2058_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2058_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2059_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2059_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2059_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2060_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2060_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2060_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2061_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2061_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2061_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2062_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2062_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2062_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2063_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2063_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2063_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2064_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2064_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2064_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2341_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2341_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2341_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2342_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2342_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint2342_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9583_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9583_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9583_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9586_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9586_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9586_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9588_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9588_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9588_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9589_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9589_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9589_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9591_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9591_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9591_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9594_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9594_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9594_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9597_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9597_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9597_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9610_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9610_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9610_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9611_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9611_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9611_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9612_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9612_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9612_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9903_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9903_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint9903_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10030_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10030_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10030_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10096_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10096_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10096_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10097_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10097_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10097_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10098_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10098_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10098_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10101_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10101_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10101_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10102_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10102_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10102_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10104_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10104_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10104_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10105_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10105_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10105_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10106_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10106_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10106_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10109_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10109_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10109_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10112_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10112_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10112_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10113_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10113_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10113_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10114_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10114_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10114_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10118_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10118_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10118_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10119_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10119_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10119_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10120_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10120_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10120_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10123_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10123_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10123_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10124_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10124_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10124_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10125_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10125_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10125_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10127_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10127_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10127_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10128_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10128_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10128_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10129_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10129_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10129_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10130_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10130_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10130_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10134_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10134_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10134_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10135_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10135_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10135_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10136_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10136_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10136_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10140_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10140_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10140_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10141_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10141_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10141_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10142_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10142_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10142_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10145_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10145_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10145_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10146_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10146_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10146_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10147_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10147_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10147_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10148_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10148_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10148_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10149_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10149_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10149_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10150_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10150_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10150_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10153_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10153_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10153_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10155_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10155_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10155_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10156_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10156_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10156_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10157_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10157_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10157_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10160_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10160_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10160_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10161_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10161_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10161_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10162_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10162_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10162_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10164_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10164_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10164_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10165_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10165_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10165_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10166_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10166_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10166_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10167_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10167_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10167_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10170_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10170_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10170_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10172_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10172_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10172_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10173_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10173_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10173_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10174_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10174_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10174_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10175_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10175_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10175_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10178_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10178_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10178_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10180_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10180_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10180_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10181_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10181_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10181_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10182_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10182_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10182_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10183_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10183_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10183_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10187_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10187_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10187_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10188_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10188_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10188_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10189_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10189_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10189_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10190_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10190_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10190_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10195_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10195_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10195_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10196_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10196_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10196_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10197_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10197_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10197_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10200_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10200_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10200_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10201_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10201_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10201_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10203_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10203_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10203_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10204_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10204_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10204_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10205_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10205_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10205_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10206_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10206_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10206_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10209_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10209_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10209_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10210_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10210_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10210_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10212_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10212_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10212_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10213_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10213_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10213_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10214_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10214_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10214_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10217_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10217_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10217_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10218_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10218_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10218_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10219_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10219_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10219_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10220_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10220_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10220_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10221_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10221_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10221_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10224_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10224_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10224_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10225_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10225_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10225_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10227_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10227_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10227_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10228_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10228_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10228_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10229_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10229_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10229_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10232_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10232_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10232_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10233_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10233_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10233_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10235_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10235_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10235_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10236_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10236_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10236_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10237_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10237_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10237_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10240_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10240_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10240_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10241_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10241_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10241_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10243_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10243_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10243_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10244_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10244_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10244_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10245_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10245_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10245_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10248_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10248_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10248_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10250_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10250_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10250_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10251_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10251_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10251_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10252_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10252_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10252_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10255_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10255_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10255_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10256_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10256_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10256_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10257_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10257_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10257_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10258_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10258_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10258_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10261_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10261_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10261_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10262_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10262_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10262_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10264_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10264_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10264_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10265_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10265_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10265_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10266_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10266_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10266_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10270_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10270_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10270_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10272_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10272_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10272_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10273_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10273_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10273_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10274_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10274_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10274_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10277_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10277_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10277_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10278_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10278_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10278_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10280_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10280_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10280_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10281_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10281_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10281_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10282_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10282_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10282_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10289_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10289_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10289_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10294_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10294_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10294_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10307_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10307_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10307_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10308_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10308_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10308_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10311_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10311_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10311_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10312_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10312_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10312_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10313_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10313_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10313_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10316_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10316_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10316_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10318_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10318_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10318_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10319_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10319_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10319_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10320_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10320_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10320_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10323_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10323_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10323_entailed
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10324_binding
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10324_mem
#print axioms Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints.hint10324_entailed
end Agent104.DFASafety.Native22Refutation.SavedRup19592_19719CoreHints
