import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog05
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem no_case_0320 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 8 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0320 : CaseCheck (caseOfNat 320) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 8 1 1 1 1 0 1
  exact no_case_0320

theorem no_case_0321 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 6 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0321 : CaseCheck (caseOfNat 321) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 6 0 0 0 1 1 0
  exact no_case_0321

theorem no_case_0322 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 7 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0322 : CaseCheck (caseOfNat 322) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 7 0 0 0 1 1 0
  exact no_case_0322

theorem no_case_0323 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 9 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0323 : CaseCheck (caseOfNat 323) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 9 0 0 0 1 1 0
  exact no_case_0323

theorem no_case_0324 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 6 0 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0324 : CaseCheck (caseOfNat 324) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 6 0 0 1 1 1 0
  exact no_case_0324

theorem no_case_0325 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 7 0 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0325 : CaseCheck (caseOfNat 325) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 7 0 0 1 1 1 0
  exact no_case_0325

private theorem row_0326 : CaseCheck (caseOfNat 326) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0327 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 12 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0327 : CaseCheck (caseOfNat 327) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 12 0 0 0 1 1 0
  exact no_case_0327

theorem no_case_0328 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 13 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0328 : CaseCheck (caseOfNat 328) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 13 0 0 0 1 1 0
  exact no_case_0328

theorem no_case_0329 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 16 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0329 : CaseCheck (caseOfNat 329) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 16 0 0 0 1 1 0
  exact no_case_0329

private theorem row_0330 : CaseCheck (caseOfNat 330) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0331 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 12 0 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0331 : CaseCheck (caseOfNat 331) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 12 0 0 1 1 1 0
  exact no_case_0331

theorem no_case_0332 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 13 0 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0332 : CaseCheck (caseOfNat 332) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 13 0 0 1 1 1 0
  exact no_case_0332

private theorem row_0333 : CaseCheck (caseOfNat 333) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0334 : CaseCheck (caseOfNat 334) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0335 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 6 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0335 : CaseCheck (caseOfNat 335) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 6 1 0 0 1 1 0
  exact no_case_0335

theorem no_case_0336 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 7 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0336 : CaseCheck (caseOfNat 336) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 7 1 0 0 1 1 0
  exact no_case_0336

theorem no_case_0337 :
    ¬ SharedPredecessorWindow.Supported 15 12 4 9 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0337 : CaseCheck (caseOfNat 337) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 12 4 9 1 0 0 1 1 0
  exact no_case_0337

private theorem row_0338 : CaseCheck (caseOfNat 338) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0339 : CaseCheck (caseOfNat 339) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0340 : CaseCheck (caseOfNat 340) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0341 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 12 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0341 : CaseCheck (caseOfNat 341) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 12 1 0 0 1 1 0
  exact no_case_0341

theorem no_case_0342 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 13 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0342 : CaseCheck (caseOfNat 342) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 13 1 0 0 1 1 0
  exact no_case_0342

theorem no_case_0343 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 16 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0343 : CaseCheck (caseOfNat 343) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 16 1 0 0 1 1 0
  exact no_case_0343

private theorem row_0344 : CaseCheck (caseOfNat 344) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0345 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 12 1 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0345 : CaseCheck (caseOfNat 345) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 12 1 0 1 1 1 0
  exact no_case_0345

theorem no_case_0346 :
    ¬ SharedPredecessorWindow.Supported 15 14 8 13 1 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0346 : CaseCheck (caseOfNat 346) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 14 8 13 1 0 1 1 1 0
  exact no_case_0346

private theorem row_0347 : CaseCheck (caseOfNat 347) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0348 : CaseCheck (caseOfNat 348) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0349 : CaseCheck (caseOfNat 349) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0350 : CaseCheck (caseOfNat 350) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0351 : CaseCheck (caseOfNat 351) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0352 : CaseCheck (caseOfNat 352) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0353 : CaseCheck (caseOfNat 353) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0354 : CaseCheck (caseOfNat 354) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0355 : CaseCheck (caseOfNat 355) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0356 : CaseCheck (caseOfNat 356) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0357 : CaseCheck (caseOfNat 357) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0358 : CaseCheck (caseOfNat 358) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0359 : CaseCheck (caseOfNat 359) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0360 : CaseCheck (caseOfNat 360) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0361 : CaseCheck (caseOfNat 361) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0362 : CaseCheck (caseOfNat 362) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0363 : CaseCheck (caseOfNat 363) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0364 : CaseCheck (caseOfNat 364) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0365 : CaseCheck (caseOfNat 365) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0366 :
    ¬ SharedPredecessorWindow.Supported 0 6 12 9 0 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0366 : CaseCheck (caseOfNat 366) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 6 12 9 0 0 0 0 0 1
  exact no_case_0366

private theorem row_0367 : CaseCheck (caseOfNat 367) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0368 : CaseCheck (caseOfNat 368) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0369 : CaseCheck (caseOfNat 369) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0370 : CaseCheck (caseOfNat 370) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0371 : CaseCheck (caseOfNat 371) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0372 : CaseCheck (caseOfNat 372) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0373 : CaseCheck (caseOfNat 373) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0374 : CaseCheck (caseOfNat 374) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0375 : CaseCheck (caseOfNat 375) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0376 : CaseCheck (caseOfNat 376) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0377 : CaseCheck (caseOfNat 377) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0378 : CaseCheck (caseOfNat 378) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0379 : CaseCheck (caseOfNat 379) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0380 :
    ¬ SharedPredecessorWindow.Supported 0 6 12 9 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0380 : CaseCheck (caseOfNat 380) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 6 12 9 1 0 0 0 0 1
  exact no_case_0380

private theorem row_0381 : CaseCheck (caseOfNat 381) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0382 : CaseCheck (caseOfNat 382) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0383 : CaseCheck (caseOfNat 383) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_020 : Block16 CaseCheck 20 :=
  Fin.cases (row_0320) (Fin.cases (row_0321) (Fin.cases (row_0322) (Fin.cases (row_0323) (Fin.cases (row_0324) (Fin.cases (row_0325) (Fin.cases (row_0326) (Fin.cases (row_0327) (Fin.cases (row_0328) (Fin.cases (row_0329) (Fin.cases (row_0330) (Fin.cases (row_0331) (Fin.cases (row_0332) (Fin.cases (row_0333) (Fin.cases (row_0334) (Fin.cases (row_0335) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_021 : Block16 CaseCheck 21 :=
  Fin.cases (row_0336) (Fin.cases (row_0337) (Fin.cases (row_0338) (Fin.cases (row_0339) (Fin.cases (row_0340) (Fin.cases (row_0341) (Fin.cases (row_0342) (Fin.cases (row_0343) (Fin.cases (row_0344) (Fin.cases (row_0345) (Fin.cases (row_0346) (Fin.cases (row_0347) (Fin.cases (row_0348) (Fin.cases (row_0349) (Fin.cases (row_0350) (Fin.cases (row_0351) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_022 : Block16 CaseCheck 22 :=
  Fin.cases (row_0352) (Fin.cases (row_0353) (Fin.cases (row_0354) (Fin.cases (row_0355) (Fin.cases (row_0356) (Fin.cases (row_0357) (Fin.cases (row_0358) (Fin.cases (row_0359) (Fin.cases (row_0360) (Fin.cases (row_0361) (Fin.cases (row_0362) (Fin.cases (row_0363) (Fin.cases (row_0364) (Fin.cases (row_0365) (Fin.cases (row_0366) (Fin.cases (row_0367) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_023 : Block16 CaseCheck 23 :=
  Fin.cases (row_0368) (Fin.cases (row_0369) (Fin.cases (row_0370) (Fin.cases (row_0371) (Fin.cases (row_0372) (Fin.cases (row_0373) (Fin.cases (row_0374) (Fin.cases (row_0375) (Fin.cases (row_0376) (Fin.cases (row_0377) (Fin.cases (row_0378) (Fin.cases (row_0379) (Fin.cases (row_0380) (Fin.cases (row_0381) (Fin.cases (row_0382) (Fin.cases (row_0383) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_065 : Block16 SeedDataCheck 65 := by decide

theorem seed_block_066 : Block16 SeedDataCheck 66 := by decide

theorem seed_block_067 : Block16 SeedDataCheck 67 := by decide

theorem seed_block_068 : Block16 SeedDataCheck 68 := by decide

theorem seed_block_069 : Block16 SeedDataCheck 69 := by decide

theorem seed_block_070 : Block16 SeedDataCheck 70 := by decide

theorem seed_block_071 : Block16 SeedDataCheck 71 := by decide

theorem seed_block_072 : Block16 SeedDataCheck 72 := by decide

theorem seed_block_073 : Block16 SeedDataCheck 73 := by decide

theorem seed_block_074 : Block16 SeedDataCheck 74 := by decide

theorem seed_block_075 : Block16 SeedDataCheck 75 := by decide

theorem seed_block_076 : Block16 SeedDataCheck 76 := by decide

theorem seed_block_077 : Block16 SeedDataCheck 77 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (20+j.val) :=
  Fin.cases (case_block_020) (Fin.cases (case_block_021) (Fin.cases (case_block_022) (Fin.cases (case_block_023) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (65+j.val) :=
  Fin.cases (seed_block_065) (Fin.cases (seed_block_066) (Fin.cases (seed_block_067) (Fin.cases (seed_block_068) (Fin.cases (seed_block_069) (Fin.cases (seed_block_070) (Fin.cases (seed_block_071) (Fin.cases (seed_block_072) (Fin.cases (seed_block_073) (Fin.cases (seed_block_074) (Fin.cases (seed_block_075) (Fin.cases (seed_block_076) (Fin.cases (seed_block_077) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog05
