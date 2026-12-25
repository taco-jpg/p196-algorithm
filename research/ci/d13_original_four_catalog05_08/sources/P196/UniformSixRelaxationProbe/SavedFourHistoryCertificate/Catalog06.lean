import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog06
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0384 : CaseCheck (caseOfNat 384) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0385 : CaseCheck (caseOfNat 385) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0386 : CaseCheck (caseOfNat 386) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0387 : CaseCheck (caseOfNat 387) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0388 : CaseCheck (caseOfNat 388) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0389 : CaseCheck (caseOfNat 389) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0390 : CaseCheck (caseOfNat 390) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0391 : CaseCheck (caseOfNat 391) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0392 : CaseCheck (caseOfNat 392) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0393 : CaseCheck (caseOfNat 393) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0394 : CaseCheck (caseOfNat 394) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0395 : CaseCheck (caseOfNat 395) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0396 : CaseCheck (caseOfNat 396) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0397 : CaseCheck (caseOfNat 397) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0398 : CaseCheck (caseOfNat 398) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0399 : CaseCheck (caseOfNat 399) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0400 : CaseCheck (caseOfNat 400) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0401 : CaseCheck (caseOfNat 401) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0402 : CaseCheck (caseOfNat 402) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0403 : CaseCheck (caseOfNat 403) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0404 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 11 0 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0404 : CaseCheck (caseOfNat 404) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 11 0 1 0 0 0 1
  exact no_case_0404

theorem no_case_0405 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 12 0 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0405 : CaseCheck (caseOfNat 405) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 12 0 1 0 0 0 1
  exact no_case_0405

theorem no_case_0406 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 9 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0406 : CaseCheck (caseOfNat 406) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 9 0 1 1 0 0 1
  exact no_case_0406

theorem no_case_0407 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 10 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0407 : CaseCheck (caseOfNat 407) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 10 0 1 1 0 0 1
  exact no_case_0407

theorem no_case_0408 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 11 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0408 : CaseCheck (caseOfNat 408) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 11 0 1 1 0 0 1
  exact no_case_0408

theorem no_case_0409 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 12 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0409 : CaseCheck (caseOfNat 409) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 12 0 1 1 0 0 1
  exact no_case_0409

private theorem row_0410 : CaseCheck (caseOfNat 410) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0411 : CaseCheck (caseOfNat 411) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0412 : CaseCheck (caseOfNat 412) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0413 : CaseCheck (caseOfNat 413) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0414 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 12 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0414 : CaseCheck (caseOfNat 414) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 12 0 1 1 0 0 1
  exact no_case_0414

theorem no_case_0415 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 13 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0415 : CaseCheck (caseOfNat 415) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 13 0 1 1 0 0 1
  exact no_case_0415

theorem no_case_0416 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 14 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0416 : CaseCheck (caseOfNat 416) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 14 0 1 1 0 0 1
  exact no_case_0416

theorem no_case_0417 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 0 0 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0417 : CaseCheck (caseOfNat 417) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 0 0 0 1 0 1 0
  exact no_case_0417

private theorem row_0418 : CaseCheck (caseOfNat 418) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0419 : CaseCheck (caseOfNat 419) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0420 : CaseCheck (caseOfNat 420) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0421 : CaseCheck (caseOfNat 421) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0422 : CaseCheck (caseOfNat 422) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0423 : CaseCheck (caseOfNat 423) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0424 : CaseCheck (caseOfNat 424) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0425 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 9 1 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0425 : CaseCheck (caseOfNat 425) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 9 1 1 0 0 0 1
  exact no_case_0425

theorem no_case_0426 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 10 1 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0426 : CaseCheck (caseOfNat 426) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 10 1 1 0 0 0 1
  exact no_case_0426

theorem no_case_0427 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 11 1 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0427 : CaseCheck (caseOfNat 427) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 11 1 1 0 0 0 1
  exact no_case_0427

theorem no_case_0428 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 12 1 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0428 : CaseCheck (caseOfNat 428) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 12 1 1 0 0 0 1
  exact no_case_0428

theorem no_case_0429 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 9 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0429 : CaseCheck (caseOfNat 429) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 9 1 1 1 0 0 1
  exact no_case_0429

theorem no_case_0430 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 10 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0430 : CaseCheck (caseOfNat 430) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 10 1 1 1 0 0 1
  exact no_case_0430

theorem no_case_0431 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 11 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0431 : CaseCheck (caseOfNat 431) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 11 1 1 1 0 0 1
  exact no_case_0431

theorem no_case_0432 :
    ¬ SharedPredecessorWindow.Supported 4 6 14 12 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0432 : CaseCheck (caseOfNat 432) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 6 14 12 1 1 1 0 0 1
  exact no_case_0432

private theorem row_0433 : CaseCheck (caseOfNat 433) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0434 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 13 1 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0434 : CaseCheck (caseOfNat 434) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 13 1 1 0 0 0 1
  exact no_case_0434

theorem no_case_0435 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 14 1 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0435 : CaseCheck (caseOfNat 435) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 14 1 1 0 0 0 1
  exact no_case_0435

theorem no_case_0436 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 12 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0436 : CaseCheck (caseOfNat 436) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 12 1 1 1 0 0 1
  exact no_case_0436

theorem no_case_0437 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 13 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0437 : CaseCheck (caseOfNat 437) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 13 1 1 1 0 0 1
  exact no_case_0437

theorem no_case_0438 :
    ¬ SharedPredecessorWindow.Supported 4 7 16 14 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0438 : CaseCheck (caseOfNat 438) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 7 16 14 1 1 1 0 0 1
  exact no_case_0438

private theorem row_0439 : CaseCheck (caseOfNat 439) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0440 : CaseCheck (caseOfNat 440) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0441 : CaseCheck (caseOfNat 441) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0442 : CaseCheck (caseOfNat 442) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0443 : CaseCheck (caseOfNat 443) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0444 : CaseCheck (caseOfNat 444) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0445 : CaseCheck (caseOfNat 445) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0446 : CaseCheck (caseOfNat 446) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0447 : CaseCheck (caseOfNat 447) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_024 : Block16 CaseCheck 24 :=
  Fin.cases (row_0384) (Fin.cases (row_0385) (Fin.cases (row_0386) (Fin.cases (row_0387) (Fin.cases (row_0388) (Fin.cases (row_0389) (Fin.cases (row_0390) (Fin.cases (row_0391) (Fin.cases (row_0392) (Fin.cases (row_0393) (Fin.cases (row_0394) (Fin.cases (row_0395) (Fin.cases (row_0396) (Fin.cases (row_0397) (Fin.cases (row_0398) (Fin.cases (row_0399) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_025 : Block16 CaseCheck 25 :=
  Fin.cases (row_0400) (Fin.cases (row_0401) (Fin.cases (row_0402) (Fin.cases (row_0403) (Fin.cases (row_0404) (Fin.cases (row_0405) (Fin.cases (row_0406) (Fin.cases (row_0407) (Fin.cases (row_0408) (Fin.cases (row_0409) (Fin.cases (row_0410) (Fin.cases (row_0411) (Fin.cases (row_0412) (Fin.cases (row_0413) (Fin.cases (row_0414) (Fin.cases (row_0415) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_026 : Block16 CaseCheck 26 :=
  Fin.cases (row_0416) (Fin.cases (row_0417) (Fin.cases (row_0418) (Fin.cases (row_0419) (Fin.cases (row_0420) (Fin.cases (row_0421) (Fin.cases (row_0422) (Fin.cases (row_0423) (Fin.cases (row_0424) (Fin.cases (row_0425) (Fin.cases (row_0426) (Fin.cases (row_0427) (Fin.cases (row_0428) (Fin.cases (row_0429) (Fin.cases (row_0430) (Fin.cases (row_0431) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_027 : Block16 CaseCheck 27 :=
  Fin.cases (row_0432) (Fin.cases (row_0433) (Fin.cases (row_0434) (Fin.cases (row_0435) (Fin.cases (row_0436) (Fin.cases (row_0437) (Fin.cases (row_0438) (Fin.cases (row_0439) (Fin.cases (row_0440) (Fin.cases (row_0441) (Fin.cases (row_0442) (Fin.cases (row_0443) (Fin.cases (row_0444) (Fin.cases (row_0445) (Fin.cases (row_0446) (Fin.cases (row_0447) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_078 : Block16 SeedDataCheck 78 := by decide

theorem seed_block_079 : Block16 SeedDataCheck 79 := by decide

theorem seed_block_080 : Block16 SeedDataCheck 80 := by decide

theorem seed_block_081 : Block16 SeedDataCheck 81 := by decide

theorem seed_block_082 : Block16 SeedDataCheck 82 := by decide

theorem seed_block_083 : Block16 SeedDataCheck 83 := by decide

theorem seed_block_084 : Block16 SeedDataCheck 84 := by decide

theorem seed_block_085 : Block16 SeedDataCheck 85 := by decide

theorem seed_block_086 : Block16 SeedDataCheck 86 := by decide

theorem seed_block_087 : Block16 SeedDataCheck 87 := by decide

theorem seed_block_088 : Block16 SeedDataCheck 88 := by decide

theorem seed_block_089 : Block16 SeedDataCheck 89 := by decide

theorem seed_block_090 : Block16 SeedDataCheck 90 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (24+j.val) :=
  Fin.cases (case_block_024) (Fin.cases (case_block_025) (Fin.cases (case_block_026) (Fin.cases (case_block_027) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (78+j.val) :=
  Fin.cases (seed_block_078) (Fin.cases (seed_block_079) (Fin.cases (seed_block_080) (Fin.cases (seed_block_081) (Fin.cases (seed_block_082) (Fin.cases (seed_block_083) (Fin.cases (seed_block_084) (Fin.cases (seed_block_085) (Fin.cases (seed_block_086) (Fin.cases (seed_block_087) (Fin.cases (seed_block_088) (Fin.cases (seed_block_089) (Fin.cases (seed_block_090) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog06
