import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog04
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0256 : CaseCheck (caseOfNat 256) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0257 : CaseCheck (caseOfNat 257) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0258 : CaseCheck (caseOfNat 258) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0259 : CaseCheck (caseOfNat 259) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0260 : CaseCheck (caseOfNat 260) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0261 :
    ¬ SharedPredecessorWindow.Supported 11 6 13 6 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0261 : CaseCheck (caseOfNat 261) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 6 13 6 1 1 1 1 0 1
  exact no_case_0261

theorem no_case_0262 :
    ¬ SharedPredecessorWindow.Supported 11 6 13 7 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0262 : CaseCheck (caseOfNat 262) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 6 13 7 1 1 1 1 0 1
  exact no_case_0262

theorem no_case_0263 :
    ¬ SharedPredecessorWindow.Supported 11 6 13 9 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0263 : CaseCheck (caseOfNat 263) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 6 13 9 1 1 1 1 0 1
  exact no_case_0263

private theorem row_0264 : CaseCheck (caseOfNat 264) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0265 : CaseCheck (caseOfNat 265) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0266 : CaseCheck (caseOfNat 266) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0267 :
    ¬ SharedPredecessorWindow.Supported 11 8 17 12 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0267 : CaseCheck (caseOfNat 267) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 8 17 12 1 1 1 1 0 1
  exact no_case_0267

theorem no_case_0268 :
    ¬ SharedPredecessorWindow.Supported 11 8 17 13 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0268 : CaseCheck (caseOfNat 268) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 8 17 13 1 1 1 1 0 1
  exact no_case_0268

theorem no_case_0269 :
    ¬ SharedPredecessorWindow.Supported 11 8 17 16 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0269 : CaseCheck (caseOfNat 269) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 8 17 16 1 1 1 1 0 1
  exact no_case_0269

theorem no_case_0270 :
    ¬ SharedPredecessorWindow.Supported 11 8 17 17 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0270 : CaseCheck (caseOfNat 270) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 11 8 17 17 1 1 1 1 0 1
  exact no_case_0270

theorem no_case_0271 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 5 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0271 : CaseCheck (caseOfNat 271) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 5 0 1 1 1 0 1
  exact no_case_0271

theorem no_case_0272 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 6 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0272 : CaseCheck (caseOfNat 272) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 6 0 1 1 1 0 1
  exact no_case_0272

theorem no_case_0273 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 7 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0273 : CaseCheck (caseOfNat 273) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 7 0 1 1 1 0 1
  exact no_case_0273

theorem no_case_0274 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 8 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0274 : CaseCheck (caseOfNat 274) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 8 0 1 1 1 0 1
  exact no_case_0274

theorem no_case_0275 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 5 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0275 : CaseCheck (caseOfNat 275) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 5 0 0 0 1 1 0
  exact no_case_0275

theorem no_case_0276 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 6 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0276 : CaseCheck (caseOfNat 276) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 6 0 0 0 1 1 0
  exact no_case_0276

theorem no_case_0277 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 7 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0277 : CaseCheck (caseOfNat 277) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 7 0 0 0 1 1 0
  exact no_case_0277

theorem no_case_0278 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 8 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0278 : CaseCheck (caseOfNat 278) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 8 0 0 0 1 1 0
  exact no_case_0278

private theorem row_0279 : CaseCheck (caseOfNat 279) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0280 : CaseCheck (caseOfNat 280) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0281 : CaseCheck (caseOfNat 281) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0282 : CaseCheck (caseOfNat 282) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0283 : CaseCheck (caseOfNat 283) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0284 : CaseCheck (caseOfNat 284) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0285 : CaseCheck (caseOfNat 285) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0286 : CaseCheck (caseOfNat 286) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0287 : CaseCheck (caseOfNat 287) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0288 : CaseCheck (caseOfNat 288) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0289 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 5 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0289 : CaseCheck (caseOfNat 289) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 5 1 1 1 1 0 1
  exact no_case_0289

theorem no_case_0290 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 6 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0290 : CaseCheck (caseOfNat 290) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 6 1 1 1 1 0 1
  exact no_case_0290

theorem no_case_0291 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 7 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0291 : CaseCheck (caseOfNat 291) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 7 1 1 1 1 0 1
  exact no_case_0291

theorem no_case_0292 :
    ¬ SharedPredecessorWindow.Supported 13 9 9 8 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0292 : CaseCheck (caseOfNat 292) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 9 9 8 1 1 1 1 0 1
  exact no_case_0292

theorem no_case_0293 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 5 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0293 : CaseCheck (caseOfNat 293) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 5 1 0 0 1 1 0
  exact no_case_0293

theorem no_case_0294 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 6 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0294 : CaseCheck (caseOfNat 294) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 6 1 0 0 1 1 0
  exact no_case_0294

theorem no_case_0295 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 7 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0295 : CaseCheck (caseOfNat 295) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 7 1 0 0 1 1 0
  exact no_case_0295

theorem no_case_0296 :
    ¬ SharedPredecessorWindow.Supported 13 10 0 8 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0296 : CaseCheck (caseOfNat 296) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 10 0 8 1 0 0 1 1 0
  exact no_case_0296

private theorem row_0297 : CaseCheck (caseOfNat 297) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0298 : CaseCheck (caseOfNat 298) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0299 : CaseCheck (caseOfNat 299) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0300 : CaseCheck (caseOfNat 300) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0301 : CaseCheck (caseOfNat 301) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0302 : CaseCheck (caseOfNat 302) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0303 : CaseCheck (caseOfNat 303) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0304 : CaseCheck (caseOfNat 304) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0305 : CaseCheck (caseOfNat 305) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0306 : CaseCheck (caseOfNat 306) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0307 : CaseCheck (caseOfNat 307) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0308 : CaseCheck (caseOfNat 308) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0309 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 7 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0309 : CaseCheck (caseOfNat 309) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 7 0 1 0 1 0 1
  exact no_case_0309

theorem no_case_0310 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 8 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0310 : CaseCheck (caseOfNat 310) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 8 0 1 0 1 0 1
  exact no_case_0310

private theorem row_0311 : CaseCheck (caseOfNat 311) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0312 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 7 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0312 : CaseCheck (caseOfNat 312) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 7 0 1 1 1 0 1
  exact no_case_0312

theorem no_case_0313 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 8 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0313 : CaseCheck (caseOfNat 313) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 8 0 1 1 1 0 1
  exact no_case_0313

private theorem row_0314 : CaseCheck (caseOfNat 314) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0315 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 5 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0315 : CaseCheck (caseOfNat 315) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 5 1 1 0 1 0 1
  exact no_case_0315

theorem no_case_0316 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 7 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0316 : CaseCheck (caseOfNat 316) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 7 1 1 0 1 0 1
  exact no_case_0316

theorem no_case_0317 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 8 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0317 : CaseCheck (caseOfNat 317) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 8 1 1 0 1 0 1
  exact no_case_0317

private theorem row_0318 : CaseCheck (caseOfNat 318) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0319 :
    ¬ SharedPredecessorWindow.Supported 15 6 14 7 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0319 : CaseCheck (caseOfNat 319) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 14 7 1 1 1 1 0 1
  exact no_case_0319

theorem case_block_016 : Block16 CaseCheck 16 :=
  Fin.cases (row_0256) (Fin.cases (row_0257) (Fin.cases (row_0258) (Fin.cases (row_0259) (Fin.cases (row_0260) (Fin.cases (row_0261) (Fin.cases (row_0262) (Fin.cases (row_0263) (Fin.cases (row_0264) (Fin.cases (row_0265) (Fin.cases (row_0266) (Fin.cases (row_0267) (Fin.cases (row_0268) (Fin.cases (row_0269) (Fin.cases (row_0270) (Fin.cases (row_0271) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_017 : Block16 CaseCheck 17 :=
  Fin.cases (row_0272) (Fin.cases (row_0273) (Fin.cases (row_0274) (Fin.cases (row_0275) (Fin.cases (row_0276) (Fin.cases (row_0277) (Fin.cases (row_0278) (Fin.cases (row_0279) (Fin.cases (row_0280) (Fin.cases (row_0281) (Fin.cases (row_0282) (Fin.cases (row_0283) (Fin.cases (row_0284) (Fin.cases (row_0285) (Fin.cases (row_0286) (Fin.cases (row_0287) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_018 : Block16 CaseCheck 18 :=
  Fin.cases (row_0288) (Fin.cases (row_0289) (Fin.cases (row_0290) (Fin.cases (row_0291) (Fin.cases (row_0292) (Fin.cases (row_0293) (Fin.cases (row_0294) (Fin.cases (row_0295) (Fin.cases (row_0296) (Fin.cases (row_0297) (Fin.cases (row_0298) (Fin.cases (row_0299) (Fin.cases (row_0300) (Fin.cases (row_0301) (Fin.cases (row_0302) (Fin.cases (row_0303) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_019 : Block16 CaseCheck 19 :=
  Fin.cases (row_0304) (Fin.cases (row_0305) (Fin.cases (row_0306) (Fin.cases (row_0307) (Fin.cases (row_0308) (Fin.cases (row_0309) (Fin.cases (row_0310) (Fin.cases (row_0311) (Fin.cases (row_0312) (Fin.cases (row_0313) (Fin.cases (row_0314) (Fin.cases (row_0315) (Fin.cases (row_0316) (Fin.cases (row_0317) (Fin.cases (row_0318) (Fin.cases (row_0319) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_052 : Block16 SeedDataCheck 52 := by decide

theorem seed_block_053 : Block16 SeedDataCheck 53 := by decide

theorem seed_block_054 : Block16 SeedDataCheck 54 := by decide

theorem seed_block_055 : Block16 SeedDataCheck 55 := by decide

theorem seed_block_056 : Block16 SeedDataCheck 56 := by decide

theorem seed_block_057 : Block16 SeedDataCheck 57 := by decide

theorem seed_block_058 : Block16 SeedDataCheck 58 := by decide

theorem seed_block_059 : Block16 SeedDataCheck 59 := by decide

theorem seed_block_060 : Block16 SeedDataCheck 60 := by decide

theorem seed_block_061 : Block16 SeedDataCheck 61 := by decide

theorem seed_block_062 : Block16 SeedDataCheck 62 := by decide

theorem seed_block_063 : Block16 SeedDataCheck 63 := by decide

theorem seed_block_064 : Block16 SeedDataCheck 64 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (16+j.val) :=
  Fin.cases (case_block_016) (Fin.cases (case_block_017) (Fin.cases (case_block_018) (Fin.cases (case_block_019) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (52+j.val) :=
  Fin.cases (seed_block_052) (Fin.cases (seed_block_053) (Fin.cases (seed_block_054) (Fin.cases (seed_block_055) (Fin.cases (seed_block_056) (Fin.cases (seed_block_057) (Fin.cases (seed_block_058) (Fin.cases (seed_block_059) (Fin.cases (seed_block_060) (Fin.cases (seed_block_061) (Fin.cases (seed_block_062) (Fin.cases (seed_block_063) (Fin.cases (seed_block_064) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog04
