import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog09
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0576 : CaseCheck (caseOfNat 576) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0577 : CaseCheck (caseOfNat 577) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0578 : CaseCheck (caseOfNat 578) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0579 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 9 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0579 : CaseCheck (caseOfNat 579) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 9 1 1 0 1 0 1
  exact no_case_0579

theorem no_case_0580 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 10 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0580 : CaseCheck (caseOfNat 580) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 10 1 1 0 1 0 1
  exact no_case_0580

theorem no_case_0581 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 11 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0581 : CaseCheck (caseOfNat 581) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 11 1 1 0 1 0 1
  exact no_case_0581

theorem no_case_0582 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 12 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0582 : CaseCheck (caseOfNat 582) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 12 1 1 0 1 0 1
  exact no_case_0582

theorem no_case_0583 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 9 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0583 : CaseCheck (caseOfNat 583) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 9 1 1 1 1 0 1
  exact no_case_0583

theorem no_case_0584 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 10 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0584 : CaseCheck (caseOfNat 584) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 10 1 1 1 1 0 1
  exact no_case_0584

theorem no_case_0585 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 11 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0585 : CaseCheck (caseOfNat 585) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 11 1 1 1 1 0 1
  exact no_case_0585

theorem no_case_0586 :
    ¬ SharedPredecessorWindow.Supported 13 6 14 12 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0586 : CaseCheck (caseOfNat 586) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 6 14 12 1 1 1 1 0 1
  exact no_case_0586

private theorem row_0587 : CaseCheck (caseOfNat 587) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0588 :
    ¬ SharedPredecessorWindow.Supported 13 7 16 13 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0588 : CaseCheck (caseOfNat 588) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 7 16 13 1 1 0 1 0 1
  exact no_case_0588

theorem no_case_0589 :
    ¬ SharedPredecessorWindow.Supported 13 7 16 14 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0589 : CaseCheck (caseOfNat 589) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 7 16 14 1 1 0 1 0 1
  exact no_case_0589

theorem no_case_0590 :
    ¬ SharedPredecessorWindow.Supported 13 7 16 12 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0590 : CaseCheck (caseOfNat 590) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 7 16 12 1 1 1 1 0 1
  exact no_case_0590

theorem no_case_0591 :
    ¬ SharedPredecessorWindow.Supported 13 7 16 13 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0591 : CaseCheck (caseOfNat 591) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 7 16 13 1 1 1 1 0 1
  exact no_case_0591

theorem no_case_0592 :
    ¬ SharedPredecessorWindow.Supported 13 7 16 14 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0592 : CaseCheck (caseOfNat 592) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 13 7 16 14 1 1 1 1 0 1
  exact no_case_0592

private theorem row_0593 : CaseCheck (caseOfNat 593) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0594 : CaseCheck (caseOfNat 594) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0595 : CaseCheck (caseOfNat 595) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0596 : CaseCheck (caseOfNat 596) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0597 : CaseCheck (caseOfNat 597) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0598 : CaseCheck (caseOfNat 598) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0599 : CaseCheck (caseOfNat 599) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0600 : CaseCheck (caseOfNat 600) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0601 : CaseCheck (caseOfNat 601) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0602 : CaseCheck (caseOfNat 602) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0603 : CaseCheck (caseOfNat 603) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0604 :
    ¬ SharedPredecessorWindow.Supported 14 5 12 9 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0604 : CaseCheck (caseOfNat 604) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 5 12 9 0 1 0 1 0 1
  exact no_case_0604

theorem no_case_0605 :
    ¬ SharedPredecessorWindow.Supported 14 5 12 9 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0605 : CaseCheck (caseOfNat 605) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 5 12 9 0 1 1 1 0 1
  exact no_case_0605

private theorem row_0606 : CaseCheck (caseOfNat 606) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0607 :
    ¬ SharedPredecessorWindow.Supported 14 7 15 6 0 0 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0607 : CaseCheck (caseOfNat 607) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 7 15 6 0 0 0 1 0 1
  exact no_case_0607

theorem no_case_0608 :
    ¬ SharedPredecessorWindow.Supported 14 7 15 7 0 0 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0608 : CaseCheck (caseOfNat 608) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 7 15 7 0 0 0 1 0 1
  exact no_case_0608

private theorem row_0609 : CaseCheck (caseOfNat 609) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0610 : CaseCheck (caseOfNat 610) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0611 : CaseCheck (caseOfNat 611) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0612 :
    ¬ SharedPredecessorWindow.Supported 14 8 17 8 0 0 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0612 : CaseCheck (caseOfNat 612) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 8 17 8 0 0 0 1 0 1
  exact no_case_0612

private theorem row_0613 : CaseCheck (caseOfNat 613) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0614 :
    ¬ SharedPredecessorWindow.Supported 14 5 12 9 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0614 : CaseCheck (caseOfNat 614) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 5 12 9 1 1 0 1 0 1
  exact no_case_0614

theorem no_case_0615 :
    ¬ SharedPredecessorWindow.Supported 14 5 12 9 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0615 : CaseCheck (caseOfNat 615) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 5 12 9 1 1 1 1 0 1
  exact no_case_0615

private theorem row_0616 : CaseCheck (caseOfNat 616) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0617 :
    ¬ SharedPredecessorWindow.Supported 14 7 15 6 1 0 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0617 : CaseCheck (caseOfNat 617) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 7 15 6 1 0 0 1 0 1
  exact no_case_0617

theorem no_case_0618 :
    ¬ SharedPredecessorWindow.Supported 14 7 15 7 1 0 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0618 : CaseCheck (caseOfNat 618) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 7 15 7 1 0 0 1 0 1
  exact no_case_0618

private theorem row_0619 : CaseCheck (caseOfNat 619) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0620 : CaseCheck (caseOfNat 620) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0621 : CaseCheck (caseOfNat 621) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0622 :
    ¬ SharedPredecessorWindow.Supported 14 8 17 8 1 0 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0622 : CaseCheck (caseOfNat 622) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 8 17 8 1 0 0 1 0 1
  exact no_case_0622

private theorem row_0623 : CaseCheck (caseOfNat 623) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0624 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 9 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0624 : CaseCheck (caseOfNat 624) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 9 0 0 0 1 1 0
  exact no_case_0624

theorem no_case_0625 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 10 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0625 : CaseCheck (caseOfNat 625) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 10 0 0 0 1 1 0
  exact no_case_0625

theorem no_case_0626 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 11 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0626 : CaseCheck (caseOfNat 626) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 11 0 0 0 1 1 0
  exact no_case_0626

theorem no_case_0627 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 12 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0627 : CaseCheck (caseOfNat 627) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 12 0 0 0 1 1 0
  exact no_case_0627

private theorem row_0628 : CaseCheck (caseOfNat 628) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0629 : CaseCheck (caseOfNat 629) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0630 :
    ¬ SharedPredecessorWindow.Supported 17 13 7 12 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0630 : CaseCheck (caseOfNat 630) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 13 7 12 0 0 0 1 1 0
  exact no_case_0630

theorem no_case_0631 :
    ¬ SharedPredecessorWindow.Supported 17 13 7 13 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0631 : CaseCheck (caseOfNat 631) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 13 7 13 0 0 0 1 1 0
  exact no_case_0631

theorem no_case_0632 :
    ¬ SharedPredecessorWindow.Supported 17 13 7 14 0 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0632 : CaseCheck (caseOfNat 632) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 13 7 14 0 0 0 1 1 0
  exact no_case_0632

private theorem row_0633 : CaseCheck (caseOfNat 633) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0634 : CaseCheck (caseOfNat 634) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0635 : CaseCheck (caseOfNat 635) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0636 : CaseCheck (caseOfNat 636) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0637 : CaseCheck (caseOfNat 637) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0638 : CaseCheck (caseOfNat 638) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0639 : CaseCheck (caseOfNat 639) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_036 : Block16 CaseCheck 36 :=
  Fin.cases (row_0576) (Fin.cases (row_0577) (Fin.cases (row_0578) (Fin.cases (row_0579) (Fin.cases (row_0580) (Fin.cases (row_0581) (Fin.cases (row_0582) (Fin.cases (row_0583) (Fin.cases (row_0584) (Fin.cases (row_0585) (Fin.cases (row_0586) (Fin.cases (row_0587) (Fin.cases (row_0588) (Fin.cases (row_0589) (Fin.cases (row_0590) (Fin.cases (row_0591) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_037 : Block16 CaseCheck 37 :=
  Fin.cases (row_0592) (Fin.cases (row_0593) (Fin.cases (row_0594) (Fin.cases (row_0595) (Fin.cases (row_0596) (Fin.cases (row_0597) (Fin.cases (row_0598) (Fin.cases (row_0599) (Fin.cases (row_0600) (Fin.cases (row_0601) (Fin.cases (row_0602) (Fin.cases (row_0603) (Fin.cases (row_0604) (Fin.cases (row_0605) (Fin.cases (row_0606) (Fin.cases (row_0607) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_038 : Block16 CaseCheck 38 :=
  Fin.cases (row_0608) (Fin.cases (row_0609) (Fin.cases (row_0610) (Fin.cases (row_0611) (Fin.cases (row_0612) (Fin.cases (row_0613) (Fin.cases (row_0614) (Fin.cases (row_0615) (Fin.cases (row_0616) (Fin.cases (row_0617) (Fin.cases (row_0618) (Fin.cases (row_0619) (Fin.cases (row_0620) (Fin.cases (row_0621) (Fin.cases (row_0622) (Fin.cases (row_0623) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_039 : Block16 CaseCheck 39 :=
  Fin.cases (row_0624) (Fin.cases (row_0625) (Fin.cases (row_0626) (Fin.cases (row_0627) (Fin.cases (row_0628) (Fin.cases (row_0629) (Fin.cases (row_0630) (Fin.cases (row_0631) (Fin.cases (row_0632) (Fin.cases (row_0633) (Fin.cases (row_0634) (Fin.cases (row_0635) (Fin.cases (row_0636) (Fin.cases (row_0637) (Fin.cases (row_0638) (Fin.cases (row_0639) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_117 : Block16 SeedDataCheck 117 := by decide

theorem seed_block_118 : Block16 SeedDataCheck 118 := by decide

theorem seed_block_119 : Block16 SeedDataCheck 119 := by decide

theorem seed_block_120 : Block16 SeedDataCheck 120 := by decide

theorem seed_block_121 : Block16 SeedDataCheck 121 := by decide

theorem seed_block_122 : Block16 SeedDataCheck 122 := by decide

theorem seed_block_123 : Block16 SeedDataCheck 123 := by decide

theorem seed_block_124 : Block16 SeedDataCheck 124 := by decide

theorem seed_block_125 : Block16 SeedDataCheck 125 := by decide

theorem seed_block_126 : Block16 SeedDataCheck 126 := by decide

theorem seed_block_127 : Block16 SeedDataCheck 127 := by decide

theorem seed_block_128 : Block16 SeedDataCheck 128 := by decide

theorem seed_block_129 : Block16 SeedDataCheck 129 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (36+j.val) :=
  Fin.cases (case_block_036) (Fin.cases (case_block_037) (Fin.cases (case_block_038) (Fin.cases (case_block_039) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (117+j.val) :=
  Fin.cases (seed_block_117) (Fin.cases (seed_block_118) (Fin.cases (seed_block_119) (Fin.cases (seed_block_120) (Fin.cases (seed_block_121) (Fin.cases (seed_block_122) (Fin.cases (seed_block_123) (Fin.cases (seed_block_124) (Fin.cases (seed_block_125) (Fin.cases (seed_block_126) (Fin.cases (seed_block_127) (Fin.cases (seed_block_128) (Fin.cases (seed_block_129) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog09
