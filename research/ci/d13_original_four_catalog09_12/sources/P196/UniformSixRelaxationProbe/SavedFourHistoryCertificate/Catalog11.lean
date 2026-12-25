import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog11
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem no_case_0704 :
    ¬ SharedPredecessorWindow.Supported 5 9 0 1 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0704 : CaseCheck (caseOfNat 704) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 9 0 1 1 1 1 0 1 0
  exact no_case_0704

theorem no_case_0705 :
    ¬ SharedPredecessorWindow.Supported 5 9 0 2 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0705 : CaseCheck (caseOfNat 705) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 9 0 2 1 1 1 0 1 0
  exact no_case_0705

theorem no_case_0706 :
    ¬ SharedPredecessorWindow.Supported 5 9 0 7 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0706 : CaseCheck (caseOfNat 706) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 9 0 7 1 1 1 0 1 0
  exact no_case_0706

private theorem row_0707 : CaseCheck (caseOfNat 707) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0708 : CaseCheck (caseOfNat 708) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0709 : CaseCheck (caseOfNat 709) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0710 :
    ¬ SharedPredecessorWindow.Supported 5 10 2 4 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0710 : CaseCheck (caseOfNat 710) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 10 2 4 1 1 1 0 1 0
  exact no_case_0710

theorem no_case_0711 :
    ¬ SharedPredecessorWindow.Supported 5 10 2 6 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0711 : CaseCheck (caseOfNat 711) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 10 2 6 1 1 1 0 1 0
  exact no_case_0711

theorem no_case_0712 :
    ¬ SharedPredecessorWindow.Supported 5 10 2 8 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0712 : CaseCheck (caseOfNat 712) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 10 2 8 1 1 1 0 1 0
  exact no_case_0712

private theorem row_0713 : CaseCheck (caseOfNat 713) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0714 : CaseCheck (caseOfNat 714) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0715 : CaseCheck (caseOfNat 715) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0716 : CaseCheck (caseOfNat 716) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0717 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 9 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0717 : CaseCheck (caseOfNat 717) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 9 1 1 1 0 1 0
  exact no_case_0717

theorem no_case_0718 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 10 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0718 : CaseCheck (caseOfNat 718) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 10 1 1 1 0 1 0
  exact no_case_0718

theorem no_case_0719 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 11 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0719 : CaseCheck (caseOfNat 719) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 11 1 1 1 0 1 0
  exact no_case_0719

theorem no_case_0720 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 12 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0720 : CaseCheck (caseOfNat 720) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 12 1 1 1 0 1 0
  exact no_case_0720

private theorem row_0721 : CaseCheck (caseOfNat 721) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0722 : CaseCheck (caseOfNat 722) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0723 : CaseCheck (caseOfNat 723) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0724 :
    ¬ SharedPredecessorWindow.Supported 5 12 6 12 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0724 : CaseCheck (caseOfNat 724) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 12 6 12 1 1 1 0 1 0
  exact no_case_0724

theorem no_case_0725 :
    ¬ SharedPredecessorWindow.Supported 5 12 6 14 1 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0725 : CaseCheck (caseOfNat 725) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 12 6 14 1 1 1 0 1 0
  exact no_case_0725

private theorem row_0726 : CaseCheck (caseOfNat 726) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0727 :
    ¬ SharedPredecessorWindow.Supported 5 15 11 2 1 0 0 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0727 : CaseCheck (caseOfNat 727) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 15 11 2 1 0 0 0 1 1
  exact no_case_0727

private theorem row_0728 : CaseCheck (caseOfNat 728) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0729 : CaseCheck (caseOfNat 729) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0730 : CaseCheck (caseOfNat 730) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0731 : CaseCheck (caseOfNat 731) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0732 : CaseCheck (caseOfNat 732) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0733 : CaseCheck (caseOfNat 733) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0734 : CaseCheck (caseOfNat 734) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0735 : CaseCheck (caseOfNat 735) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0736 : CaseCheck (caseOfNat 736) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0737 : CaseCheck (caseOfNat 737) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0738 : CaseCheck (caseOfNat 738) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0739 : CaseCheck (caseOfNat 739) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0740 : CaseCheck (caseOfNat 740) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0741 : CaseCheck (caseOfNat 741) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0742 : CaseCheck (caseOfNat 742) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0743 :
    ¬ SharedPredecessorWindow.Supported 7 17 15 6 1 0 0 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0743 : CaseCheck (caseOfNat 743) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 7 17 15 6 1 0 0 0 1 1
  exact no_case_0743

private theorem row_0744 : CaseCheck (caseOfNat 744) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0745 : CaseCheck (caseOfNat 745) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0746 : CaseCheck (caseOfNat 746) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0747 : CaseCheck (caseOfNat 747) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0748 : CaseCheck (caseOfNat 748) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0749 : CaseCheck (caseOfNat 749) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0750 : CaseCheck (caseOfNat 750) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0751 :
    ¬ SharedPredecessorWindow.Supported 9 0 2 4 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0751 : CaseCheck (caseOfNat 751) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 0 2 4 1 1 0 0 0 0
  exact no_case_0751

theorem no_case_0752 :
    ¬ SharedPredecessorWindow.Supported 9 0 2 6 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0752 : CaseCheck (caseOfNat 752) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 0 2 6 1 1 0 0 0 0
  exact no_case_0752

theorem no_case_0753 :
    ¬ SharedPredecessorWindow.Supported 9 0 2 8 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0753 : CaseCheck (caseOfNat 753) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 0 2 8 1 1 0 0 0 0
  exact no_case_0753

theorem no_case_0754 :
    ¬ SharedPredecessorWindow.Supported 9 0 2 4 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0754 : CaseCheck (caseOfNat 754) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 0 2 4 1 1 1 0 0 0
  exact no_case_0754

theorem no_case_0755 :
    ¬ SharedPredecessorWindow.Supported 9 0 2 6 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0755 : CaseCheck (caseOfNat 755) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 0 2 6 1 1 1 0 0 0
  exact no_case_0755

theorem no_case_0756 :
    ¬ SharedPredecessorWindow.Supported 9 0 2 8 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0756 : CaseCheck (caseOfNat 756) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 0 2 8 1 1 1 0 0 0
  exact no_case_0756

theorem no_case_0757 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 9 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0757 : CaseCheck (caseOfNat 757) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 9 1 1 0 0 0 0
  exact no_case_0757

theorem no_case_0758 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 10 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0758 : CaseCheck (caseOfNat 758) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 10 1 1 0 0 0 0
  exact no_case_0758

theorem no_case_0759 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 11 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0759 : CaseCheck (caseOfNat 759) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 11 1 1 0 0 0 0
  exact no_case_0759

theorem no_case_0760 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 12 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0760 : CaseCheck (caseOfNat 760) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 12 1 1 0 0 0 0
  exact no_case_0760

theorem no_case_0761 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 9 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0761 : CaseCheck (caseOfNat 761) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 9 1 1 1 0 0 0
  exact no_case_0761

theorem no_case_0762 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 10 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0762 : CaseCheck (caseOfNat 762) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 10 1 1 1 0 0 0
  exact no_case_0762

theorem no_case_0763 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 11 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0763 : CaseCheck (caseOfNat 763) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 11 1 1 1 0 0 0
  exact no_case_0763

theorem no_case_0764 :
    ¬ SharedPredecessorWindow.Supported 9 1 4 12 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0764 : CaseCheck (caseOfNat 764) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 1 4 12 1 1 1 0 0 0
  exact no_case_0764

private theorem row_0765 : CaseCheck (caseOfNat 765) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0766 :
    ¬ SharedPredecessorWindow.Supported 9 2 6 12 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0766 : CaseCheck (caseOfNat 766) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 2 6 12 1 1 0 0 0 0
  exact no_case_0766

theorem no_case_0767 :
    ¬ SharedPredecessorWindow.Supported 9 2 6 14 1 1 0 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0767 : CaseCheck (caseOfNat 767) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 2 6 14 1 1 0 0 0 0
  exact no_case_0767

theorem case_block_044 : Block16 CaseCheck 44 :=
  Fin.cases (row_0704) (Fin.cases (row_0705) (Fin.cases (row_0706) (Fin.cases (row_0707) (Fin.cases (row_0708) (Fin.cases (row_0709) (Fin.cases (row_0710) (Fin.cases (row_0711) (Fin.cases (row_0712) (Fin.cases (row_0713) (Fin.cases (row_0714) (Fin.cases (row_0715) (Fin.cases (row_0716) (Fin.cases (row_0717) (Fin.cases (row_0718) (Fin.cases (row_0719) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_045 : Block16 CaseCheck 45 :=
  Fin.cases (row_0720) (Fin.cases (row_0721) (Fin.cases (row_0722) (Fin.cases (row_0723) (Fin.cases (row_0724) (Fin.cases (row_0725) (Fin.cases (row_0726) (Fin.cases (row_0727) (Fin.cases (row_0728) (Fin.cases (row_0729) (Fin.cases (row_0730) (Fin.cases (row_0731) (Fin.cases (row_0732) (Fin.cases (row_0733) (Fin.cases (row_0734) (Fin.cases (row_0735) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_046 : Block16 CaseCheck 46 :=
  Fin.cases (row_0736) (Fin.cases (row_0737) (Fin.cases (row_0738) (Fin.cases (row_0739) (Fin.cases (row_0740) (Fin.cases (row_0741) (Fin.cases (row_0742) (Fin.cases (row_0743) (Fin.cases (row_0744) (Fin.cases (row_0745) (Fin.cases (row_0746) (Fin.cases (row_0747) (Fin.cases (row_0748) (Fin.cases (row_0749) (Fin.cases (row_0750) (Fin.cases (row_0751) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_047 : Block16 CaseCheck 47 :=
  Fin.cases (row_0752) (Fin.cases (row_0753) (Fin.cases (row_0754) (Fin.cases (row_0755) (Fin.cases (row_0756) (Fin.cases (row_0757) (Fin.cases (row_0758) (Fin.cases (row_0759) (Fin.cases (row_0760) (Fin.cases (row_0761) (Fin.cases (row_0762) (Fin.cases (row_0763) (Fin.cases (row_0764) (Fin.cases (row_0765) (Fin.cases (row_0766) (Fin.cases (row_0767) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_143 : Block16 SeedDataCheck 143 := by decide

theorem seed_block_144 : Block16 SeedDataCheck 144 := by decide

theorem seed_block_145 : Block16 SeedDataCheck 145 := by decide

theorem seed_block_146 : Block16 SeedDataCheck 146 := by decide

theorem seed_block_147 : Block16 SeedDataCheck 147 := by decide

theorem seed_block_148 : Block16 SeedDataCheck 148 := by decide

theorem seed_block_149 : Block16 SeedDataCheck 149 := by decide

theorem seed_block_150 : Block16 SeedDataCheck 150 := by decide

theorem seed_block_151 : Block16 SeedDataCheck 151 := by decide

theorem seed_block_152 : Block16 SeedDataCheck 152 := by decide

theorem seed_block_153 : Block16 SeedDataCheck 153 := by decide

theorem seed_block_154 : Block16 SeedDataCheck 154 := by decide

theorem seed_block_155 : Block16 SeedDataCheck 155 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (44+j.val) :=
  Fin.cases (case_block_044) (Fin.cases (case_block_045) (Fin.cases (case_block_046) (Fin.cases (case_block_047) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (143+j.val) :=
  Fin.cases (seed_block_143) (Fin.cases (seed_block_144) (Fin.cases (seed_block_145) (Fin.cases (seed_block_146) (Fin.cases (seed_block_147) (Fin.cases (seed_block_148) (Fin.cases (seed_block_149) (Fin.cases (seed_block_150) (Fin.cases (seed_block_151) (Fin.cases (seed_block_152) (Fin.cases (seed_block_153) (Fin.cases (seed_block_154) (Fin.cases (seed_block_155) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog11
