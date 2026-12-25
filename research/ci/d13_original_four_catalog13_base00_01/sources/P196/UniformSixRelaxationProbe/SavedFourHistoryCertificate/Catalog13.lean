import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog13
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0832 : CaseCheck (caseOfNat 832) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0833 :
    ¬ SharedPredecessorWindow.Supported 14 10 2 4 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0833 : CaseCheck (caseOfNat 833) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 10 2 4 1 1 1 1 1 0
  exact no_case_0833

theorem no_case_0834 :
    ¬ SharedPredecessorWindow.Supported 14 10 2 6 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0834 : CaseCheck (caseOfNat 834) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 10 2 6 1 1 1 1 1 0
  exact no_case_0834

theorem no_case_0835 :
    ¬ SharedPredecessorWindow.Supported 14 10 2 8 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0835 : CaseCheck (caseOfNat 835) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 10 2 8 1 1 1 1 1 0
  exact no_case_0835

private theorem row_0836 : CaseCheck (caseOfNat 836) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0837 : CaseCheck (caseOfNat 837) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0838 : CaseCheck (caseOfNat 838) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0839 : CaseCheck (caseOfNat 839) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0840 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 9 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0840 : CaseCheck (caseOfNat 840) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 9 1 1 1 1 1 0
  exact no_case_0840

theorem no_case_0841 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 10 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0841 : CaseCheck (caseOfNat 841) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 10 1 1 1 1 1 0
  exact no_case_0841

theorem no_case_0842 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 11 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0842 : CaseCheck (caseOfNat 842) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 11 1 1 1 1 1 0
  exact no_case_0842

theorem no_case_0843 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 12 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0843 : CaseCheck (caseOfNat 843) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 12 1 1 1 1 1 0
  exact no_case_0843

private theorem row_0844 : CaseCheck (caseOfNat 844) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0845 : CaseCheck (caseOfNat 845) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0846 : CaseCheck (caseOfNat 846) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0847 :
    ¬ SharedPredecessorWindow.Supported 14 12 6 12 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0847 : CaseCheck (caseOfNat 847) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 12 6 12 1 1 1 1 1 0
  exact no_case_0847

theorem no_case_0848 :
    ¬ SharedPredecessorWindow.Supported 14 12 6 14 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0848 : CaseCheck (caseOfNat 848) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 12 6 14 1 1 1 1 1 0
  exact no_case_0848

private theorem row_0849 : CaseCheck (caseOfNat 849) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0850 : CaseCheck (caseOfNat 850) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0851 : CaseCheck (caseOfNat 851) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0852 : CaseCheck (caseOfNat 852) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0853 : CaseCheck (caseOfNat 853) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0854 : CaseCheck (caseOfNat 854) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0855 : CaseCheck (caseOfNat 855) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0856 : CaseCheck (caseOfNat 856) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0857 : CaseCheck (caseOfNat 857) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0858 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 9 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0858 : CaseCheck (caseOfNat 858) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 9 0 1 0 1 0 1
  exact no_case_0858

theorem no_case_0859 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 10 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0859 : CaseCheck (caseOfNat 859) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 10 0 1 0 1 0 1
  exact no_case_0859

theorem no_case_0860 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 11 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0860 : CaseCheck (caseOfNat 860) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 11 0 1 0 1 0 1
  exact no_case_0860

theorem no_case_0861 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 12 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0861 : CaseCheck (caseOfNat 861) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 12 0 1 0 1 0 1
  exact no_case_0861

theorem no_case_0862 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 9 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0862 : CaseCheck (caseOfNat 862) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 9 0 1 1 1 0 1
  exact no_case_0862

theorem no_case_0863 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 10 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0863 : CaseCheck (caseOfNat 863) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 10 0 1 1 1 0 1
  exact no_case_0863

theorem no_case_0864 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 11 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0864 : CaseCheck (caseOfNat 864) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 11 0 1 1 1 0 1
  exact no_case_0864

theorem no_case_0865 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 12 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0865 : CaseCheck (caseOfNat 865) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 12 0 1 1 1 0 1
  exact no_case_0865

theorem no_case_0866 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 12 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0866 : CaseCheck (caseOfNat 866) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 12 0 1 0 1 0 1
  exact no_case_0866

theorem no_case_0867 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 14 0 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0867 : CaseCheck (caseOfNat 867) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 14 0 1 0 1 0 1
  exact no_case_0867

theorem no_case_0868 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 12 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0868 : CaseCheck (caseOfNat 868) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 12 0 1 1 1 0 1
  exact no_case_0868

theorem no_case_0869 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 14 0 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0869 : CaseCheck (caseOfNat 869) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 14 0 1 1 1 0 1
  exact no_case_0869

theorem no_case_0870 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 9 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0870 : CaseCheck (caseOfNat 870) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 9 1 1 0 1 0 1
  exact no_case_0870

theorem no_case_0871 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 10 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0871 : CaseCheck (caseOfNat 871) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 10 1 1 0 1 0 1
  exact no_case_0871

theorem no_case_0872 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 11 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0872 : CaseCheck (caseOfNat 872) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 11 1 1 0 1 0 1
  exact no_case_0872

theorem no_case_0873 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 12 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0873 : CaseCheck (caseOfNat 873) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 12 1 1 0 1 0 1
  exact no_case_0873

theorem no_case_0874 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 9 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0874 : CaseCheck (caseOfNat 874) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 9 1 1 1 1 0 1
  exact no_case_0874

theorem no_case_0875 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 10 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0875 : CaseCheck (caseOfNat 875) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 10 1 1 1 1 0 1
  exact no_case_0875

theorem no_case_0876 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 11 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0876 : CaseCheck (caseOfNat 876) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 11 1 1 1 1 0 1
  exact no_case_0876

theorem no_case_0877 :
    ¬ SharedPredecessorWindow.Supported 15 6 13 12 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0877 : CaseCheck (caseOfNat 877) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 6 13 12 1 1 1 1 0 1
  exact no_case_0877

theorem no_case_0878 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 12 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0878 : CaseCheck (caseOfNat 878) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 12 1 1 0 1 0 1
  exact no_case_0878

theorem no_case_0879 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 14 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0879 : CaseCheck (caseOfNat 879) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 14 1 1 0 1 0 1
  exact no_case_0879

theorem no_case_0880 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 12 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0880 : CaseCheck (caseOfNat 880) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 12 1 1 1 1 0 1
  exact no_case_0880

theorem no_case_0881 :
    ¬ SharedPredecessorWindow.Supported 15 7 15 14 1 1 1 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0881 : CaseCheck (caseOfNat 881) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 15 7 15 14 1 1 1 1 0 1
  exact no_case_0881

private theorem row_0882 : CaseCheck (caseOfNat 882) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0883 : CaseCheck (caseOfNat 883) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0884 : CaseCheck (caseOfNat 884) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0885 : CaseCheck (caseOfNat 885) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0886 : CaseCheck (caseOfNat 886) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0887 : CaseCheck (caseOfNat 887) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0888 : CaseCheck (caseOfNat 888) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0889 : CaseCheck (caseOfNat 889) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0890 : CaseCheck (caseOfNat 890) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0891 : CaseCheck (caseOfNat 891) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0892 :
    ¬ SharedPredecessorWindow.Supported 17 8 17 8 1 1 0 1 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0892 : CaseCheck (caseOfNat 892) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 8 17 8 1 1 0 1 0 1
  exact no_case_0892

private theorem row_0893 : CaseCheck (caseOfNat 893) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_052 : Block16 CaseCheck 52 :=
  Fin.cases (row_0832) (Fin.cases (row_0833) (Fin.cases (row_0834) (Fin.cases (row_0835) (Fin.cases (row_0836) (Fin.cases (row_0837) (Fin.cases (row_0838) (Fin.cases (row_0839) (Fin.cases (row_0840) (Fin.cases (row_0841) (Fin.cases (row_0842) (Fin.cases (row_0843) (Fin.cases (row_0844) (Fin.cases (row_0845) (Fin.cases (row_0846) (Fin.cases (row_0847) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_053 : Block16 CaseCheck 53 :=
  Fin.cases (row_0848) (Fin.cases (row_0849) (Fin.cases (row_0850) (Fin.cases (row_0851) (Fin.cases (row_0852) (Fin.cases (row_0853) (Fin.cases (row_0854) (Fin.cases (row_0855) (Fin.cases (row_0856) (Fin.cases (row_0857) (Fin.cases (row_0858) (Fin.cases (row_0859) (Fin.cases (row_0860) (Fin.cases (row_0861) (Fin.cases (row_0862) (Fin.cases (row_0863) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_054 : Block16 CaseCheck 54 :=
  Fin.cases (row_0864) (Fin.cases (row_0865) (Fin.cases (row_0866) (Fin.cases (row_0867) (Fin.cases (row_0868) (Fin.cases (row_0869) (Fin.cases (row_0870) (Fin.cases (row_0871) (Fin.cases (row_0872) (Fin.cases (row_0873) (Fin.cases (row_0874) (Fin.cases (row_0875) (Fin.cases (row_0876) (Fin.cases (row_0877) (Fin.cases (row_0878) (Fin.cases (row_0879) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_055 : Block16 CaseCheck 55 :=
  Fin.cases (row_0880) (Fin.cases (row_0881) (Fin.cases (row_0882) (Fin.cases (row_0883) (Fin.cases (row_0884) (Fin.cases (row_0885) (Fin.cases (row_0886) (Fin.cases (row_0887) (Fin.cases (row_0888) (Fin.cases (row_0889) (Fin.cases (row_0890) (Fin.cases (row_0891) (Fin.cases (row_0892) (Fin.cases (row_0893) (Fin.cases (True.intro) (Fin.cases (True.intro) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_169 : Block16 SeedDataCheck 169 := by decide

theorem seed_block_170 : Block16 SeedDataCheck 170 := by decide

theorem seed_block_171 : Block16 SeedDataCheck 171 := by decide

theorem seed_block_172 : Block16 SeedDataCheck 172 := by decide

theorem seed_block_173 : Block16 SeedDataCheck 173 := by decide

theorem seed_block_174 : Block16 SeedDataCheck 174 := by decide

theorem seed_block_175 : Block16 SeedDataCheck 175 := by decide

theorem seed_block_176 : Block16 SeedDataCheck 176 := by decide

theorem seed_block_177 : Block16 SeedDataCheck 177 := by decide

theorem seed_block_178 : Block16 SeedDataCheck 178 := by decide

theorem seed_block_179 : Block16 SeedDataCheck 179 := by decide

theorem seed_block_180 : Block16 SeedDataCheck 180 := by decide

theorem seed_block_181 : Block16 SeedDataCheck 181 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (52+j.val) :=
  Fin.cases (case_block_052) (Fin.cases (case_block_053) (Fin.cases (case_block_054) (Fin.cases (case_block_055) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (169+j.val) :=
  Fin.cases (seed_block_169) (Fin.cases (seed_block_170) (Fin.cases (seed_block_171) (Fin.cases (seed_block_172) (Fin.cases (seed_block_173) (Fin.cases (seed_block_174) (Fin.cases (seed_block_175) (Fin.cases (seed_block_176) (Fin.cases (seed_block_177) (Fin.cases (seed_block_178) (Fin.cases (seed_block_179) (Fin.cases (seed_block_180) (Fin.cases (seed_block_181) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog13
