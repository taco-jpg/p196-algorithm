import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog01
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem no_case_0064 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 16 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0064 : CaseCheck (caseOfNat 64) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 16 0 1 1 0 0 1
  exact no_case_0064

theorem no_case_0065 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 17 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0065 : CaseCheck (caseOfNat 65) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 17 0 1 1 0 0 1
  exact no_case_0065

private theorem row_0066 : CaseCheck (caseOfNat 66) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0067 : CaseCheck (caseOfNat 67) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0068 : CaseCheck (caseOfNat 68) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0069 : CaseCheck (caseOfNat 69) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0070 : CaseCheck (caseOfNat 70) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0071 : CaseCheck (caseOfNat 71) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0072 : CaseCheck (caseOfNat 72) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0073 : CaseCheck (caseOfNat 73) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0074 : CaseCheck (caseOfNat 74) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0075 : CaseCheck (caseOfNat 75) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0076 : CaseCheck (caseOfNat 76) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0077 : CaseCheck (caseOfNat 77) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0078 : CaseCheck (caseOfNat 78) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0079 : CaseCheck (caseOfNat 79) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0080 :
    ¬ SharedPredecessorWindow.Supported 2 6 13 6 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0080 : CaseCheck (caseOfNat 80) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 6 13 6 1 1 1 0 0 1
  exact no_case_0080

theorem no_case_0081 :
    ¬ SharedPredecessorWindow.Supported 2 6 13 7 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0081 : CaseCheck (caseOfNat 81) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 6 13 7 1 1 1 0 0 1
  exact no_case_0081

theorem no_case_0082 :
    ¬ SharedPredecessorWindow.Supported 2 6 13 9 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0082 : CaseCheck (caseOfNat 82) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 6 13 9 1 1 1 0 0 1
  exact no_case_0082

private theorem row_0083 : CaseCheck (caseOfNat 83) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0084 : CaseCheck (caseOfNat 84) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0085 : CaseCheck (caseOfNat 85) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0086 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 12 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0086 : CaseCheck (caseOfNat 86) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 12 1 1 1 0 0 1
  exact no_case_0086

theorem no_case_0087 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 13 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0087 : CaseCheck (caseOfNat 87) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 13 1 1 1 0 0 1
  exact no_case_0087

theorem no_case_0088 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 16 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0088 : CaseCheck (caseOfNat 88) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 16 1 1 1 0 0 1
  exact no_case_0088

theorem no_case_0089 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 17 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0089 : CaseCheck (caseOfNat 89) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 17 1 1 1 0 0 1
  exact no_case_0089

private theorem row_0090 : CaseCheck (caseOfNat 90) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0091 : CaseCheck (caseOfNat 91) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0092 : CaseCheck (caseOfNat 92) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0093 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 5 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0093 : CaseCheck (caseOfNat 93) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 5 0 1 1 0 0 1
  exact no_case_0093

theorem no_case_0094 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 6 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0094 : CaseCheck (caseOfNat 94) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 6 0 1 1 0 0 1
  exact no_case_0094

theorem no_case_0095 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 7 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0095 : CaseCheck (caseOfNat 95) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 7 0 1 1 0 0 1
  exact no_case_0095

theorem no_case_0096 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 8 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0096 : CaseCheck (caseOfNat 96) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 8 0 1 1 0 0 1
  exact no_case_0096

theorem no_case_0097 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 5 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0097 : CaseCheck (caseOfNat 97) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 5 0 0 0 0 1 0
  exact no_case_0097

theorem no_case_0098 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 6 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0098 : CaseCheck (caseOfNat 98) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 6 0 0 0 0 1 0
  exact no_case_0098

theorem no_case_0099 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 7 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0099 : CaseCheck (caseOfNat 99) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 7 0 0 0 0 1 0
  exact no_case_0099

theorem no_case_0100 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 8 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0100 : CaseCheck (caseOfNat 100) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 8 0 0 0 0 1 0
  exact no_case_0100

private theorem row_0101 : CaseCheck (caseOfNat 101) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0102 : CaseCheck (caseOfNat 102) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0103 : CaseCheck (caseOfNat 103) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0104 : CaseCheck (caseOfNat 104) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0105 : CaseCheck (caseOfNat 105) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0106 : CaseCheck (caseOfNat 106) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0107 : CaseCheck (caseOfNat 107) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0108 : CaseCheck (caseOfNat 108) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0109 : CaseCheck (caseOfNat 109) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0110 : CaseCheck (caseOfNat 110) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0111 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 5 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0111 : CaseCheck (caseOfNat 111) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 5 1 1 1 0 0 1
  exact no_case_0111

theorem no_case_0112 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 6 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0112 : CaseCheck (caseOfNat 112) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 6 1 1 1 0 0 1
  exact no_case_0112

theorem no_case_0113 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 7 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0113 : CaseCheck (caseOfNat 113) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 7 1 1 1 0 0 1
  exact no_case_0113

theorem no_case_0114 :
    ¬ SharedPredecessorWindow.Supported 4 9 9 8 1 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0114 : CaseCheck (caseOfNat 114) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 9 9 8 1 1 1 0 0 1
  exact no_case_0114

theorem no_case_0115 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 5 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0115 : CaseCheck (caseOfNat 115) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 5 1 0 0 0 1 0
  exact no_case_0115

theorem no_case_0116 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 6 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0116 : CaseCheck (caseOfNat 116) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 6 1 0 0 0 1 0
  exact no_case_0116

theorem no_case_0117 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 7 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0117 : CaseCheck (caseOfNat 117) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 7 1 0 0 0 1 0
  exact no_case_0117

theorem no_case_0118 :
    ¬ SharedPredecessorWindow.Supported 4 10 0 8 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0118 : CaseCheck (caseOfNat 118) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 10 0 8 1 0 0 0 1 0
  exact no_case_0118

private theorem row_0119 : CaseCheck (caseOfNat 119) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0120 : CaseCheck (caseOfNat 120) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0121 : CaseCheck (caseOfNat 121) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0122 : CaseCheck (caseOfNat 122) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0123 : CaseCheck (caseOfNat 123) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0124 : CaseCheck (caseOfNat 124) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0125 : CaseCheck (caseOfNat 125) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0126 : CaseCheck (caseOfNat 126) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0127 : CaseCheck (caseOfNat 127) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_004 : Block16 CaseCheck 4 :=
  Fin.cases (row_0064) (Fin.cases (row_0065) (Fin.cases (row_0066) (Fin.cases (row_0067) (Fin.cases (row_0068) (Fin.cases (row_0069) (Fin.cases (row_0070) (Fin.cases (row_0071) (Fin.cases (row_0072) (Fin.cases (row_0073) (Fin.cases (row_0074) (Fin.cases (row_0075) (Fin.cases (row_0076) (Fin.cases (row_0077) (Fin.cases (row_0078) (Fin.cases (row_0079) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_005 : Block16 CaseCheck 5 :=
  Fin.cases (row_0080) (Fin.cases (row_0081) (Fin.cases (row_0082) (Fin.cases (row_0083) (Fin.cases (row_0084) (Fin.cases (row_0085) (Fin.cases (row_0086) (Fin.cases (row_0087) (Fin.cases (row_0088) (Fin.cases (row_0089) (Fin.cases (row_0090) (Fin.cases (row_0091) (Fin.cases (row_0092) (Fin.cases (row_0093) (Fin.cases (row_0094) (Fin.cases (row_0095) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_006 : Block16 CaseCheck 6 :=
  Fin.cases (row_0096) (Fin.cases (row_0097) (Fin.cases (row_0098) (Fin.cases (row_0099) (Fin.cases (row_0100) (Fin.cases (row_0101) (Fin.cases (row_0102) (Fin.cases (row_0103) (Fin.cases (row_0104) (Fin.cases (row_0105) (Fin.cases (row_0106) (Fin.cases (row_0107) (Fin.cases (row_0108) (Fin.cases (row_0109) (Fin.cases (row_0110) (Fin.cases (row_0111) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_007 : Block16 CaseCheck 7 :=
  Fin.cases (row_0112) (Fin.cases (row_0113) (Fin.cases (row_0114) (Fin.cases (row_0115) (Fin.cases (row_0116) (Fin.cases (row_0117) (Fin.cases (row_0118) (Fin.cases (row_0119) (Fin.cases (row_0120) (Fin.cases (row_0121) (Fin.cases (row_0122) (Fin.cases (row_0123) (Fin.cases (row_0124) (Fin.cases (row_0125) (Fin.cases (row_0126) (Fin.cases (row_0127) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_013 : Block16 SeedDataCheck 13 := by decide

theorem seed_block_014 : Block16 SeedDataCheck 14 := by decide

theorem seed_block_015 : Block16 SeedDataCheck 15 := by decide

theorem seed_block_016 : Block16 SeedDataCheck 16 := by decide

theorem seed_block_017 : Block16 SeedDataCheck 17 := by decide

theorem seed_block_018 : Block16 SeedDataCheck 18 := by decide

theorem seed_block_019 : Block16 SeedDataCheck 19 := by decide

theorem seed_block_020 : Block16 SeedDataCheck 20 := by decide

theorem seed_block_021 : Block16 SeedDataCheck 21 := by decide

theorem seed_block_022 : Block16 SeedDataCheck 22 := by decide

theorem seed_block_023 : Block16 SeedDataCheck 23 := by decide

theorem seed_block_024 : Block16 SeedDataCheck 24 := by decide

theorem seed_block_025 : Block16 SeedDataCheck 25 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (4+j.val) :=
  Fin.cases (case_block_004) (Fin.cases (case_block_005) (Fin.cases (case_block_006) (Fin.cases (case_block_007) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (13+j.val) :=
  Fin.cases (seed_block_013) (Fin.cases (seed_block_014) (Fin.cases (seed_block_015) (Fin.cases (seed_block_016) (Fin.cases (seed_block_017) (Fin.cases (seed_block_018) (Fin.cases (seed_block_019) (Fin.cases (seed_block_020) (Fin.cases (seed_block_021) (Fin.cases (seed_block_022) (Fin.cases (seed_block_023) (Fin.cases (seed_block_024) (Fin.cases (seed_block_025) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog01
