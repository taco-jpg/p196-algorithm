import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog02
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0128 : CaseCheck (caseOfNat 128) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0129 :
    ¬ SharedPredecessorWindow.Supported 4 14 9 5 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0129 : CaseCheck (caseOfNat 129) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 14 9 5 1 1 1 0 1 1
  exact no_case_0129

theorem no_case_0130 :
    ¬ SharedPredecessorWindow.Supported 4 14 9 6 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0130 : CaseCheck (caseOfNat 130) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 14 9 6 1 1 1 0 1 1
  exact no_case_0130

theorem no_case_0131 :
    ¬ SharedPredecessorWindow.Supported 4 14 9 7 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0131 : CaseCheck (caseOfNat 131) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 14 9 7 1 1 1 0 1 1
  exact no_case_0131

theorem no_case_0132 :
    ¬ SharedPredecessorWindow.Supported 4 14 9 8 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0132 : CaseCheck (caseOfNat 132) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 4 14 9 8 1 1 1 0 1 1
  exact no_case_0132

private theorem row_0133 : CaseCheck (caseOfNat 133) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0134 : CaseCheck (caseOfNat 134) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0135 : CaseCheck (caseOfNat 135) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0136 : CaseCheck (caseOfNat 136) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0137 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 6 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0137 : CaseCheck (caseOfNat 137) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 6 0 0 0 0 1 0
  exact no_case_0137

theorem no_case_0138 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 7 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0138 : CaseCheck (caseOfNat 138) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 7 0 0 0 0 1 0
  exact no_case_0138

theorem no_case_0139 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 9 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0139 : CaseCheck (caseOfNat 139) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 9 0 0 0 0 1 0
  exact no_case_0139

theorem no_case_0140 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 6 0 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0140 : CaseCheck (caseOfNat 140) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 6 0 0 1 0 1 0
  exact no_case_0140

theorem no_case_0141 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 7 0 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0141 : CaseCheck (caseOfNat 141) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 7 0 0 1 0 1 0
  exact no_case_0141

private theorem row_0142 : CaseCheck (caseOfNat 142) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0143 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 12 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0143 : CaseCheck (caseOfNat 143) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 12 0 0 0 0 1 0
  exact no_case_0143

theorem no_case_0144 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 13 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0144 : CaseCheck (caseOfNat 144) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 13 0 0 0 0 1 0
  exact no_case_0144

theorem no_case_0145 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 16 0 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0145 : CaseCheck (caseOfNat 145) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 16 0 0 0 0 1 0
  exact no_case_0145

private theorem row_0146 : CaseCheck (caseOfNat 146) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0147 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 12 0 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0147 : CaseCheck (caseOfNat 147) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 12 0 0 1 0 1 0
  exact no_case_0147

theorem no_case_0148 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 13 0 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0148 : CaseCheck (caseOfNat 148) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 13 0 0 1 0 1 0
  exact no_case_0148

private theorem row_0149 : CaseCheck (caseOfNat 149) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0150 : CaseCheck (caseOfNat 150) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0151 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 6 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0151 : CaseCheck (caseOfNat 151) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 6 1 0 0 0 1 0
  exact no_case_0151

theorem no_case_0152 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 7 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0152 : CaseCheck (caseOfNat 152) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 7 1 0 0 0 1 0
  exact no_case_0152

theorem no_case_0153 :
    ¬ SharedPredecessorWindow.Supported 6 12 4 9 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0153 : CaseCheck (caseOfNat 153) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 12 4 9 1 0 0 0 1 0
  exact no_case_0153

private theorem row_0154 : CaseCheck (caseOfNat 154) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0155 : CaseCheck (caseOfNat 155) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0156 : CaseCheck (caseOfNat 156) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0157 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 12 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0157 : CaseCheck (caseOfNat 157) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 12 1 0 0 0 1 0
  exact no_case_0157

theorem no_case_0158 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 13 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0158 : CaseCheck (caseOfNat 158) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 13 1 0 0 0 1 0
  exact no_case_0158

theorem no_case_0159 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 16 1 0 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0159 : CaseCheck (caseOfNat 159) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 16 1 0 0 0 1 0
  exact no_case_0159

private theorem row_0160 : CaseCheck (caseOfNat 160) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0161 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 12 1 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0161 : CaseCheck (caseOfNat 161) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 12 1 0 1 0 1 0
  exact no_case_0161

theorem no_case_0162 :
    ¬ SharedPredecessorWindow.Supported 6 14 8 13 1 0 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0162 : CaseCheck (caseOfNat 162) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 14 8 13 1 0 1 0 1 0
  exact no_case_0162

private theorem row_0163 : CaseCheck (caseOfNat 163) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0164 : CaseCheck (caseOfNat 164) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0165 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 3 1 1 0 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0165 : CaseCheck (caseOfNat 165) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 3 1 1 0 0 1 1
  exact no_case_0165

private theorem row_0166 : CaseCheck (caseOfNat 166) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0167 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 6 1 1 0 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0167 : CaseCheck (caseOfNat 167) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 6 1 1 0 0 1 1
  exact no_case_0167

theorem no_case_0168 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 7 1 1 0 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0168 : CaseCheck (caseOfNat 168) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 7 1 1 0 0 1 1
  exact no_case_0168

theorem no_case_0169 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 9 1 1 0 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0169 : CaseCheck (caseOfNat 169) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 9 1 1 0 0 1 1
  exact no_case_0169

theorem no_case_0170 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 4 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0170 : CaseCheck (caseOfNat 170) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 4 1 1 1 0 1 1
  exact no_case_0170

theorem no_case_0171 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 6 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0171 : CaseCheck (caseOfNat 171) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 6 1 1 1 0 1 1
  exact no_case_0171

theorem no_case_0172 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 7 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0172 : CaseCheck (caseOfNat 172) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 7 1 1 1 0 1 1
  exact no_case_0172

theorem no_case_0173 :
    ¬ SharedPredecessorWindow.Supported 6 16 13 9 1 1 1 0 1 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0173 : CaseCheck (caseOfNat 173) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 16 13 9 1 1 1 0 1 1
  exact no_case_0173

private theorem row_0174 : CaseCheck (caseOfNat 174) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0175 : CaseCheck (caseOfNat 175) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0176 :
    ¬ SharedPredecessorWindow.Supported 6 6 14 7 0 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0176 : CaseCheck (caseOfNat 176) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 6 14 7 0 1 0 0 0 1
  exact no_case_0176

theorem no_case_0177 :
    ¬ SharedPredecessorWindow.Supported 6 6 14 8 0 1 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0177 : CaseCheck (caseOfNat 177) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 6 14 8 0 1 0 0 0 1
  exact no_case_0177

private theorem row_0178 : CaseCheck (caseOfNat 178) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0179 :
    ¬ SharedPredecessorWindow.Supported 6 6 14 7 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0179 : CaseCheck (caseOfNat 179) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 6 14 7 0 1 1 0 0 1
  exact no_case_0179

theorem no_case_0180 :
    ¬ SharedPredecessorWindow.Supported 6 6 14 8 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0180 : CaseCheck (caseOfNat 180) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 6 6 14 8 0 1 1 0 0 1
  exact no_case_0180

private theorem row_0181 : CaseCheck (caseOfNat 181) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0182 : CaseCheck (caseOfNat 182) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0183 : CaseCheck (caseOfNat 183) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0184 : CaseCheck (caseOfNat 184) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0185 : CaseCheck (caseOfNat 185) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0186 : CaseCheck (caseOfNat 186) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0187 : CaseCheck (caseOfNat 187) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0188 : CaseCheck (caseOfNat 188) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0189 : CaseCheck (caseOfNat 189) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0190 : CaseCheck (caseOfNat 190) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0191 :
    ¬ SharedPredecessorWindow.Supported 9 9 0 5 1 1 0 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0191 : CaseCheck (caseOfNat 191) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 9 0 5 1 1 0 0 1 0
  exact no_case_0191

theorem case_block_008 : Block16 CaseCheck 8 :=
  Fin.cases (row_0128) (Fin.cases (row_0129) (Fin.cases (row_0130) (Fin.cases (row_0131) (Fin.cases (row_0132) (Fin.cases (row_0133) (Fin.cases (row_0134) (Fin.cases (row_0135) (Fin.cases (row_0136) (Fin.cases (row_0137) (Fin.cases (row_0138) (Fin.cases (row_0139) (Fin.cases (row_0140) (Fin.cases (row_0141) (Fin.cases (row_0142) (Fin.cases (row_0143) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_009 : Block16 CaseCheck 9 :=
  Fin.cases (row_0144) (Fin.cases (row_0145) (Fin.cases (row_0146) (Fin.cases (row_0147) (Fin.cases (row_0148) (Fin.cases (row_0149) (Fin.cases (row_0150) (Fin.cases (row_0151) (Fin.cases (row_0152) (Fin.cases (row_0153) (Fin.cases (row_0154) (Fin.cases (row_0155) (Fin.cases (row_0156) (Fin.cases (row_0157) (Fin.cases (row_0158) (Fin.cases (row_0159) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_010 : Block16 CaseCheck 10 :=
  Fin.cases (row_0160) (Fin.cases (row_0161) (Fin.cases (row_0162) (Fin.cases (row_0163) (Fin.cases (row_0164) (Fin.cases (row_0165) (Fin.cases (row_0166) (Fin.cases (row_0167) (Fin.cases (row_0168) (Fin.cases (row_0169) (Fin.cases (row_0170) (Fin.cases (row_0171) (Fin.cases (row_0172) (Fin.cases (row_0173) (Fin.cases (row_0174) (Fin.cases (row_0175) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_011 : Block16 CaseCheck 11 :=
  Fin.cases (row_0176) (Fin.cases (row_0177) (Fin.cases (row_0178) (Fin.cases (row_0179) (Fin.cases (row_0180) (Fin.cases (row_0181) (Fin.cases (row_0182) (Fin.cases (row_0183) (Fin.cases (row_0184) (Fin.cases (row_0185) (Fin.cases (row_0186) (Fin.cases (row_0187) (Fin.cases (row_0188) (Fin.cases (row_0189) (Fin.cases (row_0190) (Fin.cases (row_0191) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_026 : Block16 SeedDataCheck 26 := by decide

theorem seed_block_027 : Block16 SeedDataCheck 27 := by decide

theorem seed_block_028 : Block16 SeedDataCheck 28 := by decide

theorem seed_block_029 : Block16 SeedDataCheck 29 := by decide

theorem seed_block_030 : Block16 SeedDataCheck 30 := by decide

theorem seed_block_031 : Block16 SeedDataCheck 31 := by decide

theorem seed_block_032 : Block16 SeedDataCheck 32 := by decide

theorem seed_block_033 : Block16 SeedDataCheck 33 := by decide

theorem seed_block_034 : Block16 SeedDataCheck 34 := by decide

theorem seed_block_035 : Block16 SeedDataCheck 35 := by decide

theorem seed_block_036 : Block16 SeedDataCheck 36 := by decide

theorem seed_block_037 : Block16 SeedDataCheck 37 := by decide

theorem seed_block_038 : Block16 SeedDataCheck 38 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (8+j.val) :=
  Fin.cases (case_block_008) (Fin.cases (case_block_009) (Fin.cases (case_block_010) (Fin.cases (case_block_011) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (26+j.val) :=
  Fin.cases (seed_block_026) (Fin.cases (seed_block_027) (Fin.cases (seed_block_028) (Fin.cases (seed_block_029) (Fin.cases (seed_block_030) (Fin.cases (seed_block_031) (Fin.cases (seed_block_032) (Fin.cases (seed_block_033) (Fin.cases (seed_block_034) (Fin.cases (seed_block_035) (Fin.cases (seed_block_036) (Fin.cases (seed_block_037) (Fin.cases (seed_block_038) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog02
