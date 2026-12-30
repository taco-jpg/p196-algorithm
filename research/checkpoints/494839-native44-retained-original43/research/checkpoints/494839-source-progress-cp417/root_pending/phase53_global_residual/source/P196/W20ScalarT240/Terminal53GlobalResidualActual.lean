import P196.W20ScalarT240.Terminal56FifteenGlobalActual
import P196.W20ScalarT240.Terminal53TwoClosedActual
import P196.W20ScalarT240.Terminal53SevenRefinedActual
import P196.W20ScalarT240.Terminal53TwelveFourthRefinedActual
import P196.W20ScalarT240.Terminal57GlobalSixActual

namespace W20ScalarT240.Terminal53GlobalResidual
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

def RefinedSource (rows : List (List Nat)) (base : Nat) : Prop :=
  ((rows.getD (base+53) []).take 3=[12,10,7] ∧
    Terminal53SevenRefined.ActualProfile rows base) ∨
  ((rows.getD (base+53) []).take 3=[12,14,12] ∧
    ∃ x : Fin 19, ∃ a b c d : Fin 2,
      Terminal53TwelveFourthRefined.ActualProfile rows base x a b c d)

def PrefixCases (q : List Nat) : Prop :=
  q∈[[12,10,7,6],[12,10,7,8],
    [12,14,12,11],[12,14,12,13],[12,14,12,15],[12,14,12,16]]

def CorrelatedCases (second third fourth cut53 cut55 fourth56 third57 : Nat) : Prop :=
  (second,third,fourth,cut53,cut55,fourth56,third57)∈[
    (10,7,6,0,1,9,5),(10,7,6,1,1,1,7),(10,7,8,1,1,9,5),
    (14,12,11,0,1,9,5),(14,12,11,1,1,1,7),
    (14,12,13,1,1,9,5),(14,12,15,1,1,9,5),(14,12,16,0,1,1,7)]

private theorem seven_correlated (x a c w z : Nat)
    (h : (x,a,c,w,z)∈[(6,0,1,9,5),(6,1,1,1,7),(8,1,1,9,5)]) :
    CorrelatedCases 10 7 x a c w z := by
  simp only [CorrelatedCases,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h ⊢
  rcases h with h | h | h <;> omega

private theorem twelve_correlated (x a b c d w z : Nat)
    (h : Terminal53TwelveFourthRefined.Selection x a b c d w z) :
    CorrelatedCases 14 12 x a c w z := by
  simp only [Terminal53TwelveFourthRefined.Selection] at h
  simp only [CorrelatedCases,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  rcases h with h | h | h | h | h <;> omega

private theorem source_prefixes (rows : List (List Nat)) (base : Nat)
    (h : RefinedSource rows base) :
    PrefixCases ((rows.getD (base+53) []).take 4) := by
  rcases h with ⟨entry,p⟩ | ⟨entry,x,a,b,c,d,p⟩
  · obtain ⟨w,a,b,c,d,s⟩ := p.prior.seven
    have values : w.val∈[6,8] := by
      rw [s.wval]
      exact p.fourth53
    rw [s.q53]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    rcases values with six | eight
    · simp only [six,PrefixCases]
      decide
    · simp only [eight,PrefixCases]
      decide
  · have values : x.val∈[11,13,15,16] := by
      rw [p.outgoing.xval]
      exact p.fourth53_values
    rw [p.outgoing.q53]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    rcases values with eleven | thirteen | fifteen | sixteen
    · simp only [eleven,PrefixCases]
      decide
    · simp only [thirteen,PrefixCases]
      decide
    · simp only [fifteen,PrefixCases]
      decide
    · simp only [sixteen,PrefixCases]
      decide

private theorem source_correlated (rows : List (List Nat)) (base : Nat)
    (h : RefinedSource rows base) :
    CorrelatedCases
      ((rows.getD (base+53) []).getD 1 0)
      ((rows.getD (base+53) []).getD 2 0)
      ((rows.getD (base+53) []).getD 3 0)
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4)
      ((rows.getD (base+56) []).getD 3 0)
      ((rows.getD (base+57) []).getD 2 0) := by
  rcases h with ⟨entry,p⟩ | ⟨entry,x,a,b,c,d,p⟩
  · have second : (rows.getD (base+53) []).getD 1 0=10 :=
      take_value _ _ 3 1 (by decide) entry
    have third : (rows.getD (base+53) []).getD 2 0=7 :=
      take_value _ _ 3 2 (by decide) entry
    rw [second,third]
    exact seven_correlated _ _ _ _ _ p.correlated
  · have second : (rows.getD (base+53) []).getD 1 0=14 :=
      take_value _ _ 3 1 (by decide) entry
    have third : (rows.getD (base+53) []).getD 2 0=12 :=
      take_value _ _ 3 2 (by decide) entry
    have value56 : (rows.getD (base+56) []).getD 3 0=
        (Terminal53TwelveFourth.row56 x a b c).getD 3 0 :=
      take_value _ _ 4 3 (by decide) p.outgoing.q56
    have value57 : (rows.getD (base+57) []).getD 2 0=
        (Terminal53TwelveFourth.row57 x a b c d).getD 2 0 :=
      take_value _ _ 3 2 (by decide) p.outgoing.q57
    have chosen := twelve_correlated _ _ _ _ _ _ _ p.selected
    rw [second,third]
    simpa only [p.outgoing.xval,p.outgoing.acut,p.outgoing.ccut,
      ←value56,←value57] using chosen

private theorem correlated_common (second third fourth a c w z : Nat)
    (h : CorrelatedCases second third fourth a c w z) :
    c=1 ∧ (w,z)∈[(9,5),(1,7)] := by
  simp only [CorrelatedCases,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases h with h | h | h | h | h | h | h | h <;> omega

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56FifteenGlobal.ActualProfile rows base
  source53 : RefinedSource rows base
  future57 : Terminal57GlobalSix.ActualProfile rows base
  q53 : PrefixCases ((rows.getD (base+53) []).take 4)
  correlated : CorrelatedCases
    ((rows.getD (base+53) []).getD 1 0)
    ((rows.getD (base+53) []).getD 2 0)
    ((rows.getD (base+53) []).getD 3 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4)
    ((rows.getD (base+56) []).getD 3 0)
    ((rows.getD (base+57) []).getD 2 0)
  cut55_four : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1
  future_pair : ((rows.getD (base+56) []).getD 3 0,
    (rows.getD (base+57) []).getD 2 0)∈[(9,5),(1,7)]

/-- The original caps/base caller only. Every incoming52, outgoing53..57,
and later57 history remains attached to the same rows and base. -/
theorem caps_global_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ActualProfile rows base := by
  have prior := Terminal56FifteenGlobal.caps_fifteen_global_profile
    width rows hc base hb
  have source : RefinedSource rows base := by
    rcases prior.q53 with two | seven | twelve
    · exact False.elim
        (Terminal53TwoClosed.caps_phase53_two_excluded width rows hc base hb two)
    · exact Or.inl ⟨seven,
        Terminal53SevenRefined.caps_phase53_seven_refined_profile
          width rows hc base hb seven⟩
    · obtain ⟨x,a,b,c,d,p⟩ :=
        Terminal53TwelveFourthRefined.caps_phase53_twelve_fourth_refined_profile
          width rows hc base hb twelve
      exact Or.inr ⟨twelve,x,a,b,c,d,p⟩
  have prefixes := source_prefixes rows base source
  have correlated := source_correlated rows base source
  have common := correlated_common _ _ _ _ _ _ _ correlated
  exact {
    prior := prior
    source53 := source
    future57 := Terminal57GlobalSix.caps_global_profile width rows hc base hb
    q53 := prefixes
    correlated := correlated
    cut55_four := common.1
    future_pair := common.2 }

theorem caps_phase53_six_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    PrefixCases ((rows.getD (base+53) []).take 4) :=
  (caps_global_profile width rows hc base hb).q53

theorem caps_phase53_eight_correlated_cases
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    CorrelatedCases
      ((rows.getD (base+53) []).getD 1 0)
      ((rows.getD (base+53) []).getD 2 0)
      ((rows.getD (base+53) []).getD 3 0)
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4)
      ((rows.getD (base+56) []).getD 3 0)
      ((rows.getD (base+57) []).getD 2 0) :=
  (caps_global_profile width rows hc base hb).correlated

theorem caps_phase55_cut4_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1 :=
  (caps_global_profile width rows hc base hb).cut55_four

theorem caps_phase56_phase57_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ((rows.getD (base+56) []).getD 3 0,
      (rows.getD (base+57) []).getD 2 0)∈[(9,5),(1,7)] :=
  (caps_global_profile width rows hc base hb).future_pair

#print axioms caps_global_profile
#print axioms caps_phase53_six_prefixes
#print axioms caps_phase53_eight_correlated_cases
#print axioms caps_phase55_cut4_one
#print axioms caps_phase56_phase57_pairs
end W20ScalarT240.Terminal53GlobalResidual
