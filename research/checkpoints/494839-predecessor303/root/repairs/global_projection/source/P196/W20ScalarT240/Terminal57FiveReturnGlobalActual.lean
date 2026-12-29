import P196.W20ScalarT240.Terminal60SeventeenLowerActual
import P196.W20ScalarT240.Terminal57FiveNineReturnActual

namespace W20ScalarT240.Terminal57FiveReturnGlobal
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

private theorem twelve_sources (w a c v z : Nat)
    (h : Terminal57FiveHigh.Selection w a c v z) (hz : z=12)
    (remaining : (w,a)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)]) :
    ((w=11 ∧ a=0) ∨ (w=15 ∧ a=1)) ∨
    ((w=13 ∧ a=0) ∨ (w=17 ∧ a=1)) := by
  obtain ⟨lower,old⟩ := h
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at old
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at remaining
  rcases old with h | h | h | h | h | h | h | h | h | h
  all_goals omega

def TwelveEvidence (rows : List (List Nat)) (base : Nat) : Prop :=
  (∃ w x : Fin 19, ∃ a b c d : Fin 2,
    Terminal57FiveNineReturn.ActualProfile rows base w x a b c d) ∨
  (∃ i : Fin 2, ∃ x : Fin 19, ∃ d : Fin 2,
    i.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4 ∧
    Terminal60SeventeenLower.ActualProfile rows base i x d)

def ReturnCases (rows : List (List Nat)) (base : Nat) : Prop :=
  ((rows.getD (base+61) []).getD 2 0=11 ∧
    (rows.getD (base+61) []).getD 3 0∈[10,11,14,15] ∧
    (rows.getD (base+65) []).getD 1 0=13 ∧
    (rows.getD (base+65) []).getD 2 0∈[4,6,7,8]) ∨
  ((rows.getD (base+61) []).getD 2 0=12 ∧
    (rows.getD (base+61) []).getD 3 0∈[10,11,14,15,16] ∧
    (rows.getD (base+65) []).getD 1 0=17 ∧
    (rows.getD (base+65) []).getD 2 0∈[11,12,16,17])

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57FiveGlobal.ActualProfile rows base
  remaining : ((rows.getD (base+57) []).getD 3 0,
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)∈
      [(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)]
  later : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal61EightFourth.ActualProfile rows base
      ((rows.getD (base+61) []).getD 2 0) w a b c d
  extension : (rows.getD (base+61) []).getD 2 0=12 → TwelveEvidence rows base
  cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1
  cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0
  returns : ReturnCases rows base

theorem caps_phase57_five_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ActualProfile rows base := by
  obtain ⟨prior,remaining⟩ :=
    Terminal57FiveHighFifth.caps_phase57_five_remaining_profile width rows hc base hb hfive
  obtain ⟨w,A,B,C,D,p⟩ := prior.forward
  have values := Terminal57FiveGlobal.caps_phase57_five_values width rows hc base hb hfive
  obtain ⟨y,z,a,b,c,d,q⟩ :=
    (Terminal57SixtyFive.caps_phase61_refined_profile width rows hc base hb).earlier61
  have entry : (rows.getD (base+61) []).take 3=
      [7,8,(rows.getD (base+61) []).getD 2 0] := by
    simpa only [q.second61_eq,q.third61_eq,p.second61] using q.prefix61
  have later := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb ((rows.getD (base+61) []).getD 2 0) values.2.2 entry
  obtain ⟨r,e,f,g,h,next⟩ := later
  rcases values.2.2 with h11 | h12
  · have entry11 : (rows.getD (base+61) []).take 3=[7,8,11] := by
      simpa only [h11] using entry
    have vals := Terminal61EightFourth.caps_phase61_eleven_fourth_values
      width rows hc base hb entry11
    have source11 : Terminal61EightFourth.SourceEntry 11
        (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
        ((rows.getD (base+65) []).getD 1 0) := by
      rw [next.cut61_link]
      simpa only [h11] using next.entry
    have cut := Terminal61EightFourth.entry_eleven _ _ source11
    exact {
      prior := prior
      remaining := remaining
      later := ⟨r,e,f,g,h,next⟩
      extension := by intro hn; exfalso; omega
      cut61 := cut.1
      cut63 := next.cut63_zero
      returns := Or.inl ⟨h11,vals.1,vals.2.2.2.1,vals.2.2.2.2⟩ }
  · have sourcePairs : (w.val,A.val)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)] := by
      simpa only [p.wval,p.acut] using remaining
    have z12 : (Terminal57FiveHigh.row61 w.val A B C D).getD 2 0=12 :=
      (take_value _ _ 3 2 (by decide) p.q61).symm.trans h12
    have sources := twelve_sources _ _ _ _ _ p.selection z12 sourcePairs
    have support : TwelveEvidence rows base := by
      rcases sources with nine | high
      · apply Or.inl
        apply Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
          width rows hc base hb hfive
        simpa only [p.wval,p.acut] using nine
      · apply Or.inr
        have actual : ((rows.getD (base+57) []).getD 3 0=13 ∧
            highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
          ((rows.getD (base+57) []).getD 3 0=17 ∧
            highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) := by
          simpa only [p.wval,p.acut] using high
        exact (Terminal60SeventeenLower.caps_phase57_five_high_return_profile
          width rows hc base hb hfive actual).2
    have lower : 7≤(rows.getD (base+61) []).getD 3 0 := by
      rcases support with ⟨_w,_x,_a,_b,_c,_d,nine⟩ | ⟨_i,_x,_d,_cut,high⟩
      · have choices := nine.fourth61
        simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
        omega
      · exact high.lower
    have entry12 : (rows.getD (base+61) []).take 3=[7,8,12] := by
      simpa only [h12] using entry
    have vals := Terminal61EightFourth.caps_phase61_twelve_fourth_values
      width rows hc base hb entry12
    have high : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 ∧
        (rows.getD (base+61) []).getD 3 0∈[10,11,14,15,16] ∧
        (rows.getD (base+65) []).getD 1 0=17 ∧
        (rows.getD (base+65) []).getD 2 0∈[11,12,16,17] := by
      rcases vals.2 with low | high
      · have choices := low.2.1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
        omega
      · exact high
    exact {
      prior := prior
      remaining := remaining
      later := ⟨r,e,f,g,h,next⟩
      extension := fun _ => support
      cut61 := high.1
      cut63 := next.cut63_zero
      returns := Or.inr ⟨h12,high.2⟩ }

theorem caps_phase57_five_return_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0 ∧
    ReturnCases rows base := by
  have p := caps_phase57_five_return_profile width rows hc base hb hfive
  exact ⟨p.cut61,p.cut63,p.returns⟩

theorem caps_phase57_five_phase61_phase65_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ((rows.getD (base+61) []).getD 2 0,(rows.getD (base+65) []).getD 1 0)∈
      [(11,13),(12,17)] := by
  have h := (caps_phase57_five_return_profile width rows hc base hb hfive).returns
  rcases h with ⟨h11,_four,h13,_third⟩ | ⟨h12,_four,h17,_third⟩
  · simp only [h11,h13,List.mem_cons,List.not_mem_nil,or_false,true_or]
  · simp only [h12,h17,List.mem_cons,List.not_mem_nil,or_false,or_true]

theorem caps_phase57_five_second65_ne_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    (rows.getD (base+65) []).getD 1 0≠15 := by
  have h := (caps_phase57_five_return_profile width rows hc base hb hfive).returns
  rcases h with ⟨_h11,_four,h13,_third⟩ | ⟨_h12,_four,h17,_third⟩
  all_goals omega

#print axioms caps_phase57_five_return_profile
#print axioms caps_phase57_five_return_values
#print axioms caps_phase57_five_phase61_phase65_pairs
#print axioms caps_phase57_five_second65_ne_fifteen
end W20ScalarT240.Terminal57FiveReturnGlobal
