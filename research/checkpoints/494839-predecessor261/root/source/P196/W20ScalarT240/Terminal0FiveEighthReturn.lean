import P196.W20ScalarT240.Terminal0FiveEighthActual
import P196.W20ScalarT240.Terminal0FiveSeventhReturn

namespace W20ScalarT240.Terminal0FiveEighth
open ColumnNormalization ActualPrefixForward PrefixNextBaseTransport Terminal76FifthThreeSeventh
set_option autoImplicit false
set_option Elab.async false

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem extend_six (q : List Nat) (a b c d e f : Nat)
    (hp : q.take 6=[a,b,c,d,e,f]) (hl : 8≤q.length) :
    q.take 8=[a,b,c,d,e,f,q.getD 6 0,q.getD 7 0] := by
  rcases q with _ | ⟨x0,q⟩
  · simp at hl
  rcases q with _ | ⟨x1,q⟩
  · simp at hl
  rcases q with _ | ⟨x2,q⟩
  · simp at hl
  rcases q with _ | ⟨x3,q⟩
  · simp at hl
  rcases q with _ | ⟨x4,q⟩
  · simp at hl
  rcases q with _ | ⟨x5,q⟩
  · simp at hl
  rcases q with _ | ⟨x6,q⟩
  · simp at hl
  rcases q with _ | ⟨x7,q⟩
  · simp at hl
  simp_all

theorem caps_phase76_12043_next_five_eighth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfive : (rows.getD (nextBase base) []).getD 4 0=5) :
    ((rows.getD (nextBase base) []).getD 5 0=9 ∨
     (rows.getD (nextBase base) []).getD 5 0=16 ∨
     (rows.getD (nextBase base) []).getD 5 0=18) ∧
    (rows.getD (nextBase base) []).getD 7 0 ∈
      eighthChoices ((rows.getD (nextBase base) []).getD 5 0)
        ((rows.getD (nextBase base) []).getD 6 0) := by
  have hw7 : 7≤width := by omega
  have selected := (Terminal0FiveSeventh.caps_phase76_12043_next_five_seventh
    width rows hc base hb hw7 w z hentry hfive).1
  obtain ⟨a,b,c,e,t,r,u,s,v,k,x,y,_ea,_eb,_ec,_ee,_cutA,_cutB,_cutC,_cutE,
    _hp,_q77,_q78,_q79,qnext⟩ :=
    caps_phase76_12043_seventh_profile width rows hc base hb hw7 w z hentry
  have vx : (rows.getD (nextBase base) []).getD 4 0=x := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) qnext
    dsimp only at h
    rw [take_getD _ 6 4 (by decide)] at h
    exact h
  have vy : (rows.getD (nextBase base) []).getD 5 0=y := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) qnext
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have x5 : x=5 := vx.symm.trans hfive
  have entry6 : (rows.getD (nextBase base) []).take 6=[17,3,6,10,5,y] := by
    simpa only [x5] using qnext
  have nextAllowed := nextBase_allowed base hb
  have len := (caps_head_data width rows hc (nextBase base) (by omega)).source_length
  have entry8 := extend_six (rows.getD (nextBase base) []) 17 3 6 10 5 y entry6
    (by rw [len]; exact hw)
  have yc : y=9 ∨ y=16 ∨ y=18 := by simpa only [vy] using selected
  have result := caps_base_1736105_eighth_profile width rows hc (nextBase base)
    nextAllowed hw y ((rows.getD (nextBase base) []).getD 6 0)
      ((rows.getD (nextBase base) []).getD 7 0) yc entry8
  refine ⟨selected,?_⟩
  simpa only [vy] using result


theorem caps_phase76_12043_next_five_sixteen_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (w z : Nat)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,3,w,z])
    (hfive : (rows.getD (nextBase base) []).getD 4 0=5)
    (hsix : (rows.getD (nextBase base) []).getD 5 0=16) :
    (rows.getD (nextBase base) []).getD 6 0=0 ∨
    (rows.getD (nextBase base) []).getD 6 0=1 ∨
    (rows.getD (nextBase base) []).getD 6 0=9 ∨
    (rows.getD (nextBase base) []).getD 6 0=10 := by
  have hw7 : 7≤width := by omega
  have profile := (caps_phase76_12043_next_five_eighth width rows hc base hb hw w z hentry hfive).2
  have old := Terminal0FiveSeventh.caps_phase76_12043_next_five_seventh
    width rows hc base hb hw7 w z hentry hfive
  have ne2 : (rows.getD (nextBase base) []).getD 6 0≠2 := by
    intro h
    simp only [hsix,h,eighthChoices,List.not_mem_nil] at profile
  have ne11 : (rows.getD (nextBase base) []).getD 6 0≠11 := by
    intro h
    simp only [hsix,h,eighthChoices,List.not_mem_nil] at profile
  have cover := old.2.2.1 hsix
  omega

#print axioms caps_phase76_12043_next_five_eighth
#print axioms caps_phase76_12043_next_five_sixteen_seventh
end W20ScalarT240.Terminal0FiveEighth
