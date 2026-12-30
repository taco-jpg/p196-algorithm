import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenFifthEightPredecessorAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenFifthEightIncomingActual
import P196.W20ScalarT240.Terminal57FiveIncoming54ConditionalActual
import P196.W20ScalarT240.Terminal55SevenForwardJoinActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal61EightElevenFifteenFifthEightPredecessor
open ColumnNormalization Terminal76Boundary Terminal61EightElevenFifteen
open Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenFifteenEdge
private abbrev actual_forward := p196ElevenFifteenForward
private abbrev take_value := p196ElevenFifteenValue
private abbrev take_succ_getD := p196ElevenFifteenExtend

/-- A generic same-row shifted54 obstruction. The original producer below
derives width8 and both cut7 identities before calling this endpoint. -/
theorem caps_phase54_sixteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 7≤width)
    (sixth : (Q rows base 54).getD 5 0=16)
    (seventh : (Q rows base 54).getD 6 0=9)
    (cut54 : H rows base 54 7=0) (cut55 : H rows base 55 7=0) : False := by
  have before : base+54-1=base+53 := by omega
  have next53 : (base+53+1)%240=base+54 := by omega
  have next54 : (base+54+1)%240=base+55 := by omega
  have edge53 := actual_edge width rows hc (base+53) (by omega)
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  rw [next53] at edge53
  rw [next54] at edge54
  have ports := edge_ports width (base+54) _ _ edge54
  have h5 : 5<(Q rows base 54).length := by rw [ports.1]; omega
  have h6 : 6<(Q rows base 54).length := by rw [ports.1]; omega
  have low5 := ports.2.2.2.1 5
  have low6 : lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 6=1 := by
    change lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) (5+1)=1
    rw [lowCarryAt_succ _ _ 5 h5,sixth]
    omega
  have low7 : lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) 7=1 := by
    change lowCarryAt (Q rows base 54)
      (leftLow (base+54) (cut (base+54))) (6+1)=1
    rw [lowCarryAt_succ _ _ 6 h6,seventh,low6]
  have previous : highDigitAt (Q rows base 54)
      (scalarCarry (base+54)) (7-1)=9 := by
    change highDigitAt (Q rows base 54) (scalarCarry (base+54)) 6=9
    rw [highDigitAt_eq _ _ 6 h6,seventh]
    change (9+H rows base 54 7)%10=9
    rw [cut54]
  have edgeA : edgeB width (base+54-1) (Q rows base 53) (Q rows base 54)=true := by
    simpa only [before] using edge53
  have clockA : clock (base+54-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+54-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (Q rows base 55)
      (scalarCarry ((base+54+1)%240)) 7=0 := by
    simpa only [next54] using cut55
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+54)
    (Q rows base 53) (Q rows base 54) (Q rows base 55)
    edgeA edge54 clockA advanceA clockB advanceB 7 (by decide)
    hw low7 cut54 target previous

structure EarlierTrace (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x p y R : Fin 19) (K eta : Fin 2) : Prop where
  prior : Terminal57FiveIncoming54Conditional.Incoming54Profile rows base j x p y K
  Rval : R.val=(Q rows base 54).getD 6 0
  eta_cut : eta.val=H rows base 54 7
  q54 : (Q rows base 54).take 7=source54 j x.val p.val y.val ++ [R.val]
  forward54 : (Q rows base 55).take 7=
    (step 54 (source54 j x.val p.val y.val ++ [R.val]) eta.val).take 7
  same54 : K.val=(R.val+eta.val)/10
  seventh55 : (Q rows base 55).getD 6 0=
    (R.val+(y.val+(p.val+(x.val+low3 j)/10)/10)/10)%10+(y.val+K.val)%10

theorem profile_earlier_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (j : Fin 3) (x p y : Fin 19) (K : Fin 2)
    (prior : Terminal57FiveIncoming54Conditional.Incoming54Profile rows base j x p y K) :
    ∃ R : Fin 19, ∃ eta : Fin 2, EarlierTrace rows base j x p y R K eta := by
  have ports := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have h6 : 6<(Q rows base 54).length := by rw [ports.1]; omega
  let R0 := (Q rows base 54).getD 6 0
  have wide : (Q rows base 54).take 7=source54 j x.val p.val y.val ++ [R0] := by
    calc
      _ = (Q rows base 54).take 6 ++ [R0] := take_succ_getD _ 6 h6
      _ = source54 j x.val p.val y.val ++ [R0] :=
        congrArg (fun q : List Nat => q ++ [R0]) prior.q54
  have bound : R0≤18 := ports.2.2.1 R0
    (List.mem_of_mem_take (by rw [wide]; simp))
  let R : Fin 19 := ⟨R0,Nat.lt_succ_of_le bound⟩
  obtain ⟨eta,etaCut,forward⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) hw 7 (by decide)
  change (Q rows base 55).take 7=
    (step 54 ((Q rows base 54).take 7) eta.val).take 7 at forward
  rw [wide] at forward
  have recurrence := highCarryAt_eq (Q rows base 54)
    (scalarCarry (base+54)) 6 h6
  change H rows base 54 6=((Q rows base 54).getD 6 0+H rows base 54 7)/10
    at recurrence
  have link : K.val=(R.val+eta.val)/10 := by
    simpa only [←etaCut] using prior.acut.trans recurrence
  have image : (Q rows base 55).getD 6 0=
      (R.val+(y.val+(p.val+(x.val+low3 j)/10)/10)/10)%10+
        (y.val+K.val)%10 := by
    have value := (take_value _ _ 7 6 (by decide) forward).trans
      (seventh54_image j x.val p.val y.val R.val eta.val)
    rw [←link] at value
    exact value
  exact ⟨R,eta,{
    prior := prior
    Rval := rfl
    eta_cut := etaCut
    q54 := wide
    forward54 := forward
    same54 := link
    seventh55 := image }⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61EightElevenFifteenFifthEightIncoming.ActualProfile width rows base
  incoming55 : ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
    Terminal55SevenForwardJoin.ActualProfile width rows base m y v z u r s k
      A B a b e alpha beta gamma
  earlier54 : ∃ j : Fin 3, ∃ x p y R : Fin 19, ∃ K eta : Fin 2,
    EarlierTrace rows base j x p y R K eta
  fifth55 : (Q rows base 55).getD 4 0=11
  selected : Selected
    ((Q rows base 55).getD 3 0) ((Q rows base 55).getD 5 0) (H rows base 55 6)
    ((Q rows base 56).getD 5 0) ((Q rows base 55).getD 6 0) (H rows base 55 7)
    ((Q rows base 56).getD 6 0) (H rows base 56 6) ((Q rows base 57).getD 5 0)

theorem caps_phase57_thirteen_eleven_predecessor_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    ActualProfile width rows base := by
  have prior := Terminal61EightElevenFifteenFifthEightIncoming.
    caps_phase57_thirteen_eleven_eight_incoming_profile
      width rows hc base hb hfive hthirteen heleven
  have hw7 : 7≤width := by have h := prior.width_eight; omega
  obtain ⟨m,Y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,joined⟩ :=
    Terminal55SevenForwardJoin.caps_phase57_five_high_incoming_pair_profile
      width rows hc base hb hfive (Or.inl hthirteen)
  let seven := joined.prior
  let six := seven.prior.prior
  have vThree : v.val=3 := by
    have value := six.fourth_val
    rw [hthirteen] at value
    omega
  have yEleven : Y.val=11 := by
    rcases six.seed.2 with ⟨hy,hv⟩ | ⟨hy,hv⟩
    · exact hy
    · omega
  have fifth55 : (Q rows base 55).getD 4 0=11 :=
    six.prior.yval.symm.trans yEleven
  have family : (m.val=9 ∧ A.val=1) ∨ (m.val=14 ∧ A.val=0) := six.seed.1
  have mChoices : m.val=9 ∨ m.val=14 := by omega
  obtain ⟨j,x,p,y,K,input54⟩ :=
    Terminal57FiveIncoming54Conditional.caps_phase57_five_incoming54_profile
      width rows hc base hb hfive
  obtain ⟨R,eta,earlier⟩ :=
    profile_earlier_trace width rows hc base hb hw7 j x p y K input54
  have imageFour : (image55 j x.val p.val y.val K.val).getD 3 0=m.val :=
    (take_value _ _ 6 3 (by decide) input54.q55).symm.trans six.prior.mval.symm
  have imageFive : (image55 j x.val p.val y.val K.val).getD 4 0=11 :=
    (take_value _ _ 6 4 (by decide) input54.q55).symm.trans fifth55
  have imageSix : (image55 j x.val p.val y.val K.val).getD 5 0=z.val :=
    (take_value _ _ 6 5 (by decide) input54.q55).symm.trans six.zval.symm
  have fibers := incoming54_fibers j x.val p.val y.val K.val m.val
    (by omega) (by omega) (by omega) (by omega) mChoices imageFour imageFive
  have fourteenLower : m.val=14 → 2≤z.val := by
    intro h14
    rcases fibers with ⟨h9,_hx,_hp⟩ | ⟨_h14,_hx,hp⟩
    · omega
    · have lower := fourteen_sixth_lower j x.val p.val y.val K.val
        hp (by omega) (by omega)
      simpa only [imageSix] using lower
  have uCases : u.val=2 ∨ u.val=11 := by
    simpa only [six.uval] using prior.sixth56
  have source := source_cases m.val A.val z.val a.val u.val
    (by omega) (by omega) family six.cut55_link
    (by simpa only [Terminal55SevenSixth.sixth56] using six.u_eq)
    uCases fourteenLower
  have target : (k.val=1 ∧ u.val=11 ∧ s.val=9 ∧ b.val=0) ∨
      (k.val=6 ∧ ((s.val=4 ∧ b.val=0) ∨ (s.val=13 ∧ b.val=1))) := by
    rcases prior.incoming56_seventh with ⟨hk,hu,hb0,hs,_heta⟩ | ⟨hk,⟨hs,hb0⟩ | ⟨hs,hb1⟩⟩
    · exact Or.inl ⟨seven.kval.trans hk,six.uval.trans hu,
        seven.sval.trans hs,six.bcut.trans hb0⟩
    · exact Or.inr ⟨seven.kval.trans hk,Or.inl
        ⟨seven.sval.trans hs,six.bcut.trans hb0⟩⟩
    · exact Or.inr ⟨seven.kval.trans hk,Or.inr
        ⟨seven.sval.trans hs,six.bcut.trans hb1⟩⟩
  have low3Le : low3 j≤1 := by have h := low3_bound j; omega
  have low4Le : (x.val+low3 j)/10≤1 := by omega
  have low5Le : (p.val+(x.val+low3 j)/10)/10≤1 := by omega
  have sixthImage :
      (y.val+(p.val+(x.val+low3 j)/10)/10)%10+(p.val+(y.val+K.val)/10)%10=z.val :=
    (image55_coordinates j x.val p.val y.val K.val).2.2.symm.trans imageSix
  have nextImage :
      r.val=(R.val+(y.val+(p.val+(x.val+low3 j)/10)/10)/10)%10+
        (y.val+K.val)%10 := seven.rval.trans earlier.seventh55
  have nineFiber : (z.val=10 ∨ z.val=15) → p.val=8 ∨ p.val=17 := by
    intro hz
    have mNine : m.val=9 := by
      simp only [SourceCases] at source
      omega
    rcases fibers with ⟨_h9,_hx,hp⟩ | ⟨h14,_hx,_hp⟩
    · exact hp
    · omega
  have tenY : z.val=10 → y.val=2 ∨ y.val=11 := by
    intro hz
    have result := earlier_sixth_nine y.val K.val p.val ((x.val+low3 j)/10) z.val
      (by omega) (by omega) low4Le (nineFiber (Or.inl hz)) (Or.inl hz) sixthImage
    omega
  have fifteenY : z.val=15 → y.val=7 ∨ y.val=16 := by
    intro hz
    have result := earlier_sixth_nine y.val K.val p.val ((x.val+low3 j)/10) z.val
      (by omega) (by omega) low4Le (nineFiber (Or.inr hz)) (Or.inr hz) sixthImage
    omega
  have tenUpper : z.val=10 → r.val≤12 := by
    intro hz
    exact next_upper y.val K.val R.val ((p.val+(x.val+low3 j)/10)/10)
      r.val (tenY hz) (by omega) nextImage
  have fifteenLower : z.val=15 → 6≤r.val := by
    intro hz
    exact next_lower y.val K.val R.val ((p.val+(x.val+low3 j)/10)/10)
      r.val (fifteenY hz) (by omega) nextImage
  have fifteenCorner : z.val=15 → r.val≠6 := by
    intro hz hr
    have corner := lower_equal_corner y.val K.val R.val eta.val
      ((p.val+(x.val+low3 j)/10)/10)
      (fifteenY hz) (by omega) (by omega) (by omega) low5Le earlier.same54
      (by simpa only [hr] using nextImage)
    have alphaZero : alpha.val=0 := by
      have image := seven.s_eq
      change s.val=(r.val+(z.val+1)/10)%10+(r.val+alpha.val)%10 at image
      rw [hz,hr] at image
      change s.val=7+(6+alpha.val)%10 at image
      have values : s.val=4 ∨ s.val=9 ∨ s.val=13 := by
        rcases target with ⟨_hk,_hu,hs,_hb⟩ | ⟨_hk,⟨hs,_hb⟩ | ⟨hs,_hb⟩⟩
        · exact Or.inr (Or.inl hs)
        · exact Or.inl hs
        · exact Or.inr (Or.inr hs)
      exact fifteen_six_alpha s.val alpha.val (by omega) image values
    have yValue : (Q rows base 54).getD 5 0=16 :=
      input54.yval.symm.trans corner.1
    have RValue : (Q rows base 54).getD 6 0=9 :=
      earlier.Rval.symm.trans corner.2.2.1
    have cut54 : H rows base 54 7=0 :=
      earlier.eta_cut.symm.trans corner.2.2.2
    have cut55 : H rows base 55 7=0 := seven.alpha_cut.symm.trans alphaZero
    exact caps_phase54_sixteen_nine_zero_excluded width rows hc base hb hw7
      yValue RValue cut54 cut55
  have chosen := refined_cases m.val z.val a.val u.val r.val alpha.val
    s.val b.val k.val (by omega) (by omega) source seven.cut55_link
    (by simpa only [Terminal55SevenSeventh.seventh56] using seven.s_eq)
    target tenUpper fifteenLower fifteenCorner
  refine {
    prior := prior
    incoming55 := ⟨m,Y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,joined⟩
    earlier54 := ⟨j,x,p,y,R,K,eta,earlier⟩
    fifth55 := fifth55
    selected := ?_ }
  simpa only [Q,H,six.prior.mval,six.zval,six.acut,six.uval,
    seven.rval,seven.alpha_cut,seven.sval,six.bcut,seven.kval] using chosen

theorem caps_phase57_thirteen_eleven_sixth55_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 55).getD 5 0∈[5,10,15] := by
  have p := caps_phase57_thirteen_eleven_predecessor_profile
    width rows hc base hb hfive hthirteen heleven
  have h := p.selected
  simp only [Selected] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem caps_phase57_thirteen_eleven_seventh55_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 55).getD 6 0∈[2,4,6,9,11] := by
  have p := caps_phase57_thirteen_eleven_predecessor_profile
    width rows hc base hb hfive hthirteen heleven
  have h := p.selected
  simp only [Selected] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms caps_phase54_sixteen_nine_zero_excluded
#print axioms profile_earlier_trace
#print axioms caps_phase57_thirteen_eleven_predecessor_profile
#print axioms caps_phase57_thirteen_eleven_sixth55_values
#print axioms caps_phase57_thirteen_eleven_seventh55_values
end W20ScalarT240.Terminal61EightElevenFifteenFifthEightPredecessor
