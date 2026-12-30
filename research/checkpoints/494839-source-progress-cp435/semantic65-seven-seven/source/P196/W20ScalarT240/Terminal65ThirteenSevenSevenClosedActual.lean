import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal65ThirteenSevenSevenClosedAlgebra
import P196.W20ScalarT240.Terminal65ThirteenSevenLateActual
import P196.W20ScalarT240.Terminal73ThirteenFourFiveClosedActual
import P196.W20ScalarT240.Terminal73ThirteenSelectedClosedActual
import P196.W20ScalarT240.Terminal73FifteenFourthPortsActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual

namespace W20ScalarT240.Terminal65ThirteenSevenSevenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196ThirteenSevenLateEdge
private abbrev phase_lt := p196ThirteenSevenLatePhase
private abbrev take_value := p196ThirteenSevenLateValue
private abbrev take_succ_getD := p196ThirteenSevenLateTakeSucc
private abbrev actual_cut := p196ThirteenSevenLateCut

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (r : Fin 19) (k : Fin 2) : Prop where
  prior : ∃ m : Fin 2, ∃ p : Fin 19, ∃ A B C D : Fin 2, ∃ x : Fin 19,
    Terminal65ThirteenSevenLate.LateProfile width rows base m p A B C D x
  entry65 : (Q rows base 65).take 4=[5,13,7,7]
  width_six : 6≤width
  q68five : (Q rows base 68).take 5=[3,18,5,6,0]
  cut68_four : H rows base 68 4=0
  q69four : (Q rows base 69).take 4=[12,14,11,6]
  rval : r.val=(Q rows base 68).getD 5 0
  kcut : k.val=H rows base 68 6
  q68six : (Q rows base 68).take 6=[3,18,5,6,0,r.val]
  cut68_five : H rows base 68 5=(r.val+k.val)/10
  image69 : (Q rows base 69).take 5=
    (step 68 [3,18,5,6,0,r.val] k.val).take 5
  fifth69_image : (Q rows base 69).getD 4 0=r.val%10+(r.val+k.val)/10
  fifth69_upper : (Q rows base 69).getD 4 0≤10

theorem caps_phase65_thirteen_seven_seven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 4=[5,13,7,7]) :
    ∃ r : Fin 19, ∃ k : Fin 2, IncomingProfile width rows base r k := by
  have entry3 : (Q rows base 65).take 3=[5,13,7] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨m,p,A,B,C,D,x,old⟩ :=
    Terminal65ThirteenSevenLate.caps_phase65_thirteen_seven_late_profile
      width rows hc base hb entry3
  have fourth65 : (Q rows base 65).getD 3 0=7 :=
    take_value _ _ 4 3 (by decide) entry
  have sourceCase := old.prior.source_case
  rw [fourth65] at sourceCase
  have mzero : m.val=0 := by
    simp only [Terminal65ThirteenSevenLate.SourceCase] at sourceCase
    omega
  have mfix : m=(0 : Fin 2) := Fin.ext mzero
  subst m
  obtain ⟨E,F,G,J,late⟩ := old.late69
  have xsix : x.val=6 := by
    have selected := late.selected
    simp only [Terminal65SeventeenTwoThreeFuture.FinalPort] at selected
    omega
  have q69four : (Q rows base 69).take 4=[12,14,11,6] := by
    simpa only [xsix] using old.prior.q69
  have image69 := old.prior.image69
  rw [old.prior.q68] at image69
  have output := take_value _ _ 4 3 (by decide) image69
  have target : (Q rows base 69).getD 3 0=6 :=
    take_value _ _ 4 3 (by decide) q69four
  have zero : (Q rows base 68).getD 4 0=0 :=
    moving68_six_zero _ D.val old.prior.fifth68_bound
      (Nat.le_of_lt_succ D.isLt) (output.symm.trans target)
  have q68five : (Q rows base 68).take 5=[3,18,5,6,0] := by
    simpa only [zero] using old.prior.q68
  have cut68four : H rows base 68 4=0 := by
    have linked := old.prior.cut68_link
    rw [zero] at linked
    have bound := D.isLt
    omega
  have hw5 := old.prior.width_five
  have hw6 : 6≤width := by
    by_cases hw : 6≤width
    · exact hw
    · have hwidth : width=5 := by omega
      have tail := caps_scalar_tail width rows hc (base+68)
        (phase_lt base 68 hb (by decide))
      have value : (Q rows base 68).getD 4 0=0 :=
        take_value _ _ 5 4 (by decide) q68five
      have scalarZero : scalar (base+68)=0 := by
        rw [hwidth] at tail
        change (Q rows base 68).getD 4 0=scalar (base+68) at tail
        exact tail.symm.trans value
      exact False.elim ((scalar68_nonzero base hb) scalarZero)
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc _ (phase_lt base 68 hb (by decide)))
  have i68 : 5<(Q rows base 68).length := by
    rw [ports68.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  let r0 := (Q rows base 68).getD 5 0
  have wide68 : (Q rows base 68).take 6=[3,18,5,6,0,r0] := by
    have result := take_succ_getD (Q rows base 68) 5 i68
    rw [q68five] at result
    exact result
  have rb : r0≤18 := ports68.2.2.1 r0
    (List.mem_of_mem_take (by rw [wide68]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q68six : (Q rows base 68).take 6=[3,18,5,6,0,r.val] := wide68
  obtain ⟨k,kcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide)
    6 (by decide) hw6 5 (by decide)
  have source : H rows base 68 5=(r.val+k.val)/10 :=
    actual_cut width rows hc (base+68) (phase_lt base 68 hb (by decide))
      5 hw6 _ q68six k kcut
  have fullImage : (Q rows base 69).take 5=
      (step 68 [3,18,5,6,0,r.val] k.val).take 5 := by
    simpa only [q68six] using out68
  have value69 := take_value _ _ 5 4 (by decide) fullImage
  have arithmetic := moving68_zero_next r.val k.val
    (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ k.isLt)
  have fifth69 : (Q rows base 69).getD 4 0=r.val%10+(r.val+k.val)/10 :=
    value69.trans arithmetic.1
  exact ⟨r,k,{
    prior := ⟨0,p,A,B,C,D,x,old⟩
    entry65 := entry
    width_six := hw6
    q68five := q68five
    cut68_four := cut68four
    q69four := q69four
    rval := rfl
    kcut := kcut
    q68six := q68six
    cut68_five := source
    image69 := fullImage
    fifth69_image := fifth69
    fifth69_upper := by rw [fifth69]; exact arithmetic.2 }⟩

structure Small69Profile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (v : Fin 11) (a b c d : Fin 2) : Prop where
  prior69 : ∃ A B C D : Fin 2,
    Terminal65SeventeenTwoThreeFuture.Late69Profile width rows base 0 6 A B C D
  width_five : 5≤width
  vval : v.val=(Q rows base 69).getD 4 0
  acut : a.val=H rows base 69 5
  bcut : b.val=H rows base 70 5
  ccut : c.val=H rows base 71 5
  dcut : d.val=H rows base 72 5
  q69 : (Q rows base 69).take 5=[12,14,11,6,v.val]
  q70 : (Q rows base 70).take 5=row70 v a
  q71 : (Q rows base 71).take 5=row71 v a b
  q72 : (Q rows base 72).take 5=row72 v a b c
  q73 : (Q rows base 73).take 4=row73 v a b c d
  selected : LateResult (row73 v a b c d)

theorem caps_phase69_fourteen_eleven_six_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,11,6])
    (upper : (Q rows base 69).getD 4 0≤10) :
    ∃ v : Fin 11, ∃ a b c d : Fin 2, Small69Profile width rows base v a b c d := by
  have prior := Terminal65SeventeenTwoThreeFuture.caps_phase69_fourteen_small_late_profile
    width rows hc base hb (0 : Fin 2) 6 entry (by decide)
  have hw5 := caps_width_five width rows hc
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  have i69 : 4<(Q rows base 69).length := by
    rw [ports69.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  let v : Fin 11 := ⟨(Q rows base 69).getD 4 0,Nat.lt_succ_of_le upper⟩
  have q69 : (Q rows base 69).take 5=[12,14,11,6,v.val] := by
    have result := take_succ_getD (Q rows base 69) 4 i69
    rw [entry] at result
    exact result
  obtain ⟨a,acut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide)
    5 (by decide) hw5 5 (by decide)
  have q70 : (Q rows base 70).take 5=row70 v a := by
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide)
    5 (by decide) hw5 5 (by decide)
  have q71 : (Q rows base 71).take 5=row71 v a b := by
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide)
    5 (by decide) hw5 5 (by decide)
  have q72 : (Q rows base 72).take 5=row72 v a b c := by
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 72 (by decide) (by decide)
    5 (by decide) hw5 4 (by decide)
  have q73 : (Q rows base 73).take 4=row73 v a b c d := by
    simpa only [q72,row73] using out72
  exact ⟨v,a,b,c,d,{
    prior69 := prior
    width_five := hw5
    vval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    selected := fifth_certificate v a b c d }⟩

theorem caps_phase69_fourteen_eleven_six_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 69).take 4=[12,14,11,6])
    (upper : (Q rows base 69).getD 4 0≤10) : False := by
  obtain ⟨v,a,b,c,d,p⟩ :=
    caps_phase69_fourteen_eleven_six_small_profile width rows hc base hb entry upper
  have three : (Q rows base 73).take 3=(row73 v a b c d).take 3 := by
    simpa only [List.take_take] using congrArg (List.take 3) p.q73
  have value : (Q rows base 73).getD 3 0=(row73 v a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) p.q73
  rcases p.selected with ⟨model13,lower13,upper13⟩ | model14 | ⟨model15,values15⟩
  · have entry13 : (Q rows base 73).take 3=[11,12,13] := three.trans model13
    have lower : 4≤(Q rows base 73).getD 3 0 := by rw [value]; exact lower13
    have upper73 : (Q rows base 73).getD 3 0≤14 := by rw [value]; exact upper13
    by_cases six : 6≤(Q rows base 73).getD 3 0
    · exact Terminal73ThirteenSelectedClosed.caps_phase73_thirteen_interval_excluded
        width rows hc base hb entry13 six upper73
    · have ports73 := edge_ports width (base+73) _ _
        (actual_edge width rows hc _ (phase_lt base 73 hb (by decide)))
      have i73 : 3<(Q rows base 73).length := by
        rw [ports73.1]
        exact Nat.lt_of_lt_of_le (by decide : 3<5) p.width_five
      have entry4 : (Q rows base 73).take 4=
          [11,12,13,(Q rows base 73).getD 3 0] := by
        have result := take_succ_getD (Q rows base 73) 3 i73
        rw [entry13] at result
        exact result
      exact Terminal73ThirteenFourFiveClosed.caps_phase73_thirteen_four_five_excluded
        width rows hc base hb _ (by omega) entry4
  · exact Terminal73FourteenClosed.caps_phase73_fourteen_excluded
      width rows hc base hb (three.trans model14)
  · have entry15 : (Q rows base 73).take 3=[11,12,15] := three.trans model15
    have ports := Terminal73FifteenFourthPorts.caps_phase73_fifteen_fourth_ports
      width rows hc base hb entry15
    rw [value] at ports
    simp only [Terminal73FifteenFourthPorts.Ports] at ports
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values15
    omega

theorem caps_phase65_thirteen_seven_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 4=[5,13,7,7]) : False := by
  obtain ⟨r,k,p⟩ :=
    caps_phase65_thirteen_seven_seven_incoming_profile width rows hc base hb entry
  exact caps_phase69_fourteen_eleven_six_small_excluded
    width rows hc base hb p.q69four p.fifth69_upper

#print axioms caps_phase65_thirteen_seven_seven_incoming_profile
#print axioms caps_phase69_fourteen_eleven_six_small_profile
#print axioms caps_phase69_fourteen_eleven_six_small_excluded
#print axioms caps_phase65_thirteen_seven_seven_excluded
end W20ScalarT240.Terminal65ThirteenSevenSevenClosed
