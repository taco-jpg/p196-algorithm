import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal61EightElevenFifteenEightSixNextAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenTwelveActual

namespace W20ScalarT240.Terminal61EightElevenFifteenEightSixNext
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196ThirteenSevenLateEdge
private abbrev take_value := p196ThirteenSevenLateValue
private abbrev take_succ_getD := p196ThirteenSevenLateTakeSucc
private abbrev actual_cut := p196ThirteenSevenLateCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (f h : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteenSevenTwelve.ActualProfile width rows base
  origin : ∃ p : Fin 7, ∃ a b c d : Fin 2,
    Terminal61EightElevenFifteenEightIncoming.ActualProfile width rows base p a b c d
  incoming : ∃ z r t u : Nat, ∃ k62 k63 k64 : Fin 2,
    Terminal61EightElevenFifteenEightIncoming.IncomingProfile
      width rows base z r t u k62 k63 k64
  width_seven : 7≤width
  q64 : (Q rows base 64).take 6=[15,9,3,13,13,2]
  moving64 : ∃ s : Nat, ∃ eta : Fin 2,
    s=(Q rows base 64).getD 6 0 ∧ eta.val=H rows base 64 7 ∧ s≤18 ∧
    (Q rows base 64).take 7=[15,9,3,13,13,2,s] ∧
    (Q rows base 65).take 6=(step 64 [15,9,3,13,13,2,s] eta.val).take 6
  q65 : (Q rows base 65).take 6=[5,13,7,8,6,5]
  q66 : (Q rows base 66).take 6=[11,6,15,16,12,11]
  q67 : (Q rows base 67).take 6=[11,8,12,13,10,5]
  q68 : (Q rows base 68).take 6=[3,18,5,8,1,11]
  q69 : (Q rows base 69).take 5=[12,14,13,9,3]
  cut65_six : H rows base 65 6=1
  fcut : f.val=H rows base 66 6
  cut67_six : H rows base 67 6=0
  hcut : h.val=H rows base 68 6
  image66 : (Q rows base 66).take 6=(step 65 [5,13,7,8,6,5] 1).take 6
  image67 : (Q rows base 67).take 6=(step 66 [11,6,15,16,12,11] f.val).take 6
  image68 : (Q rows base 68).take 6=(step 67 [11,8,12,13,10,5] 0).take 6
  image69 : (Q rows base 69).take 5=(step 68 [3,18,5,8,1,11] h.val).take 5
  cut69_five : H rows base 69 5=0
  cut71_five : H rows base 71 5=0

theorem profile_six_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenTwelve.ActualProfile width rows base)
    (entry65 : (Q rows base 65).take 5=[5,13,7,8,6]) :
    ∃ f h : Fin 2, ActualProfile width rows base f h := by
  have eightOrigin : ∃ p : Fin 7, ∃ A B C D : Fin 2,
      Terminal61EightElevenFifteenEightIncoming.ActualProfile width rows base p A B C D := by
    rcases prior.origins with three | eight
    · obtain ⟨e,f,g,h,old⟩ := three
      have oldFour : (Q rows base 65).take 4=[5,13,7,3] := by
        simpa only [List.take_take] using congrArg (List.take 4) old.q65
      have newFour : (Q rows base 65).take 4=[5,13,7,8] := by
        simpa only [List.take_take] using congrArg (List.take 4) entry65
      have impossible := oldFour.symm.trans newFour
      simp at impossible
    · exact eight
  obtain ⟨p,A,B,C,D,old⟩ := eightOrigin
  have fifth65 : (Q rows base 65).getD 4 0=6 :=
    take_value _ _ 5 4 (by decide) entry65
  have pSix : 3+p.val=6 := old.pval.trans fifth65
  have selected : Terminal61EightElevenFifteenEightIncoming.SixPort p A B C D := by
    rcases old.selected with three | six | eight
    · have value := three.1
      omega
    · exact six
    · have value := eight.1
      omega
  rcases selected with ⟨pValue,aZero,cZero,q66fixed,q67fixed,q68fixed,q69fixed⟩
  have cut65zero : H rows base 65 5=0 := old.acut.symm.trans aZero
  have cut67zero : H rows base 67 5=0 := old.ccut.symm.trans cZero
  have q66five : (Q rows base 66).take 5=[11,6,15,16,12] := old.q66.trans q66fixed
  have q67five : (Q rows base 67).take 5=[11,8,12,13,10] := old.q67.trans q67fixed
  have q68five : (Q rows base 68).take 5=[3,18,5,8,1] := old.q68.trans q68fixed
  have hw6 := old.width_six
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc (base+68) (by omega))
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let y := (Q rows base 65).getD 5 0
  let u := (Q rows base 66).getD 5 0
  let v := (Q rows base 67).getD 5 0
  let w := (Q rows base 68).getD 5 0
  let z := (Q rows base 69).getD 4 0
  have q65six : (Q rows base 65).take 6=[5,13,7,8,6,y] := by
    have extension := take_succ_getD (Q rows base 65) 5 (by rw [ports65.1]; omega)
    rw [entry65] at extension
    exact extension
  have q66six : (Q rows base 66).take 6=[11,6,15,16,12,u] := by
    have extension := take_succ_getD (Q rows base 66) 5 (by rw [ports66.1]; omega)
    rw [q66five] at extension
    exact extension
  have q67six : (Q rows base 67).take 6=[11,8,12,13,10,v] := by
    have extension := take_succ_getD (Q rows base 67) 5 (by rw [ports67.1]; omega)
    rw [q67five] at extension
    exact extension
  have q68six : (Q rows base 68).take 6=[3,18,5,8,1,w] := by
    have extension := take_succ_getD (Q rows base 68) 5 (by rw [ports68.1]; omega)
    rw [q68five] at extension
    exact extension
  have q69five : (Q rows base 69).take 5=[12,14,13,9,z] := by
    have extension := take_succ_getD (Q rows base 69) 4 (by rw [ports69.1]; omega)
    rw [prior.q69] at extension
    exact extension
  have yb : y≤18 := ports65.2.2.1 y (List.mem_of_mem_take (by rw [q65six]; simp))
  have ub : u≤18 := ports66.2.2.1 u (List.mem_of_mem_take (by rw [q66six]; simp))
  have wb : w≤18 := ports68.2.2.1 w (List.mem_of_mem_take (by rw [q68six]; simp))
  obtain ⟨e,ecut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨f,fcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨g,gcut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨h,hcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have q66image : (Q rows base 66).take 6=(step 65 [5,13,7,8,6,y] e.val).take 6 := by
    simpa only [q65six] using out65
  have q67image : (Q rows base 67).take 6=(step 66 [11,6,15,16,12,u] f.val).take 6 := by
    simpa only [q66six] using out66
  have q68image : (Q rows base 68).take 6=(step 67 [11,8,12,13,10,v] g.val).take 6 := by
    simpa only [q67six] using out67
  have q69image : (Q rows base 69).take 5=(step 68 [3,18,5,8,1,w] h.val).take 5 := by
    simpa only [q68six] using out68
  have uImage : u=next66 y e.val :=
    (take_value _ _ 6 5 (by decide) q66image).trans (image66 y e.val)
  have vImage : v=next67 u f.val :=
    (take_value _ _ 6 5 (by decide) q67image).trans
      (image67 u f.val ub (Nat.le_of_lt_succ f.isLt))
  have wImage : w=next68 v g.val :=
    (take_value _ _ 6 5 (by decide) q68image).trans (image68 v g.val)
  have zImage : z=next69 w h.val :=
    (take_value _ _ 5 4 (by decide) q69image).trans
      (image69 w h.val wb (Nat.le_of_lt_succ h.isLt))
  have source65 := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65six e ecut
  change H rows base 65 5=(y+e.val)/10 at source65
  have sourceZero : (y+e.val)/10=0 := source65.symm.trans cut65zero
  have source67 := actual_cut width rows hc (base+67) (by omega) 5 hw6 _ q67six g gcut
  change H rows base 67 5=(v+g.val)/10 at source67
  have middleZero : (v+g.val)/10=0 := source67.symm.trans cut67zero
  have zChoice : z=0 ∨ z=3 := by
    rcases prior.fifth69_port with zero | three
    · exact Or.inl zero.1
    · exact Or.inr three.1
  have selectedNext := next_six_port y e.val f.val g.val h.val u v w z
    yb (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ f.isLt)
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt) ub wb
    sourceZero middleZero uImage vImage wImage zImage zChoice
  have yChoice : y=1 ∨ y=5 := by
    rcases selectedNext.1 with one | five
    · exact Or.inl one.1
    · exact Or.inr five.1
  have hw7 : 7≤width := by
    by_cases enough : 7≤width
    · exact enough
    · have fixed : width=6 := by omega
      have tail := caps_scalar_tail width rows hc (base+65) (by omega)
      rw [fixed] at tail
      change y=scalar (base+65) at tail
      rcases hb with rfl | rfl | rfl
      · change y=4 at tail
        omega
      · change y=16 at tail
        omega
      · change y=10 at tail
        omega
  obtain ⟨z62,r62,t63,u64,k62,k63,k64,incoming⟩ := old.incoming
  have value65 : (Q rows base 65).getD 4 0=
      ((step 64 [15,9,3,13,13,u64] k64.val).take 5).getD 4 0 :=
    take_value _ _ 5 4 (by decide) incoming.image65
  have uTwo : u64=2 := by
    rw [fifth65] at value65
    exact moving64_six_preimage u64 k64.val incoming.source64_upper
      (Nat.le_of_lt_succ k64.isLt) value65.symm
  have q64six : (Q rows base 64).take 6=[15,9,3,13,13,2] := by
    simpa only [uTwo] using incoming.q64
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc (base+64) (by omega))
  let s64 := (Q rows base 64).getD 6 0
  have q64seven : (Q rows base 64).take 7=[15,9,3,13,13,2,s64] := by
    have extension := take_succ_getD (Q rows base 64) 6 (by rw [ports64.1]; omega)
    rw [q64six] at extension
    exact extension
  have sb : s64≤18 := ports64.2.2.1 s64
    (List.mem_of_mem_take (by rw [q64seven]; simp))
  obtain ⟨eta,etaCut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have image65wide : (Q rows base 65).take 6=
      (step 64 [15,9,3,13,13,2,s64] eta.val).take 6 := by
    simpa only [q64seven] using out64
  have yImage : y=((step 64 [15,9,3,13,13,2,s64] eta.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image65wide
  have yLower : 2≤y := by
    rw [yImage]
    exact moving64_two_lower s64 eta.val sb (Nat.le_of_lt_succ eta.isLt)
  have selectedFive : y=5 ∧ e.val=1 ∧ u=11 := by
    rcases selectedNext.1 with one | five
    · omega
    · exact five
  have yFive := selectedFive.1
  have eOne := selectedFive.2.1
  have uEleven := selectedFive.2.2
  have gZero := selectedNext.2.1
  have vFive := selectedNext.2.2.1
  have wEleven := selectedNext.2.2.2.1
  have zThree := selectedNext.2.2.2.2
  have q65final : (Q rows base 65).take 6=[5,13,7,8,6,5] := by
    simpa only [yFive] using q65six
  have q66final : (Q rows base 66).take 6=[11,6,15,16,12,11] := by
    simpa only [uEleven] using q66six
  have q67final : (Q rows base 67).take 6=[11,8,12,13,10,5] := by
    simpa only [vFive] using q67six
  have q68final : (Q rows base 68).take 6=[3,18,5,8,1,11] := by
    simpa only [wEleven] using q68six
  have q69final : (Q rows base 69).take 5=[12,14,13,9,3] := by
    simpa only [zThree] using q69five
  have cut69zero : H rows base 69 5=0 := by
    rcases prior.fifth69_port with zero | three
    · omega
    · exact three.2.1
  have cut71zero : H rows base 71 5=0 := by
    rcases prior.fifth69_port with zero | three
    · omega
    · exact three.2.2
  have out65final : (Q rows base 66).take 6=(step 65 [5,13,7,8,6,5] 1).take 6 := by
    simpa only [yFive,eOne] using q66image
  have out66final : (Q rows base 67).take 6=(step 66 [11,6,15,16,12,11] f.val).take 6 := by
    simpa only [uEleven] using q67image
  have out67final : (Q rows base 68).take 6=(step 67 [11,8,12,13,10,5] 0).take 6 := by
    simpa only [vFive,gZero] using q68image
  have out68final : (Q rows base 69).take 5=(step 68 [3,18,5,8,1,11] h.val).take 5 := by
    simpa only [wEleven] using q69image
  exact ⟨f,h,{
    prior := prior
    origin := ⟨p,A,B,C,D,old⟩
    incoming := ⟨z62,r62,t63,u64,k62,k63,k64,incoming⟩
    width_seven := hw7
    q64 := q64six
    moving64 := ⟨s64,eta,rfl,etaCut,sb,q64seven,image65wide⟩
    q65 := q65final
    q66 := q66final
    q67 := q67final
    q68 := q68final
    q69 := q69final
    cut65_six := ecut.symm.trans eOne
    fcut := fcut
    cut67_six := gcut.symm.trans gZero
    hcut := hcut
    image66 := out65final
    image67 := out66final
    image68 := out67final
    image69 := out68final
    cut69_five := cut69zero
    cut71_five := cut71zero }⟩

theorem caps_phase57_thirteen_eleven_eight_six_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 5=[5,13,7,8,6]) :
    ∃ f h : Fin 2, ActualProfile width rows base f h := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 5 2 (by decide) entry65
  have prior :=
    Terminal61EightElevenFifteenSevenTwelve.caps_phase57_thirteen_eleven_seven_twelve_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_six_next width rows hc base hb prior entry65

#print axioms profile_six_next
#print axioms caps_phase57_thirteen_eleven_eight_six_next_profile
end W20ScalarT240.Terminal61EightElevenFifteenEightSixNext
