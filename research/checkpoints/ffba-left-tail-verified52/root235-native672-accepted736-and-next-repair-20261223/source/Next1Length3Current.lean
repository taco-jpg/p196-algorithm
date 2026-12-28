import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFortyFiveSevenOneTerminalPairs

/-! The same phase42 terminal4 word excludes a two-cell phase43 suffix
inside the reviewed next1 ten arm. Every source/carry witness is retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFortyFiveSevenOneLength

private theorem terminal_four_two_sources
    (h y : Nat) (hh : h≤18) (hy : y≤1)
    (he : 2+(h+y)/10+h%10=4) :
    h=2 ∨ h=11 := by
  by_cases hlo : h<10
  · have hm : h%10=h := Nat.mod_eq_of_lt hlo
    rw [hm] at he
    have hsmall : h≤2 := by omega
    have hd : (h+y)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at he
    exact Or.inl (by omega)
  · have hd : (h+y)/10=1 := by omega
    have hm : h%10=h-10 := by omega
    rw [hd,hm] at he
    exact Or.inr (by omega)

private theorem source_terminal_ten_fifteen
    (c d : Nat) (hc : c≤18) (hd : d≤18)
    (hout : (d+c/10)/10=1)
    (hlast : (d+c/10)%10+(d+1)%10=2 ∨
      (d+c/10)%10+(d+1)%10=11) :
    (d=10 ∧ 10≤c) ∨ (d=15 ∧ c≤9) := by
  have hx : c/10≤1 := by omega
  by_cases hsmall : d<10
  · have hd9 : d=9 := by omega
    have hx1 : c/10=1 := by omega
    simp only [hd9,hx1,Nat.reduceAdd,Nat.reduceMod] at hlast
    omega
  · have hd10 : 10≤d := by omega
    have hm0 : (d+c/10)%10=d+c/10-10 := by omega
    have hm1 : (d+1)%10=d+1-10 := by omega
    rw [hm0,hm1] at hlast
    rcases hlast with h2 | h11
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

private theorem one_port_pair_projection
    (b a m : Nat) (h : SevenOneTailPairRows b a 1 m) :
    (a=4 ∧ (b=0 ∨ b=6 ∨ b=7 ∨ b=8)) ∨
    (a=8 ∧ (b=10 ∨ b=16 ∨ b=17 ∨ b=18)) := by
  unfold SevenOneTailPairRows EightInputTerminalRows at h
  omega

private theorem two_cell_factor_no_rows
    (g h r b a m : Nat) (hg : g≤18)
    (hodd : ∃ z : Nat, g=2*z+1)
    (hshape : (h=2 ∧ r=1) ∨ (h=11 ∧ r=0) ∨
      (h=11 ∧ r=1 ∧ g=9))
    (hb : b=(g+1)%10+7+r+(g+h/10)/10)
    (ha : a=(h+(g+1)/10)%10+(g+h/10)%10)
    (hrows : SevenOneTailPairRows b a 1 m) : False := by
  have hbad := one_port_pair_projection b a m hrows
  obtain ⟨z,hodd⟩ := hodd
  rcases hshape with ⟨hh2,hr1⟩ | ⟨hh11,hr0⟩ | ⟨hh11,hr1,hg9⟩
  · by_cases hlo : g<9
    · have hdu : (g+1)/10=0 := Nat.div_eq_of_lt (by omega)
      have hdv : g/10=0 := Nat.div_eq_of_lt (by omega)
      have hm0 : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hm1 : g%10=g := Nat.mod_eq_of_lt (by omega)
      simp only [hh2,hr1,Nat.reduceDiv,Nat.add_zero,hdu,hdv,hm0,hm1,
        Nat.reduceAdd,Nat.reduceMod] at hb ha
      omega
    · by_cases h9 : g=9
      · simp only [hh2,hr1,h9,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb ha
        omega
      · have hhi : 10≤g := by omega
        have hdu : (g+1)/10=1 := by omega
        have hdv : g/10=1 := by omega
        have hm0 : (g+1)%10=g+1-10 := by omega
        have hm1 : g%10=g-10 := by omega
        simp only [hh2,hr1,Nat.reduceDiv,Nat.add_zero,hdu,hdv,hm0,hm1,
          Nat.reduceAdd,Nat.reduceMod] at hb ha
        omega
  · by_cases hlo : g<9
    · have hdu : (g+1)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm0 : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      simp only [hh11,hr0,Nat.reduceDiv,Nat.add_zero,hdu,hm0,
        Nat.reduceAdd,Nat.reduceMod] at hb ha
      omega
    · by_cases h9 : g=9
      · simp only [hh11,hr0,h9,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb ha
        omega
      · have hhi : 10≤g := by omega
        have hdu : (g+1)/10=1 := by omega
        have hm0 : (g+1)%10=g+1-10 := by omega
        simp only [hh11,hr0,Nat.reduceDiv,Nat.add_zero,hdu,hm0,
          Nat.reduceAdd,Nat.reduceMod] at hb ha
        omega
  · simp only [hh11,hr1,hg9,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb ha
    omega

private theorem aligned_two_cell_shape
    (c d g h r : Nat) (hc : c≤18) (hd : d≤18)
    (hout : (d+c/10)/10=1)
    (hgdef : g=c%10+(c+(d+1)/10)%10)
    (hhdef : h=(d+c/10)%10+(d+1)%10)
    (hrdef : r=(c+(d+1)/10)/10)
    (hlast : h=2 ∨ h=11) :
    (∃ z : Nat, g=2*z+1) ∧
      ((h=2 ∧ r=1) ∨ (h=11 ∧ r=0) ∨
        (h=11 ∧ r=1 ∧ g=9)) := by
  have hsource := source_terminal_ten_fifteen c d hc hd hout
    (by simpa only [hhdef] using hlast)
  rcases hsource with ⟨hd10,hc10⟩ | ⟨hd15,hc9⟩
  · have hcd : c/10=1 := by omega
    have hcm : c%10=c-10 := by omega
    have hc1d : (c+1)/10=1 := by omega
    have hc1m : (c+1)%10=c+1-10 := by omega
    simp only [hd10,hcd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hcm,hc1d,hc1m] at hgdef hhdef hrdef
    refine ⟨⟨c-10,by omega⟩,Or.inl ⟨hhdef,hrdef⟩⟩
  · have hcd : c/10=0 := Nat.div_eq_of_lt (by omega)
    have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
    simp only [hd15,hcd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,hcm] at hgdef hhdef hrdef
    by_cases hcEq : c=9
    · simp only [hcEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hgdef hrdef
      exact ⟨⟨4,by omega⟩,Or.inr (Or.inr ⟨hhdef,hrdef,hgdef⟩)⟩
    · have hc1d : (c+1)/10=0 := Nat.div_eq_of_lt (by omega)
      have hc1m : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
      rw [hc1m] at hgdef
      rw [hc1d] at hrdef
      exact ⟨⟨c,by omega⟩,Or.inr (Or.inl ⟨hhdef,hrdef⟩)⟩

/-- The complete three-cell padded word includes its actual terminal4.
The two reverse carries are calculated from this same two-cell source. -/
private theorem two_cell_phase42_incompatible
    (c d b a m : Nat) (hc : c≤18) (hd : d≤18)
    (hcf : exitCarry [c,d] 0=1)
    (hmap : sevenOnePhase42Residual (aligned [c,d] 0 1)
      (exitCarry [c,d].reverse 1)=[b,a]++[4])
    (hrows : SevenOneTailPairRows b a 1 m) : False := by
  let g := c%10+(c+(d+1)/10)%10
  let h := (d+c/10)%10+(d+1)%10
  let r := (c+(d+1)/10)/10
  have hg : g≤18 := by
    exact Nat.add_le_add
      (Nat.le_of_lt_succ (Nat.mod_lt c (by decide : 0<10)))
      (Nat.le_of_lt_succ (Nat.mod_lt (c+(d+1)/10) (by decide : 0<10)))
  have hh : h≤18 := by
    exact Nat.add_le_add
      (Nat.le_of_lt_succ (Nat.mod_lt (d+c/10) (by decide : 0<10)))
      (Nat.le_of_lt_succ (Nat.mod_lt (d+1) (by decide : 0<10)))
  have hH : aligned [c,d] 0 1=[g,h] := by rfl
  have hr : exitCarry [c,d].reverse 1=r := by rfl
  have hcf0 : (d+c/10)/10=1 := by
    simpa only [exitCarry,Nat.add_zero] using hcf
  rw [hH,hr] at hmap
  change
    [(g+1)%10+(7+r+(g+h/10)/10),
      (h+(g+1)/10)%10+(g+h/10)%10,
      2+(h+(g+1)/10)/10+h%10]=[b,a,4] at hmap
  have hb : b=(g+1)%10+7+r+(g+h/10)/10 := by
    have he := (List.cons.inj hmap).1
    simpa only [Nat.add_assoc] using he.symm
  have ha : a=(h+(g+1)/10)%10+(g+h/10)%10 :=
    (List.cons.inj (List.cons.inj hmap).2).1.symm
  have ht : 2+(h+(g+1)/10)/10+h%10=4 :=
    (List.cons.inj (List.cons.inj (List.cons.inj hmap).2).2).1
  have hy : (g+1)/10≤1 := by omega
  have hlast : h=2 ∨ h=11 :=
    terminal_four_two_sources h ((g+1)/10) hh hy ht
  obtain ⟨hodd,hshape⟩ :=
    aligned_two_cell_shape c d g h r hc hd hcf0 rfl rfl rfl hlast
  exact two_cell_factor_no_rows g h r b a m hg hodd hshape hb ha hrows

/-- The complete phase42 pad and the actual one-port terminal-pair rows
exclude length two. No upper bound on an arbitrary residual is assumed. -/
theorem seven_one_phase42_terminal_pairs_length
    (C H R A : List Nat) (r b a m : Nat)
    (hC : bounded C) (hcf : exitCarry C 0=1)
    (hr : r=exitCarry C.reverse 1)
    (hH : H=aligned C 0 1) (hHlen : H.length=C.length)
    (hmap : sevenOnePhase42Residual H r=R++[4])
    (hRlen : R.length=H.length)
    (hRpair : R=A++[b,a])
    (hrows : SevenOneTailPairRows b a (exitCarry A 1) m) :
    3≤R.length := by
  apply Decidable.byContradiction
  intro hshort
  have hAnil : A=[] := by
    cases A with
    | nil => rfl
    | cons v V =>
      have hthree : 3≤R.length := by
        rw [hRpair,List.length_append]
        simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (Nat.le_add_left 3 V.length)
      exact False.elim (hshort hthree)
  have hRtwo : R=[b,a] := by simpa only [hAnil,List.nil_append] using hRpair
  have hCtwo : C.length=2 := by
    have he := hHlen.symm.trans hRlen.symm
    simpa only [hRtwo,List.length_cons,List.length_nil,Nat.reduceAdd] using he
  obtain ⟨c,d,hCword⟩ : ∃ c d : Nat, C=[c,d] := by
    cases C with
    | nil => exact False.elim ((by decide : (0:Nat)≠2) hCtwo)
    | cons c U =>
      cases U with
      | nil => exact False.elim ((by decide : (1:Nat)≠2) hCtwo)
      | cons d V =>
        have hV0 : V.length=0 := Nat.succ.inj (Nat.succ.inj hCtwo)
        have hVnil : V=[] := List.length_eq_zero.mp hV0
        exact ⟨c,d,by rw [hVnil]⟩
  have hc : c≤18 := by
    apply hC c
    rw [hCword]
    exact List.mem_cons_self
  have hd : d≤18 := by
    apply hC d
    rw [hCword]
    exact List.mem_cons_of_mem c List.mem_cons_self
  have hcf0 : exitCarry [c,d] 0=1 := by simpa only [hCword] using hcf
  have hmap0 : sevenOnePhase42Residual (aligned [c,d] 0 1)
      (exitCarry [c,d].reverse 1)=[b,a]++[4] := by
    simpa only [hH,hr,hCword,hRtwo] using hmap
  have hrows0 : SevenOneTailPairRows b a 1 m := by
    simpa only [hAnil,exitCarry] using hrows
  exact two_cell_phase42_incompatible c d b a m hc hd hcf0 hmap0 hrows0

abbrev SevenOnePhase42LengthTrace (Q : Nat → List Nat) : Prop :=
  ∃ (C H R T S A : List Nat) (r q z w b a : Nat),
    bounded C ∧ bounded H ∧ bounded R ∧ bounded T ∧ bounded S ∧ bounded A ∧
    exitCarry C 0=1 ∧ r=exitCarry C.reverse 1 ∧ r≤1 ∧
    H=aligned C 0 1 ∧ H.length=C.length ∧
    Q 42=1::15::12::17::6::(17+r)::H ∧
    Q 43=6::7::9::11::14::(14+r)::R ∧
    exitCarry R 1=0 ∧ sevenOnePhase42Residual H r=R++[4] ∧
    R.length=H.length ∧ q=exitCarry R.reverse 0 ∧
    z=exitCarry T.reverse 0 ∧ T=aligned R 1 0 ∧
    Q 44=12::15::9::3::10::(9+2*r+q)::T ∧
    Q 45=8::9::5::13::4::w::S ∧
    paddedScan T 1 0 ((9+2*r+q+z)%10) 8=S++[16] ∧
    R=A++[b,a] ∧
    SevenOneTailPairRows b a (exitCarry A 1) (S.getLastD 0) ∧
    3≤C.length ∧ 3≤H.length ∧ 3≤R.length

/-- Both complete actual words identify the terminal-pair witnesses with
the original phase42 source. The full two parent traces remain first. -/
theorem seven_one_actual_phase42_length
    (Q : Nat → List Nat) (W : List Nat)
    (hCurrent : SevenOneFortyFiveFollowingBounds Q W)
    (hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10)
    (hPairs : SevenOneFortyThreeTerminalPairs Q) :
    SevenOneFortyFiveFollowingBounds Q W ∧
      SevenOneFortyThreeTerminalPairs Q ∧ SevenOnePhase42LengthTrace Q := by
  have hSaved := hCurrent
  have hPairsSaved := hPairs
  obtain ⟨C,H,R,T,S,r,q,z,w,hC,hCne,hCf,hrdef,hr,hHdef,hH,hHne,hHlen,
    h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,hqdef,hq,hTdef,hT,hTne,
    hTlen,h44word,hzdef,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,
    hwUpper,hCellRows,h45six⟩ := hCurrent.2 hTen
  obtain ⟨R',T',S',A,b,a,r',q',z',w',hR',hT',hS',hA,hr',hq',hz',hw',
    hRf',hTdef',hRpair',h43word',h44word',h45word',hTail',hRows',hRtwo'⟩ :=
    hPairs
  have hJoinR := congrArg (fun L : List Nat => L.drop 6)
    (h43word.symm.trans h43word')
  change R=R' at hJoinR
  have hJoinS := congrArg (fun L : List Nat => L.drop 6)
    (h45word.symm.trans h45word')
  change S=S' at hJoinS
  have hRpair : R=A++[b,a] := hJoinR.trans hRpair'
  have hRows : SevenOneTailPairRows b a (exitCarry A 1) (S.getLastD 0) := by
    simpa only [hJoinS] using hRows'
  have hRthree : 3≤R.length :=
    seven_one_phase42_terminal_pairs_length C H R A r b a (S.getLastD 0)
      hC hCf hrdef hHdef hHlen h42Residual hRlen hRpair hRows
  have hHthree : 3≤H.length := by simpa only [hRlen] using hRthree
  have hCthree : 3≤C.length := by simpa only [hHlen] using hHthree
  exact ⟨hSaved,hPairsSaved,C,H,R,T,S,A,r,q,z,w,b,a,hC,hH,hR,hT,hS,hA,
    hCf,hrdef,hr,hHdef,hHlen,h42word,h43word,hRf,h42Residual,hRlen,hqdef,
    hzdef,hTdef,h44word,h45word,hTail,hRpair,hRows,hCthree,hHthree,hRthree⟩

theorem seven_one_actual_phase43_length_nine
    (Q : Nat → List Nat) (hLength : SevenOnePhase42LengthTrace Q) :
    9≤(Q 43).length := by
  obtain ⟨C,H,R,T,S,A,r,q,z,w,b,a,hC,hH,hR,hT,hS,hA,hCf,hrdef,hr,
    hHdef,hHlen,h42word,h43word,hRf,h42Residual,hRlen,hqdef,hzdef,hTdef,
    h44word,h45word,hTail,hRpair,hRows,hCthree,hHthree,hRthree⟩ := hLength
  rw [h43word]
  simpa only [List.length_cons] using
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ hRthree)))))

/-- The entire reviewed terminal-pair physical return is retained,
including both terminal pads and all phase45/49 coupled words.
The existing ten-arm condition supplies every new witness internally. -/
theorem returning_phase39_seven_one_phase42_length
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length) := by
  have hKeep := returning_phase39_seven_one_terminal_pairs Q h W hPrefix
  refine ⟨hKeep,?_⟩
  intro hTen
  have hLength := (seven_one_actual_phase42_length Q W hKeep.1.1.1.1 hTen
    (hKeep.2 hTen).1).2.2
  exact ⟨hLength,seven_one_actual_phase43_length_nine Q hLength⟩

#print axioms seven_one_phase42_terminal_pairs_length
#print axioms seven_one_actual_phase42_length
#print axioms seven_one_actual_phase43_length_nine
#print axioms returning_phase39_seven_one_phase42_length

end PhaseFortyThreeFortyFiveSevenOneLength
end UniformCapLeftTailDynamics
