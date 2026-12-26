import P196.UniformCapGluing.RightPhaseThirtyNineLateThirdBounds

/-!
SOURCE ONLY, UNCOMPILED.
This additive continuation follows the fourth physical coefficient through
the original phase31--36 edges on C9/fourth18/zero33. It uses the corrected
two-range phase37 bound and retains all surviving fourth-column cases.
The copied projection/list support has zero additional mathematical credit.
Each suffix exit uses its actual row, drop and inlet; widths are independent.
-/
namespace N76RightPhaseThirtyNineFourthTrace
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseThirtyNineEighteenToThirtySix
open N76RightPhaseThirtyNineLateThirdBounds
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem high_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+k)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+k)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) k=coeff Z 2 := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

private theorem low_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+k)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue b c (exitCarry [u,u,a] l) k=
      (coeff Z 1,coeff Z 2) := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length=0+3 from rfl))
    bound he
  rw [reverse_exit] at h0
  exact ⟨h0,h1⟩

/-- Scalar consequences of the actual fourth-cell equations. The tail
bits in this lemma are subsequently instantiated by original suffix exits. -/
private theorem fourth_strip
    (d31 d32 d33 d34 d35 d36 d37 e31 e32 e33 e34 e35 e36 : Nat)
    (bd31 : d31≤18) (bd32 : d32≤18)
    (be31 : e31≤1) (be32 : e32≤1) (be33 : e33≤1)
    (be34 : e34≤1) (be35 : e35≤1) (be36 : e36≤1)
    (one31 : (d31+e31)/10=1)
    (zero33 : (d33+e33)/10=0)
    (step31 : d31%10+(d31+e31)%10=d32)
    (step32 : (d32+1)%10+(18+(d32+e32)/10)%10=d33)
    (step33 : (d33+1)%10+(d33+e33)%10=d34)
    (step34 : d34%10+(5+(d34+e34)/10)%10=d35)
    (step35 : (d35+1)%10+(d35+e35)%10=d36)
    (step36 : d36%10+(d36+e36)/10=d37)
    (late37 : (2≤d37 ∧ d37≤4) ∨ (6≤d37 ∧ d37≤9)) :
    (d31=9 ∨ d31=10 ∨ d31=14) ∧
    (d32=0 ∨ d32=9) ∧ (d33=8 ∨ d33=9) ∧
    (d34=9 ∨ d34=17 ∨ d34=18) ∧
    (d35=13 ∨ d35=14 ∨ d35=15) ∧
    (d36=7 ∨ d36=8 ∨ d36=9 ∨ d36=11 ∨ d36=12) ∧
    (d37=2 ∨ d37=3 ∨ d37=7 ∨ d37=8 ∨ d37=9) := by
  have cases32 : d32=0 ∨ d32=9 := by
    clear step31 step33 step34 step35 step36 late37 one31
    omega
  have cases31 : d31=9 ∨ d31=10 ∨ d31=14 := by
    clear step32 step33 step34 step35 step36 late37 zero33
    omega
  have cases33 : d33=8 ∨ d33=9 := by
    clear step31 step33 step34 step35 step36 late37 one31
    omega
  have cases34 : d34=9 ∨ d34=17 ∨ d34=18 := by
    clear step31 step32 step34 step35 step36 late37 one31
    omega
  have cases35 : d35=13 ∨ d35=14 ∨ d35=15 := by
    clear step31 step32 step33 step35 step36 late37 one31 zero33
    omega
  have interval36 : 7≤d36 ∧ d36≤12 := by
    clear step31 step32 step33 step34 step36 late37 one31 zero33
    omega
  have cases36 : d36=7 ∨ d36=8 ∨ d36=9 ∨ d36=11 ∨ d36=12 := by
    clear step31 step32 step33 step34 step35 one31 zero33
    omega
  have cases37 : d37=2 ∨ d37=3 ∨ d37=7 ∨ d37=8 ∨ d37=9 := by
    clear step31 step32 step33 step34 step35 one31 zero33
    omega
  exact ⟨cases31,cases32,cases33,cases34,cases35,cases36,cases37⟩

/-- Original C9/fourth18/zero33 has only five fourth coefficients at37.
The entire preceding fourth strip is retained, so the result can be used
without replacing any actual carry by an unrelated free boundary port. -/
theorem right228_phase30_prefix26918_zero33_fourth_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) (d30eighteen : coeff (R 30) 3=18)
    (zero33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=0) :
    (coeff (R 31) 3=9 ∨ coeff (R 31) 3=10 ∨ coeff (R 31) 3=14) ∧
    (coeff (R 32) 3=0 ∨ coeff (R 32) 3=9) ∧
    (coeff (R 33) 3=8 ∨ coeff (R 33) 3=9) ∧
    (coeff (R 34) 3=9 ∨ coeff (R 34) 3=17 ∨ coeff (R 34) 3=18) ∧
    (coeff (R 35) 3=13 ∨ coeff (R 35) 3=14 ∨ coeff (R 35) 3=15) ∧
    (coeff (R 36) 3=7 ∨ coeff (R 36) 3=8 ∨ coeff (R 36) 3=9 ∨
      coeff (R 36) 3=11 ∨ coeff (R 36) 3=12) ∧
    (coeff (R 37) 3=2 ∨ coeff (R 37) 3=3 ∨ coeff (R 37) 3=7 ∨
      coeff (R 37) 3=8 ∨ coeff (R 37) 3=9) := by
  let C := fun p : Nat => coeff (R p) 2
  let D := fun p : Nat => coeff (R p) 3
  let S := fun p : Nat => (R p).drop 4
  let K := fun p : Nat => exitCarry ((R p).drop 3).reverse (tableFrame p).highIn
  let E := fun p : Nat => exitCarry (S p).reverse (tableFrame p).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length := Nat.le_trans (by decide) (hw p)
  have row3 (p : Nat) (hp : p<228) :
      R p=coeff (R p) 0::coeff (R p) 1::C p::(R p).drop 3 :=
    split_three (R p) (hw3 ⟨p,hp⟩)
  have row4 (p : Nat) (hp : p<228) :
      R p=coeff (R p) 0::coeff (R p) 1::C p::D p::S p :=
    split_four (R p) (hw ⟨p,hp⟩)
  have dbound (p : Nat) (hp : p<228) : D p≤18 :=
    (h p hp).1 (D p) (by rw [row4 p hp]; simp)
  have exit_relation (p : Nat) (hp : p<228) : K p=(D p+E p)/10 := by
    have suffix : (R p).drop 3=D p::S p := by
      rw [row4 p hp]
      rfl
    change exitCarry ((R p).drop 3).reverse (tableFrame p).highIn=(D p+E p)/10
    rw [suffix,reverse_exit]
  have zlen (p : Nat) (hp : p<228) (v : Nat) :
      5<([v,v]++R p).length := by
    have hp4 : 4≤(R p).length := hw ⟨p,hp⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  obtain ⟨_one30,one31,a31,b31,a32,alternatives⟩ :=
    N76RightPhaseThirtyThirdNine.right228_phase30_prefix269_actual_fourth_cases
      R h hw a30 b30 c30nine
  clear _one30
  have chosen : C 31=8 ∧ coeff (R 32) 1=12 ∧ C 32=18 := by
    rcases alternatives with ⟨bad,_e30,_c31,_b32,_c32⟩ | ⟨_d30,c31,b32,c32⟩
    · omega
    · exact ⟨c31,b32,c32⟩
  obtain ⟨c31,b32,c32⟩ := chosen
  obtain ⟨c33,raw34,raw35,a36,b36,_bound36,cases36⟩ :=
    right228_phase30_prefix269_fourth18_to_phase36
      R h hw a30 b30 c30nine d30eighteen
  clear _bound36
  have c34 : C 34=5 := by simpa only [zero33,Nat.add_zero] using raw34
  have c35 : C 35=9 := by simpa only [zero33,Nat.add_zero] using raw35
  have c36 : C 36=0 := by
    rcases cases36 with ⟨_z33,_one35,c36⟩ | ⟨bad,_formula⟩
    · exact c36
    · omega
  have k32bound : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have k34bound : K 34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have k33zero : K 33=0 := zero33

  have r32 := row3 32 (by decide)
  rw [a32,b32,c32] at r32
  have edge32three := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32three
  rw [r32] at edge32three
  have out33 := high_three (tableFrame 32) 8 17 12 18 0 8 16
    ((R 32).drop 3) (R 33) rfl rfl (hw3 (33 : Fin 228)) edge32three
  change highPairValue 8 17 0 ((12+(18+K 32)/10)/10)=coeff (R 33) 0 ∧
    highPairValue 17 12 0 ((18+K 32)/10)=coeff (R 33) 1 ∧
    highPairValue 12 18 1 (K 32)=C 33 at out33
  have quotient32 : (18+K 32)/10=1 := by omega
  have a33 : coeff (R 33) 0=16 := by
    simpa only [highPairValue,quotient32,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out33.1.symm
  have b33 : coeff (R 33) 1=11 := by
    simpa only [highPairValue,quotient32,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out33.2.1.symm
  clear out33 edge32three r32

  have r33 := row3 33 (by decide)
  rw [a33,b33,c33] at r33
  have edge33three := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33three
  rw [r33] at edge33three
  have out34 := low_three (tableFrame 33) 16 16 11 12 1 7 14
    ((R 33).drop 3) (R 34) rfl rfl (hw3 (34 : Fin 228)) edge33three
  change lowJointValue 16 11 1 ((12+K 33)/10)=
      (coeff (R 34) 0,coeff (R 34) 1) ∧
    lowJointValue 11 12 1 (K 33)=(coeff (R 34) 1,C 34) at out34
  have a34 : coeff (R 34) 0=14 := by
    have ha := congrArg Prod.fst out34.1
    simpa only [k33zero,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.fst,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using ha.symm
  have b34 : coeff (R 34) 1=4 := by
    have hb := congrArg Prod.snd out34.1
    simpa only [k33zero,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.snd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hb.symm
  clear out34 edge33three r33

  have r34 := row3 34 (by decide)
  rw [a34,b34,c34] at r34
  have edge34three := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34three
  rw [r34] at edge34three
  have out35 := high_three (tableFrame 34) 14 14 4 5 1 5 10
    ((R 34).drop 3) (R 35) rfl rfl (hw3 (35 : Fin 228)) edge34three
  change highPairValue 14 14 1 ((4+(5+K 34)/10)/10)=coeff (R 35) 0 ∧
    highPairValue 14 4 1 ((5+K 34)/10)=coeff (R 35) 1 ∧
    highPairValue 4 5 1 (K 34)=C 35 at out35
  have quotient34 : (5+K 34)/10=0 := by omega
  have a35 : coeff (R 35) 0=10 := by
    simpa only [highPairValue,quotient34,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out35.1.symm
  have b35 : coeff (R 35) 1=9 := by
    simpa only [highPairValue,quotient34,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out35.2.1.symm
  clear out35 edge34three r34

  have r31four := row4 31 (by decide)
  rw [a31,b31,c31] at r31four
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [r31four] at edge31
  have fourth32 := actual_low_value (tableFrame 31) [4,4,8,16] (S 31)
    ([8,8]++R 32) 8 (D 31) 0 4 8 4 rfl rfl (zlen 32 (by decide) 8) edge31
  have step31 := congrArg Prod.snd fourth32
  change D 31%10+(D 31+E 31)%10=D 32 at step31
  clear fourth32 edge31 r31four

  have r32four := row4 32 (by decide)
  rw [a32,b32,c32] at r32four
  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [r32four] at edge32
  have step32 := actual_high_value (tableFrame 32) [8,8,17,12] (S 32)
    ([16,16]++R 33) 18 (D 32) 0 8 16 5 rfl rfl (zlen 33 (by decide) 16) edge32
  change (D 32+1)%10+(18+(D 32+E 32)/10)%10=D 33 at step32
  clear edge32 r32four

  have r33four := row4 33 (by decide)
  rw [a33,b33,c33] at r33four
  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [r33four] at edge33
  have fourth34 := actual_low_value (tableFrame 33) [16,16,16,11] (S 33)
    ([14,14]++R 34) 12 (D 33) 1 7 14 4 rfl rfl (zlen 34 (by decide) 14) edge33
  have step33 := congrArg Prod.snd fourth34
  change (D 33+1)%10+(D 33+E 33)%10=D 34 at step33
  clear fourth34 edge33 r33four

  have r34four := row4 34 (by decide)
  rw [a34,b34,c34] at r34four
  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [r34four] at edge34
  have step34 := actual_high_value (tableFrame 34) [14,14,14,4] (S 34)
    ([10,10]++R 35) 5 (D 34) 1 5 10 5 rfl rfl (zlen 35 (by decide) 10) edge34
  change D 34%10+(5+(D 34+E 34)/10)%10=D 35 at step34
  clear edge34 r34four

  have r35four := row4 35 (by decide)
  rw [a35,b35,c35] at r35four
  have edge35 := h 35 (by decide)
  change Accept (rightFrame (tableFrame 35) 1 1 2)
    ([10,10]++R 35) ([2,2]++R 36) at edge35
  rw [r35four] at edge35
  have fourth36 := actual_low_value (tableFrame 35) [10,10,10,9] (S 35)
    ([2,2]++R 36) 9 (D 35) 1 1 2 4 rfl rfl (zlen 36 (by decide) 2) edge35
  have step35 := congrArg Prod.snd fourth36
  change (D 35+1)%10+(D 35+E 35)%10=D 36 at step35
  clear fourth36 edge35 r35four

  have r36four := row4 36 (by decide)
  rw [a36,b36,c36] at r36four
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [r36four] at edge36
  have step36 := actual_high_value (tableFrame 36) [2,2,2,0] (S 36)
    ([4,4]++R 37) 0 (D 36) 0 2 4 5 rfl rfl (zlen 37 (by decide) 4) edge36
  have e36bound : E 36≤1 := actual_suffix_bound R h (36 : Fin 228) 4
  have lastquotient : (D 36+E 36)/10≤1 := by
    have bd := dbound 36 (by decide)
    omega
  change D 36%10+(0+(D 36+E 36)/10)%10=D 37 at step36
  have step36plain : D 36%10+(D 36+E 36)/10=D 37 := by
    have hq : (D 36+E 36)/10<10 := by omega
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hq] using step36
  clear edge36 r36four step36

  have one31plain : (D 31+E 31)/10=1 := by
    rw [←exit_relation 31 (by decide)]
    exact one31
  have zero33plain : (D 33+E 33)/10=0 := by
    rw [←exit_relation 33 (by decide)]
    exact zero33
  have late37 :=
    right228_phase30_prefix26918_zero33_fourth37_bounds
      R h hw a30 b30 c30nine d30eighteen zero33
  exact fourth_strip
    (D 31) (D 32) (D 33) (D 34) (D 35) (D 36) (D 37)
    (E 31) (E 32) (E 33) (E 34) (E 35) (E 36)
    (dbound 31 (by decide)) (dbound 32 (by decide))
    (actual_suffix_bound R h (31 : Fin 228) 4)
    (actual_suffix_bound R h (32 : Fin 228) 4)
    (actual_suffix_bound R h (33 : Fin 228) 4)
    (actual_suffix_bound R h (34 : Fin 228) 4)
    (actual_suffix_bound R h (35 : Fin 228) 4) e36bound
    one31plain zero33plain step31 step32 step33 step34 step35 step36plain late37

end N76RightPhaseThirtyNineFourthTrace

#print axioms N76RightPhaseThirtyNineFourthTrace.right228_phase30_prefix26918_zero33_fourth_trace
