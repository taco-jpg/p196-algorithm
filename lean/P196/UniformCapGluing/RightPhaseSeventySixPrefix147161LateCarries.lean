import P196.UniformCapGluing.RightPhaseEightyOnePrefix161611ZeroCut
import P196.UniformCapGluing.RightPhaseEightyFourHeadOneCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original76 prefix[14,7,16,1] forces the same-row drop4 exits at77 and79
to equal1. The proof preserves the actual76--84 clocks and the moving83
target shift, and retains the remaining actual exits at81 and83.
Routine supports and the retained76--81 projection skeleton receive zero
repeated credit. The compact84 head-one API reuses an existing classification.
-/
namespace N76RightPhaseSeventySixPrefix147161LateCarries
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection N76RightLowPairProjection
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem low_eleven_from_nine_to_twelve
    (d e v : Nat) (hlo : 9≤d) (hhi : d≤12) (he : e≤1)
    (hq : (d+e)/10=1)
    (hv : (d+1)%10+(d+e)%10=v) :
    v≤6 ∧ (5≤v → d=12) ∧ (d=12 → v=5+e) := by
  have ds : d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
  have es : e=0 ∨ e=1 := by omega
  rcases ds with hd|hd|hd|hd <;> rcases es with heq|heq <;>
    rw [hd,heq] at hq hv <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hv <;> omega

theorem right228_phase76_prefix147161_late_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7)
    (c76 : coeff (R 76) 2=16) (d76 : coeff (R 76) 3=1) :
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    E 77=1 ∧ E 79=1 ∧ D 77=8 ∧ D 78=18 ∧ D 79=8 ∧
      D 80=18 ∧ D 81=12 ∧ K 81=1 ∧
      D 82=5+E 81 ∧ K 82=0 ∧ D 83=9+E 81 ∧ K 83=1 ∧
      1≤E 81+E 83 ∧ coeff (R 84) 0=2 ∧ coeff (R 84) 1=0 ∧
      ((E 81=0 ∧ E 83=1 ∧ coeff (R 84) 2=0) ∨
       (E 81=1 ∧ coeff (R 84) 2=1+E 83)) := by
  let D := fun t : Nat => coeff (R t) 3
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw p) (tableFrame (p.val%76)).highIn
  have boundE (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have e76b : E 76≤1 := boundE (76 : Fin 228)
  have d76value : D 76=1 := d76
  have k76eq : K 76=(D 76+E 76)/10 := relK (76 : Fin 228)
  have k76zero : K 76=0 := by omega
  have row76three := split_three (R 76) (hw3 (76 : Fin 228))
  rw [a76,b76,c76] at row76three
  have edge76three := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76three
  rw [row76three] at edge76three
  have out77 := high_three (tableFrame 0) 14 14 7 16 1 5 10
    ((R 76).drop 3) (R 77) rfl rfl (hw3 (77 : Fin 228)) edge76three
  change highPairValue 14 14 1 ((7+(16+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 7 1 ((16+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue 7 16 1 (K 76)=coeff (R 77) 2 at out77
  rw [k76zero] at out77
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=12 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.1.symm
  have c77 : coeff (R 77) 2=14 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.2.symm
  clear row76three edge76three out77

  have row76four := split_four (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76,d76] at row76four
  have edge76four := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76four
  rw [row76four] at edge76four
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,7]
    ((R 76).drop 4) ([10,10]++R 77) 16 1 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw (77 : Fin 228))) edge76four
  change highPairValue 16 1 0 (E 76)=D 77 at fourth77
  have q76zero : (1+E 76)/10=0 := by omega
  have d77 : D 77=8 := by
    simpa only [highPairValue,q76zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fourth77.symm
  clear row76four edge76four fourth77

  have e77b : E 77≤1 := boundE (77 : Fin 228)
  have k77eq : K 77=(8+E 77)/10 := by
    have he : K 77=(D 77+E 77)/10 := relK (77 : Fin 228)
    simpa only [d77] using he
  have k77zero : K 77=0 := by omega

  have row77three := split_three (R 77) (hw3 (77 : Fin 228))
  rw [a77,b77,c77] at row77three
  have edge77three := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77three
  rw [row77three] at edge77three
  have out78 := low_three (tableFrame 1) 10 10 12 14 1 1 2
    ((R 77).drop 3) (R 78) rfl rfl (hw3 (78 : Fin 228)) edge77three
  change lowJointValue 10 12 1 ((14+K 77)/10)=
      (coeff (R 78) 0,coeff (R 78) 1) ∧
    lowJointValue 12 14 1 (K 77)=
      (coeff (R 78) 1,coeff (R 78) 2) at out78
  rw [k77zero] at out78
  have a78 : coeff (R 78) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out78.1).symm
  have b78 : coeff (R 78) 1=6 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.1).symm
  have c78 : coeff (R 78) 2=9 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.2).symm
  clear row77three edge77three out78

  have row77four := split_four (R 77) (hw (77 : Fin 228))
  rw [a77,b77,c77,show coeff (R 77) 3=8 from d77] at row77four
  have edge77four := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77four
  rw [row77four] at edge77four
  have fourth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,12]
      ((R 77).drop 4) ([2,2]++R 78) 14 8 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 78) (hw (78 : Fin 228))) edge77four)
  change 9+(8+E 77)%10=D 78 at fourth78
  have rem77 : (8+E 77)%10=8+E 77 := Nat.mod_eq_of_lt (by omega)
  rw [rem77] at fourth78
  have d78value : D 78=17+E 77 := by omega
  clear row77four edge77four fourth78
  have e78b : E 78≤1 := boundE (78 : Fin 228)
  have k78eq : K 78=(D 78+E 78)/10 := relK (78 : Fin 228)
  have k78one : K 78=1 := by omega

  have row78three := split_three (R 78) (hw3 (78 : Fin 228))
  rw [a78,b78,c78] at row78three
  have edge78three := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78three
  rw [row78three] at edge78three
  have out79 := high_three (tableFrame 2) 2 2 6 9 0 2 4
    ((R 78).drop 3) (R 79) rfl rfl (hw3 (79 : Fin 228)) edge78three
  change highPairValue 2 2 0 ((6+(9+K 78)/10)/10)=coeff (R 79) 0 ∧
    highPairValue 2 6 0 ((9+K 78)/10)=coeff (R 79) 1 ∧
    highPairValue 6 9 0 (K 78)=coeff (R 79) 2 at out79
  rw [k78one] at out79
  have a79 : coeff (R 79) 0=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.1.symm
  have b79 : coeff (R 79) 1=8 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.1.symm
  have c79 : coeff (R 79) 2=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.2.symm
  clear row78three edge78three out79

  have row78four := split_four (R 78) (hw (78 : Fin 228))
  rw [a78,b78,c78] at row78four
  change R 78=2::6::9::D 78::(R 78).drop 4 at row78four
  have edge78four := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78four
  rw [row78four] at edge78four
  have fourth79 := actual_high_value (tableFrame 2) [2,2,2,6]
    ((R 78).drop 4) ([4,4]++R 79) 9 (D 78) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 79) (hw (79 : Fin 228))) edge78four
  change D 78%10+(9+(D 78+E 78)/10)%10=D 79 at fourth79
  rw [←k78eq,k78one] at fourth79
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at fourth79
  have q78 : D 78/10=1 := by omega
  have rem78 := Nat.mod_add_div (D 78) 10
  rw [q78] at rem78
  simp only [Nat.mul_one] at rem78
  have d79value : D 79=7+E 77 := by omega
  clear row78four edge78four fourth79
  have e79b : E 79≤1 := boundE (79 : Fin 228)
  have k79eq : K 79=(D 79+E 79)/10 := relK (79 : Fin 228)
  have k79zero : K 79=0 := by omega

  have row79three := split_three (R 79) (hw3 (79 : Fin 228))
  rw [a79,b79,c79] at row79three
  have edge79three := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79three
  rw [row79three] at edge79three
  have out80 := low_three (tableFrame 3) 4 4 8 16 0 4 8
    ((R 79).drop 3) (R 80) rfl rfl (hw3 (80 : Fin 228)) edge79three
  change lowJointValue 4 8 0 ((16+K 79)/10)=
      (coeff (R 80) 0,coeff (R 80) 1) ∧
    lowJointValue 8 16 0 (K 79)=
      (coeff (R 80) 1,coeff (R 80) 2) at out80
  rw [k79zero] at out80
  have a80 : coeff (R 80) 0=8 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out80.1).symm
  have b80 : coeff (R 80) 1=17 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.1).symm
  have c80 : coeff (R 80) 2=12 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.2).symm
  clear row79three edge79three out80

  have row79four := split_four (R 79) (hw (79 : Fin 228))
  rw [a79,b79,c79] at row79four
  change R 79=4::8::16::D 79::(R 79).drop 4 at row79four
  have edge79four := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79four
  rw [row79four] at edge79four
  have fourth80 := congrArg Prod.snd
    (actual_low_value (tableFrame 3) [4,4,4,8]
      ((R 79).drop 4) ([8,8]++R 80) 16 (D 79) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 80) (hw (80 : Fin 228))) edge79four)
  change (D 79+1)%10+(D 79+E 79)%10=D 80 at fourth80
  have rem79a : (D 79+1)%10=D 79+1 := Nat.mod_eq_of_lt (by omega)
  have rem79b : (D 79+E 79)%10=D 79+E 79 := Nat.mod_eq_of_lt (by omega)
  rw [rem79a,rem79b] at fourth80
  have d80value : D 80=15+2*E 77+E 79 := by omega
  clear row79four edge79four fourth80
  have e80b : E 80≤1 := boundE (80 : Fin 228)
  have k80eq : K 80=(D 80+E 80)/10 := relK (80 : Fin 228)
  have k80one : K 80=1 := by omega

  have row80three := split_three (R 80) (hw3 (80 : Fin 228))
  rw [a80,b80,c80] at row80three
  have edge80three := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80three
  rw [row80three] at edge80three
  have out81 := high_three (tableFrame 4) 8 8 17 12 0 8 16
    ((R 80).drop 3) (R 81) rfl rfl (hw3 (81 : Fin 228)) edge80three
  change highPairValue 8 8 0 ((17+(12+K 80)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 17 0 ((12+K 80)/10)=coeff (R 81) 1 ∧
    highPairValue 17 12 0 (K 80)=coeff (R 81) 2 at out81
  rw [k80one] at out81
  have a81 : coeff (R 81) 0=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.1.symm
  have b81 : coeff (R 81) 1=16 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.1.symm
  have c81 : coeff (R 81) 2=11 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.2.symm
  clear row80three edge80three out81

  have row80four := split_four (R 80) (hw (80 : Fin 228))
  rw [a80,b80,c80] at row80four
  change R 80=8::17::12::D 80::(R 80).drop 4 at row80four
  have edge80four := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80four
  rw [row80four] at edge80four
  have fourth81 := actual_high_value (tableFrame 4) [8,8,8,17]
    ((R 80).drop 4) ([16,16]++R 81) 12 (D 80) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 81) (hw (81 : Fin 228))) edge80four
  change (D 80+1)%10+(12+(D 80+E 80)/10)%10=D 81 at fourth81
  rw [←k80eq,k80one] at fourth81
  simp only [Nat.reduceAdd,Nat.reduceMod] at fourth81
  have q80 : (D 80+1)/10=1 := by omega
  have rem80 := Nat.mod_add_div (D 80+1) 10
  rw [q80] at rem80
  simp only [Nat.mul_one] at rem80
  have d81value : D 81=9+2*E 77+E 79 := by omega
  clear row80four edge80four fourth81
  have e81b : E 81≤1 := boundE (81 : Fin 228)
  have k81eq : K 81=(D 81+E 81)/10 := relK (81 : Fin 228)
  have k81b : K 81≤1 := actual_suffix_bound R h (81 : Fin 228) 3
  have k81cases : K 81=0 ∨ K 81=1 := by omega
  have k81one : K 81=1 := by
    rcases k81cases with zero|one
    · exact False.elim
        (N76RightPhaseEightyOnePrefix161611ZeroCut.right228_phase81_prefix161611_zero_impossible
          R h hw3 a81 b81 c81 zero)
    · exact one

  have row81three := split_three (R 81) (hw3 (81 : Fin 228))
  rw [a81,b81,c81] at row81three
  have edge81three := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81three
  rw [row81three] at edge81three
  have out82 := low_three (tableFrame 5) 16 16 16 11 1 7 14
    ((R 81).drop 3) (R 82) rfl rfl (hw3 (82 : Fin 228)) edge81three
  change lowJointValue 16 16 1 ((11+K 81)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 16 11 1 (K 81)=
      (coeff (R 82) 1,coeff (R 82) 2) at out82
  rw [k81one] at out82
  have a82 : coeff (R 82) 0=14 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out82.1).symm
  have b82 : coeff (R 82) 1=14 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.1).symm
  have c82 : coeff (R 82) 2=4 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.2).symm
  clear row81three edge81three out82

  have row81four := split_four (R 81) (hw (81 : Fin 228))
  rw [a81,b81,c81] at row81four
  change R 81=16::16::11::D 81::(R 81).drop 4 at row81four
  have edge81four := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81four
  rw [row81four] at edge81four
  have fourth82 := congrArg Prod.snd
    (actual_low_value (tableFrame 5) [16,16,16,16]
      ((R 81).drop 4) ([14,14]++R 82) 11 (D 81) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 82) (hw (82 : Fin 228))) edge81four)
  change (D 81+1)%10+(D 81+E 81)%10=D 82 at fourth82
  have d81lo : 9≤D 81 := by omega
  have d81hi : D 81≤12 := by omega
  have q81one : (D 81+E 81)/10=1 := by
    rw [←k81eq,k81one]
  have selection82 := low_eleven_from_nine_to_twelve
    (D 81) (E 81) (D 82) d81lo d81hi e81b q81one fourth82
  have d82hi : D 82≤6 := selection82.1
  clear row81four edge81four fourth82
  have e82b : E 82≤1 := boundE (82 : Fin 228)
  have k82eq : K 82=(D 82+E 82)/10 := relK (82 : Fin 228)
  have k82zero : K 82=0 := by omega

  have row82three := split_three (R 82) (hw3 (82 : Fin 228))
  rw [a82,b82,c82] at row82three
  have edge82three := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82three
  rw [row82three] at edge82three
  have out83 := high_three (tableFrame 6) 14 14 14 4 1 5 10
    ((R 82).drop 3) (R 83) rfl rfl (hw3 (83 : Fin 228)) edge82three
  change highPairValue 14 14 1 ((14+(4+K 82)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((4+K 82)/10)=coeff (R 83) 1 ∧
    highPairValue 14 4 1 (K 82)=coeff (R 83) 2 at out83
  rw [k82zero] at out83
  have a83 : coeff (R 83) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.1.symm
  have b83 : coeff (R 83) 1=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.1.symm
  have c83 : coeff (R 83) 2=9 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.2.symm
  clear row82three edge82three out83

  have row82four := split_four (R 82) (hw (82 : Fin 228))
  rw [a82,b82,c82] at row82four
  change R 82=14::14::4::D 82::(R 82).drop 4 at row82four
  have edge82four := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82four
  rw [row82four] at edge82four
  have fourth83 := actual_high_value (tableFrame 6) [14,14,14,14]
    ((R 82).drop 4) ([10,10]++R 83) 4 (D 82) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 83) (hw (83 : Fin 228))) edge82four
  change D 82%10+(4+(D 82+E 82)/10)%10=D 83 at fourth83
  rw [←k82eq,k82zero] at fourth83
  simp only [Nat.reduceAdd,Nat.reduceMod] at fourth83
  have rem82 : D 82%10=D 82 := Nat.mod_eq_of_lt (by omega)
  rw [rem82] at fourth83
  have d83base : D 83=D 82+4 := fourth83.symm
  clear row82four edge82four fourth83
  have e83b : E 83≤1 := boundE (83 : Fin 228)
  have k83eq : K 83=(D 83+E 83)/10 := relK (83 : Fin 228)
  have k83b : K 83≤1 := actual_suffix_bound R h (83 : Fin 228) 3

  have row83three := split_three (R 83) (hw3 (83 : Fin 228))
  rw [a83,b83,c83] at row83three
  have edge83three := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83three
  rw [row83three] at edge83three
  have target84 : 5<([2,2]++R (84 : Nat)).length :=
    padded_four_bound 2 (R 84) (hw (84 : Fin 228))
  have pair84 := actual_low_value (tableFrame 7) [10,10,10]
    ((R 83).drop 3) ([2,2]++R 84) 10 9 1 1 2 2
    rfl rfl (by omega) edge83three
  change lowJointValue 10 9 1 (K 83)=
    (coeff (R 84) 0,coeff (R 84) 1) at pair84
  have k83cases : K 83=0 ∨ K 83=1 := by omega
  have k83one : K 83=1 := by
    rcases k83cases with zero|one
    · have first84 := (congrArg Prod.fst pair84).symm
      rw [zero] at first84
      have a84one : coeff (R 84) 0=1 := by
        simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using first84
      exact False.elim
        (N76RightPhaseEightyFourHeadOneCut.right228_phase84_head_one_impossible
          R h hw3 a84one)
    · exact one
  rw [k83one] at pair84
  have a84 : coeff (R 84) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair84).symm
  have b84 : coeff (R 84) 1=0 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair84).symm
  clear row83three edge83three pair84

  have d82lo : 5≤D 82 := by omega
  have d81 : D 81=12 := selection82.2.1 d82lo
  have e77one : E 77=1 := by omega
  have e79one : E 79=1 := by omega
  have d78 : D 78=18 := by omega
  have d79 : D 79=8 := by omega
  have d80 : D 80=18 := by omega
  have d82 : D 82=5+E 81 := selection82.2.2 d81
  have d83 : D 83=9+E 81 := by omega
  have esum : 1≤E 81+E 83 := by omega

  have row83four := split_four (R 83) (hw (83 : Fin 228))
  rw [a83,b83,c83] at row83four
  change R 83=10::10::9::D 83::(R 83).drop 4 at row83four
  have edge83four := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83four
  rw [row83four] at edge83four
  have third84 := congrArg Prod.snd
    (actual_low_value (tableFrame 7) [10,10,10,10]
      ((R 83).drop 4) ([2,2]++R 84) 9 (D 83) 1 1 2 3
      rfl rfl (by omega) edge83four)
  change (D 83+1)%10+(D 83+E 83)%10=coeff (R 84) 2 at third84
  have c84cases :
      (E 81=0 ∧ E 83=1 ∧ coeff (R 84) 2=0) ∨
      (E 81=1 ∧ coeff (R 84) 2=1+E 83) := by
    have ec81 : E 81=0 ∨ E 81=1 := by omega
    have ec83 : E 83=0 ∨ E 83=1 := by omega
    rcases ec81 with h81|h81 <;> rcases ec83 with h83|h83 <;>
      rw [d83,h81,h83] at third84 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at third84 <;> omega
  exact ⟨e77one,e79one,d77,d78,d79,d80,d81,k81one,d82,k82zero,
    d83,k83one,esum,a84,b84,c84cases⟩

#print axioms right228_phase76_prefix147161_late_carries
end N76RightPhaseSeventySixPrefix147161LateCarries
