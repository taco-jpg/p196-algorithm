import P196.UniformCapGluing.RightPhaseFortyNinePrefix8149Zero50
import P196.UniformCapGluing.RightPhaseFiftyTwoPrefix141416One53

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase49[8,14,9] has zero50 by the retained source-only adapter.
Its complete low49 and high50 windows force genuine fourth cells and
D50>=1. The actual high50 fourth projection then forces one51.
The new independent phase52 prefix141416 theorem supplies one53.
This leaves the displayed actual phase54[2,6] branch; it is not a full
cap exclusion. All nine copied private supports receive zero repeated
credit. Every carry remains attached to its original row and inlet.
-/
namespace N76RightPhaseFortyNinePrefix8149One51One53
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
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

private theorem shifted_window_cons (a : Nat) (A : List Nat) (l h L b : Nat) :
    window (a::A) l h [L] [b] [] =
    ((a+l)%10+b) :: window A ((a+l)/10) h [L]
      [(a+exitCarry A.reverse h)%10] [] := by
  simp [window, digits, List.reverse_cons, digits_append, List.reverse_append,
    List.append_assoc]

private theorem low49_fourth_positive
    (d e y : Nat) (hsmall : d+e≤9)
    (hy : (d+1)%10+(d+e)%10=y) : 1≤y := by
  by_cases small : d≤8
  · have rem : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    rw [rem] at hy
    omega
  · have nine : d=9 := by omega
    have zero : e=0 := by omega
    simp only [nine,zero,Nat.reduceAdd,Nat.reduceMod] at hy
    omega

/-- The original phase49 branch retains actual one51 and one53. -/
theorem right228_phase49_prefix8149_actual_carry_strip
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) :
    (exitCarry ((R 49).drop 3).reverse (tableFrame 49).highIn=0 ∧
      exitCarry ((R 50).drop 3).reverse (tableFrame 50).highIn=0 ∧
      exitCarry ((R 51).drop 3).reverse (tableFrame 51).highIn=1 ∧
      exitCarry ((R 53).drop 3).reverse (tableFrame 53).highIn=1) ∧
    (coeff (R 50) 0=17 ∧ coeff (R 50) 1=8 ∧ coeff (R 50) 2=9) ∧
    (coeff (R 51) 0=16 ∧ coeff (R 51) 1=16 ∧ coeff (R 51) 2=17) ∧
    (coeff (R 52) 0=14 ∧ coeff (R 52) 1=14 ∧ coeff (R 52) 2=16) ∧
    (coeff (R 53) 0=10 ∧ coeff (R 53) 1=10 ∧ coeff (R 53) 2=12) ∧
    (coeff (R 54) 0=2 ∧ coeff (R 54) 1=6) ∧
    (1≤coeff (R 50) 3 ∧ coeff (R 50) 3≤9 ∧
      coeff (R 51) 3=coeff (R 50) 3+9) ∧
    (4≤(R 49).length ∧ 4≤(R 50).length ∧ 4≤(R 51).length) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let S := fun t : Nat => (R t).drop 3
  let T := fun t : Nat => (R t).drop 4
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  have hk49 : K 49≤1 := actual_suffix_bound R h (49 : Fin 228) 3
  have hk51 : K 51≤1 := actual_suffix_bound R h (51 : Fin 228) 3
  have hk52 : K 52≤1 := actual_suffix_bound R h (52 : Fin 228) 3
  have zero50 : K 50=0 :=
    N76RightPhaseFortyNinePrefix8149Zero50.right228_phase49_prefix8149_forces_zero50
      R h hw a49 b49 c49

  have row49 := split_three (R 49) (hw (49 : Fin 228))
  rw [a49,b49,c49] at row49
  change R 49=8::14::9::S 49 at row49
  have drop49 : (R 49).drop 2=9::S 49 := by
    rw [row49] <;> rfl
  have q49zero :=
    N76RightPhaseFortyNinePair814Carry.right228_phase49_prefix814_actual_carry_zero
      R h hw a49 b49
  rw [drop49,reverse_exit] at q49zero
  change (9+K 49)/10=0 at q49zero
  have zero49 : K 49=0 := by omega
  have edge49 := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49
  rw [row49] at edge49
  have out50 := low_three (tableFrame 49) 4 8 14 9 0 4 8
    (S 49) (R 50) rfl rfl (hw (50 : Fin 228)) edge49
  change lowJointValue 8 14 0 ((9+K 49)/10)=
      (coeff (R 50) 0,coeff (R 50) 1) ∧
    lowJointValue 14 9 0 (K 49)=(coeff (R 50) 1,C 50) at out50
  have pair50 : (17,8)=(coeff (R 50) 0,coeff (R 50) 1) := by
    simpa only [zero49,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using out50.1
  have a50 : coeff (R 50) 0=17 := (congrArg Prod.fst pair50).symm
  have b50 : coeff (R 50) 1=8 := (congrArg Prod.snd pair50).symm
  have c50 : C 50=9 := by
    have third := congrArg Prod.snd out50.2
    simpa only [zero49,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using third.symm
  clear out50 pair50 drop49 q49zero

  have row50 := split_three (R 50) (hw (50 : Fin 228))
  rw [a50,b50] at row50
  change R 50=17::8::C 50::S 50 at row50
  rw [c50] at row50
  have long50 : 4≤(R (50 : Nat)).length := by
    cases row : S 50 with
    | nil =>
      have bad := zero50
      change exitCarry (S 50).reverse 1=0 at bad
      rw [row] at bad
      change 1=0 at bad
      omega
    | cons d U =>
      rw [row50,row]
      simp only [List.length_cons]
      omega
  have long49 : 4≤(R (49 : Nat)).length := by
    cases row : S 49 with
    | nil =>
      have whole := edge49.2.2.1
      rw [row] at whole
      change [8,8,17,8,9,11]=([8,8]++R 50)++[10] at whole
      have lengths := congrArg List.length whole
      simp only [List.length_append,List.length_cons,List.length_nil] at lengths
      omega
    | cons d U =>
      rw [row49,row]
      simp only [List.length_cons]
      omega

  have edge50 := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50
  rw [row50] at edge50
  have out51 := high_three (tableFrame 50) 8 17 8 9 0 8 16
    (S 50) (R 51) rfl rfl (hw (51 : Fin 228)) edge50
  change
    highPairValue 8 17 0 ((8+(9+K 50)/10)/10)=coeff (R 51) 0 ∧
    highPairValue 17 8 0 ((9+K 50)/10)=coeff (R 51) 1 ∧
    highPairValue 8 9 1 (K 50)=C 51 at out51
  have a51 : coeff (R 51) 0=16 := by
    simpa only [zero50,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out51.1.symm
  have b51 : coeff (R 51) 1=16 := by
    simpa only [zero50,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out51.2.1.symm
  have c51 : C 51=17 := by
    simpa only [zero50,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out51.2.2.symm
  clear out51
  have row51 := split_three (R 51) (hw (51 : Fin 228))
  rw [a51,b51] at row51
  change R 51=16::16::C 51::S 51 at row51
  rw [c51] at row51
  let L50 : Nat := if exitCarry (S 50) 0=0 then 0 else 1
  have whole50 :
      window (8::8::17::8::9::S 50) 0 1 [L50] [8] []=
        [16,16,16,16,17]++S 51++[2] := by
    have actual := edge50.2.2.1
    rw [row51] at actual
    change window (8::8::17::8::9::S 50) 0 1
      (if exitCarry (S 50) 0=0 then [0] else [1])
      (if exitCarry (8::8::17::8::9::S 50).reverse 1=0
        then [8] else [8])
      (if exitCarry (S 50) 0=0 then [] else [])=
        []++([16,16]++16::16::17::S 51)++[2] at actual
    by_cases low : exitCarry (S 50) 0=0
    all_goals
      simpa only [L50,low,if_pos,if_neg,ite_self,List.append_nil,
        List.cons_append,List.nil_append] using actual
  have suffix50 := congrArg (fun W : List Nat => W.drop 5) whole50
  change (window (8::8::17::8::9::S 50) 0 1 [L50] [8] []).drop 5=
    ([16,16,16,16,17]++S 51++[2]).drop 5 at suffix50
  simp only [shifted_window_cons,List.drop_succ_cons,List.drop_zero,
    List.cons_append,List.nil_append,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at suffix50
  change window (S 50) 0 1 [L50] [(9+K 50)%10] []=S 51++[2] at suffix50
  simp only [zero50,Nat.reduceAdd,Nat.reduceMod] at suffix50
  have head50 :
      9≤(window (S 50) 0 1 [L50] [9] []).headD 0 := by
    cases row : S 50 with
    | nil =>
      rw [row]
      change 9≤L50+9
      omega
    | cons d U =>
      rw [row,shifted_window_cons]
      change 9≤(d+0)%10+9
      omega
  rw [suffix50] at head50
  have long51 : 4≤(R (51 : Nat)).length := by
    cases row : S 51 with
    | nil =>
      rw [row] at head50
      change 9≤2 at head50
      omega
    | cons d U =>
      rw [row51,row]
      simp only [List.length_cons]
      omega
  clear whole50 suffix50 head50

  have row49four := split_four (R 49) long49
  rw [a49,b49,c49] at row49four
  change R 49=8::14::9::D 49::T 49 at row49four
  have tail49 : S 49=D 49::T 49 := by
    change (R 49).drop 3=D 49::T 49
    rw [row49four] <;> rfl
  have row50four := split_four (R 50) long50
  rw [a50,b50] at row50four
  change R 50=17::8::C 50::D 50::T 50 at row50four
  rw [c50] at row50four
  have tail50 : S 50=D 50::T 50 := by
    change (R 50).drop 3=D 50::T 50
    rw [row50four] <;> rfl
  have row51four := split_four (R 51) long51
  rw [a51,b51] at row51four
  change R 51=16::16::C 51::D 51::T 51 at row51four
  rw [c51] at row51four
  have tail51 : S 51=D 51::T 51 := by
    change (R 51).drop 3=D 51::T 51
    rw [row51four] <;> rfl
  have q49four : (D 49+E 49)/10=0 := by
    have same := zero49
    change exitCarry (S 49).reverse 0=0 at same
    rw [tail49,reverse_exit] at same
    exact same
  have q50four : (D 50+E 50)/10=0 := by
    have same := zero50
    change exitCarry (S 50).reverse 1=0 at same
    rw [tail50,reverse_exit] at same
    exact same
  have d49small : D 49+E 49≤9 := by omega
  have d50small : D 50+E 50≤9 := by omega
  have longTarget50 : 5<([8,8]++R (50 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rw [tail49] at edge49
  have fourth50 := actual_low_value (tableFrame 49) [4,4,8,14] (T 49)
    ([8,8]++R 50) 9 (D 49) 0 4 8 4 rfl rfl longTarget50 edge49
  change lowJointValue 9 (D 49) 1 (E 49)=(C 50,D 50) at fourth50
  have d50eq := congrArg Prod.snd fourth50
  change (D 49+1)%10+(D 49+E 49)%10=D 50 at d50eq
  have d50positive : 1≤D 50 :=
    low49_fourth_positive (D 49) (E 49) (D 50) d49small d50eq
  have longTarget51 : 5<([16,16]++R (51 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rw [tail50] at edge50
  have fourth51 := actual_high_value (tableFrame 50) [8,8,17,8] (T 50)
    ([16,16]++R 51) 9 (D 50) 0 8 16 5 rfl rfl longTarget51 edge50
  change highPairValue 9 (D 50) 0 (E 50)=D 51 at fourth51
  have remD50 : D 50%10=D 50 := Nat.mod_eq_of_lt (by omega)
  have d51eq : D 51=D 50+9 := by
    simpa only [highPairValue,q50four,remD50,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using fourth51.symm
  have k51eq : K 51=(D 51+E 51)/10 := by
    change exitCarry (S 51).reverse 0=
      (D 51+exitCarry (T 51).reverse 0)/10
    rw [tail51,reverse_exit]
  have one51 : K 51=1 := by
    rw [k51eq] at hk51
    omega
  clear edge49 edge50 fourth50 fourth51 row49 row50 row49four row50four
    q49four d49small d50eq

  have edge51 := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51
  rw [row51] at edge51
  have out52 := low_three (tableFrame 51) 16 16 16 17 1 7 14
    (S 51) (R 52) rfl rfl (hw (52 : Fin 228)) edge51
  change lowJointValue 16 16 1 ((17+K 51)/10)=
      (coeff (R 52) 0,coeff (R 52) 1) ∧
    lowJointValue 16 17 1 (K 51)=(coeff (R 52) 1,C 52) at out52
  have pair52 : (14,14)=(coeff (R 52) 0,coeff (R 52) 1) := by
    simpa only [one51,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using out52.1
  have a52 : coeff (R 52) 0=14 := (congrArg Prod.fst pair52).symm
  have b52 : coeff (R 52) 1=14 := (congrArg Prod.snd pair52).symm
  have c52 : C 52=16 := by
    have third := congrArg Prod.snd out52.2
    simpa only [one51,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using third.symm
  clear edge51 out52 pair52 row51

  have row52 := split_three (R 52) (hw (52 : Fin 228))
  rw [a52,b52] at row52
  change R 52=14::14::C 52::S 52 at row52
  rw [c52] at row52
  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have out53 := high_three (tableFrame 52) 14 14 14 16 1 5 10
    (S 52) (R 53) rfl rfl (hw (53 : Fin 228)) edge52
  change
    highPairValue 14 14 1 ((14+(16+K 52)/10)/10)=coeff (R 53) 0 ∧
    highPairValue 14 14 1 ((16+K 52)/10)=coeff (R 53) 1 ∧
    highPairValue 14 16 1 (K 52)=C 53 at out53
  have q52 : (16+K 52)/10=1 := by omega
  have a53 : coeff (R 53) 0=10 := by
    simpa only [q52,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.1.symm
  have b53 : coeff (R 53) 1=10 := by
    simpa only [q52,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.2.1.symm
  have c53 : C 53=12 := by
    simpa only [highPairValue,q52,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.2.2.symm
  have one53 : K 53=1 :=
    N76RightPhaseFiftyTwoPrefix141416One53.right228_phase52_prefix141416_forces_one53
      R h hw a52 b52 c52
  clear edge52 out53 row52

  have row53 := split_three (R 53) (hw (53 : Fin 228))
  rw [a53,b53] at row53
  change R 53=10::10::C 53::S 53 at row53
  rw [c53] at row53
  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53] at edge53
  have long54 : 4<([2,2]++R (54 : Nat)).length := by
    have width54 : 3≤(R (54 : Nat)).length := hw (54 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair54 := actual_low_value (tableFrame 53) [10,10,10] (S 53)
    ([2,2]++R 54) 10 12 1 1 2 2 rfl rfl (by omega) edge53
  change lowJointValue 10 12 1 (K 53)=
    (coeff (R 54) 0,coeff (R 54) 1) at pair54
  have fixed54 : (2,6)=(coeff (R 54) 0,coeff (R 54) 1) := by
    simpa only [one53,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using pair54
  have a54 : coeff (R 54) 0=2 := (congrArg Prod.fst fixed54).symm
  have b54 : coeff (R 54) 1=6 := (congrArg Prod.snd fixed54).symm
  exact ⟨⟨zero49,zero50,one51,one53⟩,⟨a50,b50,c50⟩,
    ⟨a51,b51,c51⟩,⟨a52,b52,c52⟩,⟨a53,b53,c53⟩,⟨a54,b54⟩,
    ⟨d50positive,by omega,d51eq⟩,⟨long49,long50,long51⟩⟩

end N76RightPhaseFortyNinePrefix8149One51One53

#print axioms N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip
