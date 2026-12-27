import P196.UniformCapGluing.RightPhaseSeventySixHeadEightToTwelveCut
import P196.UniformCapGluing.RightPhaseSixtyNinePrefix161210Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual69[16,17,9] splits on its original suffix exit.
Exit0 reaches the previously excluded original72 pair[2,3].
Exit1 reaches original76 head9/10 through original69--75 rows.
The original third75 forward carry and moving75 target offset are retained.
Twelve complete routine declarations and prior generic exclusions receive zero new credit.
-/
namespace N76RightPhaseSixtyNinePrefix16179Cut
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem actual_third_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228)
    (hw : 3≤(R t).length) : coeff (R t) 2≤18 := by
  have row := split_three (R t) hw
  have hm : coeff (R t) 2∈
      coeff (R t) 0::coeff (R t) 1::coeff (R t) 2::(R t).drop 3 := by simp
  rw [← row] at hm
  exact returning_right_bounded 0 R (returning_right R h) t _ hm

private theorem phase76_head_selected
    (b74 c74 c75 b75 a76 k74 k75 : Nat)
    (cases74 : (b74=15 ∧ 2≤c74 ∧ c74≤5) ∨
      (b74=16 ∧ 12≤c74 ∧ c74≤17))
    (c75hi : c75≤18) (k74b : k74≤1) (k75b : k75≤1)
    (b75eq : b75+1=b74)
    (e75 : c75=(c74+1)%10+(b74+(c74+k74)/10)%10)
    (e76 : a76=(b75+1)%10+(b75+(c75+k75)/10)%10) :
    a76=9 ∨ a76=10 ∨ a76=12 := by
  have q75b : (c75+k75)/10≤1 := by omega
  rcases cases74 with ⟨fifteen,lo,hi⟩|⟨sixteen,lo,hi⟩
  · have b75fourteen : b75=14 := by omega
    have cases75 : (c75+k75)/10=0 ∨ (c75+k75)/10=1 := by omega
    rcases cases75 with hq|hq <;> rw [b75fourteen,hq] at e76 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at e76 <;> omega
  · have b75fifteen : b75=15 := by omega
    have q74one : (c74+k74)/10=1 := by omega
    have c75lo : 10≤c75 := by omega
    have q75one : (c75+k75)/10=1 := by omega
    rw [b75fifteen,q75one] at e76
    simp only [Nat.reduceAdd,Nat.reduceMod] at e76
    exact Or.inr (Or.inr e76)

theorem right228_phase69_prefix16179_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=17)
    (c69 : coeff (R 69) 2=9) : False := by
  let B := fun t : Nat => coeff (R t) 1
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
  have k71b : K 71≤1 := actual_suffix_bound R h (71 : Fin 228) 3
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have k75b : K 75≤1 := actual_suffix_bound R h (75 : Fin 228) 3
  have c75b : C 75≤18 := actual_third_bound R h (75 : Fin 228) (hw 75)
  have row69 := split_three (R 69) (hw (69 : Fin 228))
  rw [a69,b69,c69] at row69
  change R 69=16::17::9::S 69 at row69
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have out70 := low_three (tableFrame 69) 16 16 17 9 1 7 14
    (S 69) (R 70) rfl rfl (hw (70 : Fin 228)) edge69
  change lowJointValue 16 17 1 ((9+K 69)/10)=
      (coeff (R 70) 0,B 70) ∧
    lowJointValue 17 9 1 (K 69)=(B 70,C 70) at out70
  have q69 : (9+K 69)/10=K 69 := by omega
  have inner69 : (17+(9+K 69)/10)/10=1 := by omega
  have a70 : coeff (R 70) 0=14 := by
    simpa only [lowJointValue,inner69,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out70.1).symm
  have second70 := congrArg Prod.snd out70.1
  change 8+(17+(9+K 69)/10)%10=B 70 at second70
  rw [q69] at second70
  have b70eq : B 70=15+K 69 := by omega
  have third70 := congrArg Prod.snd out70.2
  change 0+(9+K 69)%10=C 70 at third70
  simp only [Nat.zero_add] at third70
  have cases70 : (K 69=0 ∧ B 70=15 ∧ C 70=9) ∨
      (K 69=1 ∧ B 70=16 ∧ C 70=0) := by
    have kcases : K 69=0 ∨ K 69=1 := by omega
    rcases kcases with hk|hk
    · left
      refine ⟨hk,?_,?_⟩ <;> omega
    · right
      refine ⟨hk,?_,?_⟩ <;> omega
  have b70range : 15≤B 70 ∧ B 70≤16 := by omega
  have c70b : C 70≤9 := by rcases cases70 with hh|hh <;> omega
  clear row69 edge69 out70 second70 third70
  have q70b : (C 70+K 70)/10≤1 := by omega
  have inner70 : (B 70+(C 70+K 70)/10)/10=1 := by omega
  have row70 := split_three (R 70) (hw (70 : Fin 228))
  rw [a70] at row70
  change R 70=14::B 70::C 70::S 70 at row70
  have edge70 := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70
  rw [row70] at edge70
  have out71 := high_three (tableFrame 70) 14 14 (B 70) (C 70) 1 5 10
    (S 70) (R 71) rfl rfl (hw (71 : Fin 228)) edge70
  change highPairValue 14 14 1 ((B 70+(C 70+K 70)/10)/10)=coeff (R 71) 0 ∧
    highPairValue 14 (B 70) 1 ((C 70+K 70)/10)=B 71 ∧
    highPairValue (B 70) (C 70) 1 (K 70)=C 71 at out71
  have a71 : coeff (R 71) 0=10 := by
    simpa only [highPairValue,inner70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.1.symm
  have second71 := out71.2.1
  change (B 70+1)%10+(14+(B 70+(C 70+K 70)/10)/10)%10=B 71 at second71
  rw [inner70] at second71
  have b71eq : B 71+4=B 70 := by omega
  have carryB70 : (B 70+1)/10=1 := by omega
  have third71 : (C 70+1)%10+(B 70+(C 70+K 70)/10)%10=C 71 := by
    simpa only [highPairValue,carryB70] using out71.2.2
  have cases71 : (K 69=0 ∧ B 71=11 ∧ 5≤C 71 ∧ C 71≤6) ∨
      (K 69=1 ∧ B 71=12 ∧ C 71=7) := by
    rcases cases70 with ⟨hk69,hb,hc⟩|⟨hk69,hb,hc⟩
    · left
      refine ⟨hk69,by omega,?_⟩
      have kcases : K 70=0 ∨ K 70=1 := by omega
      rcases kcases with hk|hk <;> rw [hb,hc,hk] at third71 <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third71 <;>
        constructor <;> omega
    · right
      refine ⟨hk69,by omega,?_⟩
      have kcases : K 70=0 ∨ K 70=1 := by omega
      rcases kcases with hk|hk <;> rw [hb,hc,hk] at third71 <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third71 <;> omega
  have b71range : 11≤B 71 ∧ B 71≤12 := by omega
  have c71b : C 71≤7 := by rcases cases71 with hh|hh <;> omega
  clear row70 edge70 out71 second71 third71
  have q71zero : (C 71+K 71)/10=0 := by omega
  have inner71 : (B 71+(C 71+K 71)/10)/10=1 := by omega
  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71] at row71
  change R 71=10::B 71::C 71::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 (B 71) (C 71) 1 1 2
    (S 71) (R 72) rfl rfl (hw (72 : Fin 228)) edge71
  change lowJointValue 10 (B 71) 1 ((C 71+K 71)/10)=
      (coeff (R 72) 0,B 72) ∧
    lowJointValue (B 71) (C 71) 1 (K 71)=(B 72,C 72) at out72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,inner71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have second72 := congrArg Prod.snd out72.1
  change (B 71+1)%10+(B 71+(C 71+K 71)/10)%10=B 72 at second72
  rw [q71zero] at second72
  have b72eq : B 72+19=2*B 71 := by omega
  have k69one : K 69=1 := by
    apply Classical.byContradiction
    intro hn
    have k69zero : K 69=0 := by omega
    have b71eleven : B 71=11 := by rcases cases71 with hh|hh <;> omega
    have b72three : coeff (R 72) 1=3 := by
      change B 72=3
      omega
    have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    have ca72 : (capA 0 R ret (72 : Fin 228) : Nat)=2 := by
      change (R 72).headD 0=2
      simpa only [coeff_zero] using a72
    have cb72 : (capB 0 R ret (72 : Fin 228) : Nat)=3 := by
      change (R 72).tail.headD 0=3
      simpa only [coeff_one] using b72three
    exact N76RightPhaseSixtyNinePrefix161210Cut.prefix_orbit_phase72_prefix23_impossible
      (capA 0 R ret) (capB 0 R ret) orbit ca72 cb72
  have b71twelve : B 71=12 := by rcases cases71 with hh|hh <;> omega
  have c71seven : C 71=7 := by rcases cases71 with hh|hh <;> omega
  have b72five : B 72=5 := by omega
  have third72 := congrArg Prod.snd out72.2
  change (C 71+(B 71+1)/10)%10+(C 71+K 71)%10=C 72 at third72
  rw [b71twelve,c71seven] at third72
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third72
  have c72range : 15≤C 72 ∧ C 72≤16 := by omega
  have b72b : B 72≤6 := by omega
  have c72b : C 72≤18 := by omega
  clear row71 edge71 out72 second72 third72
  have q72b : (C 72+K 72)/10≤1 := by omega
  have b72div : B 72/10=0 := by omega
  have inner72 : (B 72+(C 72+K 72)/10)/10=0 := by omega
  have row72 := split_three (R 72) (hw (72 : Fin 228))
  rw [a72] at row72
  change R 72=2::B 72::C 72::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have out73 := high_three (tableFrame 72) 2 2 (B 72) (C 72) 0 2 4
    (S 72) (R 73) rfl rfl (hw (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((B 72+(C 72+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 (B 72) 0 ((C 72+K 72)/10)=B 73 ∧
    highPairValue (B 72) (C 72) 0 (K 72)=C 73 at out73
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,inner72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have second73 := out73.2.1
  change B 72%10+(2+(B 72+(C 72+K 72)/10)/10)%10=B 73 at second73
  rw [inner72] at second73
  have b73eq : B 73=B 72+2 := by omega
  have third73 := out73.2.2
  change (C 72+B 72/10)%10+(B 72+(C 72+K 72)/10)%10=C 73 at third73
  rw [b72div] at third73
  have cases73 : (B 73=7 ∧ 11≤C 73 ∧ C 73≤12) ∨
      (B 73=8 ∧ 6≤C 73 ∧ C 73≤8) := by
    left
    refine ⟨by omega,?_,?_⟩ <;> omega
  clear row72 edge72 out73 second73 third73
  have b73b : B 73≤8 := by rcases cases73 with hh|hh <;> omega
  have c73b : C 73≤15 := by rcases cases73 with hh|hh <;> omega
  have q73b : (C 73+K 73)/10≤1 := by omega
  have b73div : B 73/10=0 := by omega
  have inner73 : (B 73+(C 73+K 73)/10)/10=0 := by omega
  have row73 := split_three (R 73) (hw (73 : Fin 228))
  rw [a73] at row73
  change R 73=4::B 73::C 73::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have out74 := low_three (tableFrame 73) 4 4 (B 73) (C 73) 0 4 8
    (S 73) (R 74) rfl rfl (hw (74 : Fin 228)) edge73
  change lowJointValue 4 (B 73) 0 ((C 73+K 73)/10)=
      (coeff (R 74) 0,B 74) ∧
    lowJointValue (B 73) (C 73) 0 (K 73)=(B 74,C 74) at out74
  have a74 : coeff (R 74) 0=8 := by
    simpa only [lowJointValue,inner73,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out74.1).symm
  have second74 := congrArg Prod.snd out74.1
  change B 73%10+(B 73+(C 73+K 73)/10)%10=B 74 at second74
  have b74eq : B 74=2*B 73+(C 73+K 73)/10 := by omega
  have third74 := congrArg Prod.snd out74.2
  change (C 73+B 73/10)%10+(C 73+K 73)%10=C 74 at third74
  rw [b73div] at third74
  have cases74 : (B 74=15 ∧ 2≤C 74 ∧ C 74≤5) ∨
      (B 74=16 ∧ 12≤C 74 ∧ C 74≤17) := by
    rcases cases73 with hh|hh <;> omega
  have b74range : 15≤B 74 ∧ B 74≤16 := by
    rcases cases74 with hh|hh <;> omega
  have c74b : C 74≤17 := by rcases cases74 with hh|hh <;> omega
  clear row73 edge73 out74 second74 third74
  have q74b : (C 74+K 74)/10≤1 := by omega
  have b74div : B 74/10=1 := by omega
  have inner74 : (B 74+(C 74+K 74)/10)/10=1 := by omega
  have row74 := split_three (R 74) (hw (74 : Fin 228))
  rw [a74] at row74
  change R 74=8::B 74::C 74::S 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have out75 := high_three (tableFrame 74) 8 8 (B 74) (C 74) 0 8 16
    (S 74) (R 75) rfl rfl (hw (75 : Fin 228)) edge74
  change highPairValue 8 8 0 ((B 74+(C 74+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 (B 74) 0 ((C 74+K 74)/10)=B 75 ∧
    highPairValue (B 74) (C 74) 0 (K 74)=C 75 at out75
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,inner74,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have second75 := out75.2.1
  change B 74%10+(8+(B 74+(C 74+K 74)/10)/10)%10=B 75 at second75
  rw [inner74] at second75
  have b75eq : B 75+1=B 74 := by omega
  have third75 := out75.2.2
  change (C 74+B 74/10)%10+(B 74+(C 74+K 74)/10)%10=C 75 at third75
  rw [b74div] at third75
  have e75 : C 75=(C 74+1)%10+(B 74+(C 74+K 74)/10)%10 := third75.symm
  clear row74 edge74 out75 second75 third75
  have row75 := split_three (R 75) (hw (75 : Fin 228))
  rw [a75] at row75
  change R 75=16::B 75::C 75::S 75 at row75
  have edge75 := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75
  rw [row75] at edge75
  have target76 : 4<([14,14]++R (76 : Nat)).length :=
    padded_three_bound 14 (R 76) (hw (76 : Fin 228))
  have out76 := actual_low_value (tableFrame 75) [16,16,16] (S 75)
    ([14,14]++R 76) (B 75) (C 75) 1 7 14 2 rfl rfl
      (Nat.lt_trans (by decide : 3<4) target76) edge75
  change lowJointValue (B 75) (C 75) 1 (K 75)=
    (coeff (R 76) 0,coeff (R 76) 1) at out76
  have first76 := congrArg Prod.fst out76
  change (B 75+1)%10+(B 75+(C 75+K 75)/10)%10=coeff (R 76) 0 at first76
  have selected : coeff (R 76) 0=9 ∨ coeff (R 76) 0=10 ∨
      coeff (R 76) 0=12 :=
    phase76_head_selected (B 74) (C 74) (C 75) (B 75) (coeff (R 76) 0)
      (K 74) (K 75) cases74 c75b k74b k75b b75eq e75 first76.symm
  have a76lo : 8≤coeff (R 76) 0 := by
    rcases selected with hh|hh|hh <;> omega
  have a76hi : coeff (R 76) 0≤12 := by
    rcases selected with hh|hh|hh <;> omega
  exact N76RightPhaseSeventySixHeadEightToTwelveCut.right228_phase76_head8_to12_impossible
    R h hw a76lo a76hi

end N76RightPhaseSixtyNinePrefix16179Cut
#print axioms N76RightPhaseSixtyNinePrefix16179Cut.right228_phase69_prefix16179_impossible
