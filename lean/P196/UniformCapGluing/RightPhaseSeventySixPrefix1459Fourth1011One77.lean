import P196.UniformCapGluing.RightPhaseEightyFourHeadOneCut
import P196.UniformCapGluing.RightPhaseEightyFourPrefix21Cut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual76 prefix[14,5,9] with fourth10 or11 forces the actual drop-four
reverse exit at77 to be1. Assuming that exit0, the same-row fourth
recurrences force actual83 drop-three exit0. The original moving83
output is then84 head1 or pair[2,1], both excluded by retained compact
interfaces. Original clocks and every actual suffix carry are retained.
The ten copied supports and the two reused classifications receive
zero repeated mathematical credit. No fifth-width assumption is used.
-/
namespace N76RightPhaseSeventySixPrefix1459Fourth1011One77
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
open N76RightLowJointProjection N76RightLowPairProjection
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


private theorem zero77_fourth83_small
    (d e79 e80 e81 e82 d80 k80 d81 k81 c82 d82 k82 d83 : Nat)
    (hd : d=0 ∨ d=1)
    (he79 : e79≤1) (he80 : e80≤1) (he81 : e81≤1) (he82 : e82≤1)
    (h80 : d80=6+4*d+e79)
    (hk80 : k80=(d80+e80)/10)
    (h81 : d81=d80%10+(8+k80)%10)
    (hk81 : k81=(d81+e81)/10)
    (hc82 : c82=13+k81)
    (h82 : d82=(d81+1)%10+(d81+e81)%10)
    (hk82 : k82=(d82+e82)/10)
    (h83 : d83=(d82+1)%10+(c82+k82)%10) :
    d83≤8 := by
  have cs79 : e79=0 ∨ e79=1 := by omega
  have cs80 : e80=0 ∨ e80=1 := by omega
  have cs81 : e81=0 ∨ e81=1 := by omega
  have cs82 : e82=0 ∨ e82=1 := by omega
  rcases hd with hd|hd <;>
    rcases cs79 with h79|h79 <;>
    rcases cs80 with h80v|h80v <;>
    rcases cs81 with h81v|h81v <;>
    rcases cs82 with h82v|h82v <;>
    subst d <;> subst e79 <;> subst e80 <;> subst e81 <;> subst e82 <;>
    simp_all only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] <;>
    omega

private theorem one77_bit_cases (e : Nat) (he : e≤1) : e=0 ∨ e=1 := by
  omega

private theorem one77_bit_zero (e : Nat) (he : e≤1) (hne : e≠1) : e=0 := by
  omega

private theorem one77_leading_carry (d e k : Nat)
    (hd : d=10 ∨ d=11) (he : e≤1) (hk : k=(d+e)/10) : k=1 := by
  omega

private theorem one77_small_sum (d e : Nat) (hd : d≤8) (he : e≤1) :
    (d+e)/10=0 ∧ (d+e)%10=d+e := by
  omega

private theorem one77_early_bounds (d : Nat) (hd : d=0 ∨ d=1) :
    d≤1 ∧ 1+2*d≤3 ∧ 3+2*d≤5 := by
  omega

private theorem one77_fourth79 (d77 d78 d79 : Nat)
    (h78 : d78=1+2*d77) (h79 : d78+1+1=d79) :
    d79=3+2*d77 := by
  omega

private theorem one77_fourth80 (d77 d79 e79 d80 : Nat)
    (h79 : d79=3+2*d77) (h80 : d79+(d79+e79)=d80) :
    d80=6+4*d77+e79 := by
  omega

private theorem one77_sixteen (k : Nat) (hk : k≤1) :
    (16+k)/10=1 ∧ (16+k)%10=6+k := by
  omega

private theorem one77_associate_sum (a b k c : Nat) (hc : a+(b+k)=c) :
    c=(a+b)+k := by
  omega

private theorem one77_exchange_sum (a k b c : Nat) (hc : (a+k)+b=c) :
    c=(a+b)+k := by
  omega

private theorem one77_thirteen (c k j : Nat)
    (hc : c=13+k) (hk : k≤1) (hj : j≤1) :
    (c+j)/10=1 ∧ (c+1)%10=4+k ∧ (c+1)/10=1 := by
  omega

theorem right228_phase76_prefix1459_fourth1011_one77
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9)
    (d76 : coeff (R 76) 3=10 ∨ coeff (R 76) 3=11) :
    exitCarry ((R 77).drop 4).reverse (tableFrame 1).highIn=1 := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  change D 76=10 ∨ D 76=11 at d76
  change E 77=1
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have boundE (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have boundK (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw p) (tableFrame (p.val%76)).highIn
  have e77b : E 77≤1 := boundE (77 : Fin 228)
  by_cases one77 : E 77=1
  · exact one77
  have e77zero : E 77=0 := one77_bit_zero (E 77) e77b one77
  exfalso
  have e76b : E 76≤1 := boundE (76 : Fin 228)
  have k76eq : K 76=(D 76+E 76)/10 := relK (76 : Fin 228)
  have k76one : K 76=1 :=
    one77_leading_carry (D 76) (E 76) (K 76) d76 e76b k76eq

  have row76three := split_three (R 76) (hw3 (76 : Fin 228))
  rw [a76,b76,c76] at row76three
  have edge76three := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76three
  rw [row76three] at edge76three
  have out77 := high_three (tableFrame 0) 14 14 5 9 1 5 10
    ((R 76).drop 3) (R 77) rfl rfl (hw3 (77 : Fin 228)) edge76three
  change highPairValue 14 14 1 ((5+(9+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 5 1 ((9+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue 5 9 1 (K 76)=coeff (R 77) 2 at out77
  rw [k76one] at out77
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=10 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.1.symm
  have c77 : coeff (R 77) 2=15 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.2.symm
  clear row76three edge76three out77

  have row76four := split_four (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76] at row76four
  change R 76=14::5::9::D 76::(R 76).drop 4 at row76four
  have edge76four := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76four
  rw [row76four] at edge76four
  have fourth77 := actual_high_value (tableFrame 0) [14,14,14,5]
    ((R 76).drop 4) ([10,10]++R 77) 9 (D 76) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 77) (hw (77 : Fin 228))) edge76four
  change D 76%10+(9+(D 76+E 76)/10)%10=D 77 at fourth77
  have q76 : (D 76+E 76)/10=1 := k76eq.symm.trans k76one
  rw [q76] at fourth77
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at fourth77
  have d77cases : D 77=0 ∨ D 77=1 := by
    rcases d76 with hd|hd
    · left
      simpa only [hd,Nat.reduceMod] using fourth77.symm
    · right
      simpa only [hd,Nat.reduceMod] using fourth77.symm
  have earlyBounds := one77_early_bounds (D 77) d77cases
  clear row76four edge76four fourth77
  have k77eq : K 77=(D 77+E 77)/10 := relK (77 : Fin 228)
  have k77zero : K 77=0 :=
    k77eq.trans (one77_small_sum (D 77) (E 77)
      (Nat.le_trans earlyBounds.1 (by decide : 1≤8)) e77b).1

  have row77three := split_three (R 77) (hw3 (77 : Fin 228))
  rw [a77,b77,c77] at row77three
  have edge77three := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77three
  rw [row77three] at edge77three
  have out78 := low_three (tableFrame 1) 10 10 10 15 1 1 2
    ((R 77).drop 3) (R 78) rfl rfl (hw3 (78 : Fin 228)) edge77three
  change lowJointValue 10 10 1 ((15+K 77)/10)=
      (coeff (R 78) 0,coeff (R 78) 1) ∧
    lowJointValue 10 15 1 (K 77)=
      (coeff (R 78) 1,coeff (R 78) 2) at out78
  rw [k77zero] at out78
  have a78 : coeff (R 78) 0=2 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out78.1).symm
  have b78 : coeff (R 78) 1=2 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.1).symm
  have c78 : coeff (R 78) 2=11 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out78.2).symm
  clear row77three edge77three out78

  have row77four := split_four (R 77) (hw (77 : Fin 228))
  rw [a77,b77,c77] at row77four
  change R 77=10::10::15::D 77::(R 77).drop 4 at row77four
  have edge77four := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77four
  rw [row77four] at edge77four
  have fourth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,10]
      ((R 77).drop 4) ([2,2]++R 78) 15 (D 77) 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 78) (hw (78 : Fin 228))) edge77four)
  change (D 77+1)%10+(D 77+E 77)%10=D 78 at fourth78
  have d78 : D 78=1+2*D 77 := by
    rcases d77cases with hd|hd <;> rw [hd,e77zero] at fourth78 <;>
      simpa only [hd,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] using fourth78.symm
  have d78b : D 78≤3 := by
    rw [d78]
    exact earlyBounds.2.1
  clear row77four edge77four fourth78
  have e78b : E 78≤1 := boundE (78 : Fin 228)
  have k78eq : K 78=(D 78+E 78)/10 := relK (78 : Fin 228)
  have k78zero : K 78=0 :=
    k78eq.trans (one77_small_sum (D 78) (E 78)
      (Nat.le_trans d78b (by decide : 3≤8)) e78b).1

  have row78three := split_three (R 78) (hw3 (78 : Fin 228))
  rw [a78,b78,c78] at row78three
  have edge78three := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78three
  rw [row78three] at edge78three
  have out79 := high_three (tableFrame 2) 2 2 2 11 0 2 4
    ((R 78).drop 3) (R 79) rfl rfl (hw3 (79 : Fin 228)) edge78three
  change highPairValue 2 2 0 ((2+(11+K 78)/10)/10)=coeff (R 79) 0 ∧
    highPairValue 2 2 0 ((11+K 78)/10)=coeff (R 79) 1 ∧
    highPairValue 2 11 0 (K 78)=coeff (R 79) 2 at out79
  rw [k78zero] at out79
  have a79 : coeff (R 79) 0=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.1.symm
  have b79 : coeff (R 79) 1=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.1.symm
  have c79 : coeff (R 79) 2=4 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.2.2.symm
  clear row78three edge78three out79

  have row78four := split_four (R 78) (hw (78 : Fin 228))
  rw [a78,b78,c78] at row78four
  change R 78=2::2::11::D 78::(R 78).drop 4 at row78four
  have edge78four := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78four
  rw [row78four] at edge78four
  have fourth79 := actual_high_value (tableFrame 2) [2,2,2,2]
    ((R 78).drop 4) ([4,4]++R 79) 11 (D 78) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 79) (hw (79 : Fin 228))) edge78four
  change (D 78+1)%10+(11+(D 78+E 78)/10)%10=D 79 at fourth79
  rw [←k78eq,k78zero] at fourth79
  simp only [Nat.reduceAdd,Nat.reduceMod] at fourth79
  have rem78 : (D 78+1)%10=D 78+1 :=
    (one77_small_sum (D 78) 1 (Nat.le_trans d78b (by decide : 3≤8))
      (by decide : 1≤1)).2
  rw [rem78] at fourth79
  have d79 : D 79=3+2*D 77 := one77_fourth79 (D 77) (D 78) (D 79) d78 fourth79
  have d79b : D 79≤5 := by
    rw [d79]
    exact earlyBounds.2.2
  clear row78four edge78four fourth79
  have e79b : E 79≤1 := boundE (79 : Fin 228)
  have k79eq : K 79=(D 79+E 79)/10 := relK (79 : Fin 228)
  have k79zero : K 79=0 :=
    k79eq.trans (one77_small_sum (D 79) (E 79)
      (Nat.le_trans d79b (by decide : 5≤8)) e79b).1

  have row79three := split_three (R 79) (hw3 (79 : Fin 228))
  rw [a79,b79,c79] at row79three
  have edge79three := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79three
  rw [row79three] at edge79three
  have out80 := low_three (tableFrame 3) 4 4 4 4 0 4 8
    ((R 79).drop 3) (R 80) rfl rfl (hw3 (80 : Fin 228)) edge79three
  change lowJointValue 4 4 0 ((4+K 79)/10)=
      (coeff (R 80) 0,coeff (R 80) 1) ∧
    lowJointValue 4 4 0 (K 79)=
      (coeff (R 80) 1,coeff (R 80) 2) at out80
  rw [k79zero] at out80
  have a80 : coeff (R 80) 0=8 := by
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out80.1).symm
  have b80 : coeff (R 80) 1=8 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.1).symm
  have c80 : coeff (R 80) 2=8 := by
    simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out80.2).symm
  clear row79three edge79three out80

  have row79four := split_four (R 79) (hw (79 : Fin 228))
  rw [a79,b79,c79] at row79four
  change R 79=4::4::4::D 79::(R 79).drop 4 at row79four
  have edge79four := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79four
  rw [row79four] at edge79four
  have fourth80 := congrArg Prod.snd
    (actual_low_value (tableFrame 3) [4,4,4,4]
      ((R 79).drop 4) ([8,8]++R 80) 4 (D 79) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 80) (hw (80 : Fin 228))) edge79four)
  change D 79%10+(D 79+E 79)%10=D 80 at fourth80
  have rem79a : D 79%10=D 79 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt d79b (by decide : 5<10))
  have rem79b : (D 79+E 79)%10=D 79+E 79 :=
    (one77_small_sum (D 79) (E 79)
      (Nat.le_trans d79b (by decide : 5≤8)) e79b).2
  rw [rem79a,rem79b] at fourth80
  have d80 : D 80=6+4*D 77+E 79 :=
    one77_fourth80 (D 77) (D 79) (E 79) (D 80) d79 fourth80
  clear row79four edge79four fourth80
  have e80b : E 80≤1 := boundE (80 : Fin 228)
  have k80b : K 80≤1 := boundK (80 : Fin 228)
  have k80eq : K 80=(D 80+E 80)/10 := relK (80 : Fin 228)
  have q80zero : (8+K 80)/10=0 :=
    (one77_small_sum 8 (K 80) (by decide : 8≤8) k80b).1

  have row80three := split_three (R 80) (hw3 (80 : Fin 228))
  rw [a80,b80,c80] at row80three
  have edge80three := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80three
  rw [row80three] at edge80three
  have out81 := high_three (tableFrame 4) 8 8 8 8 0 8 16
    ((R 80).drop 3) (R 81) rfl rfl (hw3 (81 : Fin 228)) edge80three
  change highPairValue 8 8 0 ((8+(8+K 80)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 8 0 ((8+K 80)/10)=coeff (R 81) 1 ∧
    highPairValue 8 8 0 (K 80)=coeff (R 81) 2 at out81
  have a81 : coeff (R 81) 0=16 := by
    simpa only [highPairValue,q80zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.1.symm
  have b81 : coeff (R 81) 1=16 := by
    simpa only [highPairValue,q80zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.1.symm
  have c81 : coeff (R 81) 2=16 := by
    simpa only [highPairValue,q80zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.2.symm
  clear row80three edge80three out81

  have row80four := split_four (R 80) (hw (80 : Fin 228))
  rw [a80,b80,c80] at row80four
  change R 80=8::8::8::D 80::(R 80).drop 4 at row80four
  have edge80four := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80four
  rw [row80four] at edge80four
  have fourth81 := actual_high_value (tableFrame 4) [8,8,8,8]
    ((R 80).drop 4) ([16,16]++R 81) 8 (D 80) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 81) (hw (81 : Fin 228))) edge80four
  change D 80%10+(8+(D 80+E 80)/10)%10=D 81 at fourth81
  rw [←k80eq] at fourth81
  have d81 : D 81=D 80%10+(8+K 80)%10 := fourth81.symm
  clear row80four edge80four fourth81
  have e81b : E 81≤1 := boundE (81 : Fin 228)
  have k81b : K 81≤1 := boundK (81 : Fin 228)
  have k81eq : K 81=(D 81+E 81)/10 := relK (81 : Fin 228)
  have arithmetic81 := one77_sixteen (K 81) k81b
  have q81one : (16+K 81)/10=1 := arithmetic81.1

  have row81three := split_three (R 81) (hw3 (81 : Fin 228))
  rw [a81,b81,c81] at row81three
  have edge81three := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81three
  rw [row81three] at edge81three
  have out82 := low_three (tableFrame 5) 16 16 16 16 1 7 14
    ((R 81).drop 3) (R 82) rfl rfl (hw3 (82 : Fin 228)) edge81three
  change lowJointValue 16 16 1 ((16+K 81)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 16 16 1 (K 81)=(coeff (R 82) 1,C 82) at out82
  have a82 : coeff (R 82) 0=14 := by
    simpa only [lowJointValue,q81one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out82.1).symm
  have b82 : coeff (R 82) 1=14 := by
    simpa only [lowJointValue,lowPairValue,q81one,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out82.1).symm
  have rem81 : (16+K 81)%10=6+K 81 := arithmetic81.2
  have c82 : C 82=13+K 81 := by
    have third82 := congrArg Prod.snd out82.2
    simp only [lowJointValue,lowPairValue,rem81,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third82
    exact one77_associate_sum 7 6 (K 81) (C 82) third82
  clear row81three edge81three out82

  have row81four := split_four (R 81) (hw (81 : Fin 228))
  rw [a81,b81,c81] at row81four
  change R 81=16::16::16::D 81::(R 81).drop 4 at row81four
  have edge81four := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81four
  rw [row81four] at edge81four
  have fourth82 := congrArg Prod.snd
    (actual_low_value (tableFrame 5) [16,16,16,16]
      ((R 81).drop 4) ([14,14]++R 82) 16 (D 81) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 82) (hw (82 : Fin 228))) edge81four)
  change (D 81+1)%10+(D 81+E 81)%10=D 82 at fourth82
  have d82 : D 82=(D 81+1)%10+(D 81+E 81)%10 := fourth82.symm
  clear row81four edge81four fourth82
  have e82b : E 82≤1 := boundE (82 : Fin 228)
  have k82b : K 82≤1 := boundK (82 : Fin 228)
  have k82eq : K 82=(D 82+E 82)/10 := relK (82 : Fin 228)
  have arithmetic82 := one77_thirteen (C 82) (K 81) (K 82) c82 k81b k82b
  have q82one : (C 82+K 82)/10=1 := arithmetic82.1

  have row82three := split_three (R 82) (hw3 (82 : Fin 228))
  rw [a82,b82] at row82three
  change R 82=14::14::C 82::(R 82).drop 3 at row82three
  have edge82three := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82three
  rw [row82three] at edge82three
  have out83 := high_three (tableFrame 6) 14 14 14 (C 82) 1 5 10
    ((R 82).drop 3) (R 83) rfl rfl (hw3 (83 : Fin 228)) edge82three
  change highPairValue 14 14 1 ((14+(C 82+K 82)/10)/10)=coeff (R 83) 0 ∧
    highPairValue 14 14 1 ((C 82+K 82)/10)=coeff (R 83) 1 ∧
    highPairValue 14 (C 82) 1 (K 82)=C 83 at out83
  have a83 : coeff (R 83) 0=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.1.symm
  have b83 : coeff (R 83) 1=10 := by
    simpa only [highPairValue,q82one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.2.1.symm
  have rem82 : (C 82+1)%10=4+K 81 := arithmetic82.2.1
  have c83 : C 83=9+K 81 := by
    have third83 := out83.2.2
    simp only [highPairValue,q82one,rem82,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third83
    exact one77_exchange_sum 4 (K 81) 5 (C 83) third83
  clear row82three edge82three out83

  have row82four := split_four (R 82) (hw (82 : Fin 228))
  rw [a82,b82] at row82four
  change R 82=14::14::C 82::D 82::(R 82).drop 4 at row82four
  have edge82four := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82four
  rw [row82four] at edge82four
  have fourth83 := actual_high_value (tableFrame 6) [14,14,14,14]
    ((R 82).drop 4) ([10,10]++R 83) (C 82) (D 82) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 83) (hw (83 : Fin 228))) edge82four
  change (D 82+(C 82+1)/10)%10+
    (C 82+(D 82+E 82)/10)%10=D 83 at fourth83
  have forward82 : (C 82+1)/10=1 := arithmetic82.2.2
  rw [forward82,←k82eq] at fourth83
  have d83 : D 83=(D 82+1)%10+(C 82+K 82)%10 := fourth83.symm
  clear row82four edge82four fourth83
  have small83 : D 83≤8 :=
    zero77_fourth83_small (D 77) (E 79) (E 80) (E 81) (E 82)
      (D 80) (K 80) (D 81) (K 81) (C 82) (D 82) (K 82) (D 83)
      d77cases e79b e80b e81b e82b d80 k80eq d81 k81eq c82 d82 k82eq d83
  have e83b : E 83≤1 := boundE (83 : Fin 228)
  have k83eq : K 83=(D 83+E 83)/10 := relK (83 : Fin 228)
  have k83zero : K 83=0 :=
    k83eq.trans (one77_small_sum (D 83) (E 83) small83 e83b).1

  have row83three := split_three (R 83) (hw3 (83 : Fin 228))
  rw [a83,b83] at row83three
  change R 83=10::10::C 83::(R 83).drop 3 at row83three
  have edge83three := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83three
  rw [row83three] at edge83three
  have target84 : 5<([2,2]++R (84 : Nat)).length :=
    padded_four_bound 2 (R 84) (hw (84 : Fin 228))
  have pair84 := actual_low_value (tableFrame 7) [10,10,10]
    ((R 83).drop 3) ([2,2]++R 84) 10 (C 83) 1 1 2 2
    rfl rfl (Nat.lt_trans (by decide : 3<5) target84) edge83three
  change lowJointValue 10 (C 83) 1 (K 83)=
    (coeff (R 84) 0,coeff (R 84) 1) at pair84
  rw [k83zero,c83] at pair84
  have cases81 : K 81=0 ∨ K 81=1 := one77_bit_cases (K 81) k81b
  rcases cases81 with zero81|one81
  · rw [zero81] at pair84
    have a84 : coeff (R 84) 0=1 := by
      simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.fst pair84).symm
    exact N76RightPhaseEightyFourHeadOneCut.right228_phase84_head_one_impossible
      R h hw3 a84
  · rw [one81] at pair84
    have a84 : coeff (R 84) 0=2 := by
      simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.fst pair84).symm
    have b84 : coeff (R 84) 1=1 := by
      simpa only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.snd pair84).symm
    exact N76RightPhaseEightyFourPrefix21Cut.right228_phase84_prefix21_impossible
      R h hw3 a84 b84

#print axioms right228_phase76_prefix1459_fourth1011_one77
end N76RightPhaseSeventySixPrefix1459Fourth1011One77
