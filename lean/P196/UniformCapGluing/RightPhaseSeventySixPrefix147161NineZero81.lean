import P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineZero80
import P196.UniformCapGluing.RightPhaseEightyOnePrefix1616111289NoOneSixth
import P196.UniformCapGluing.RightHighPairProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Thin original76 consequence of the exact saved zero80 bridge and original81
one-sixth obstruction. The actual80 high step fixes the six-prefix at81,
then the original81 drop6, drop5 and drop4 exits are all zero.
The existing original76--80 deduction is consumed without reproving it.
-/
namespace N76RightPhaseSeventySixPrefix147161NineZero81
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection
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

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have tail : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [tail,reverse_exit]

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem high_six
    (f : CapFrame) (u a b c d e x l digit v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 6≤Z.length)
    (he : Accept (rightFrame f l digit v)
      (u::u::a::b::c::d::e::x::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+(d+(e+(x+k)/10)/10)/10)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+(d+(e+(x+k)/10)/10)/10)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) ((d+(e+(x+k)/10)/10)/10)=coeff Z 2 ∧
    highPairValue c d (exitCarry [u,u,a,b] l) ((e+(x+k)/10)/10)=coeff Z 3 ∧
    highPairValue d e (exitCarry [u,u,a,b,c] l) ((x+k)/10)=coeff Z 4 ∧
    highPairValue e x (exitCarry [u,u,a,b,c,d] l) (k)=coeff Z 5 := by
  have bound : 7<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::d::e::x::T) ([v,v]++Z)
    u a l digit v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h0
  have h1 := actual_high_value f [u,u] (c::d::e::x::T) ([v,v]++Z)
    a b l digit v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h1
  have h2 := actual_high_value f [u,u,a] (d::e::x::T) ([v,v]++Z)
    b c l digit v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit] at h2
  have h3 := actual_high_value f [u,u,a,b] (e::x::T) ([v,v]++Z)
    c d l digit v 5 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length+1=0+5 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit] at h3
  have h4 := actual_high_value f [u,u,a,b,c] (x::T) ([v,v]++Z)
    d e l digit v 6 hh
    (by simpa only [hm] using (show ([u,u,a,b,c] : List Nat).length+1=0+6 from rfl))
    (by omega) he
  rw [reverse_exit] at h4
  have h5 := actual_high_value f [u,u,a,b,c,d] T ([v,v]++Z)
    e x l digit v 7 hh
    (by simpa only [hm] using (show ([u,u,a,b,c,d] : List Nat).length+1=0+7 from rfl))
    bound he
  exact ⟨h0,h1,h2,h3,h4,h5⟩

theorem right228_phase76_prefix147161_fifth77_nine_zero81
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7)
    (c76 : coeff (R 76) 2=16) (d76 : coeff (R 76) 3=1)
    (f77 : coeff (R 77) 4=9) :
    (∀ p : Fin 228,6≤(R p).length) ∧
    coeff (R 81) 0=16 ∧ coeff (R 81) 1=16 ∧
    coeff (R 81) 2=11 ∧ coeff (R 81) 3=12 ∧
    coeff (R 81) 4=8 ∧ coeff (R 81) 5=9 ∧
    exitCarry ((R 81).drop 5).reverse (tableFrame 5).highIn=0 ∧
    exitCarry ((R 81).drop 6).reverse (tableFrame 5).highIn=0 ∧
    exitCarry ((R 81).drop 4).reverse (tableFrame 5).highIn=0 ∧
    exitCarry ((R 81).drop 3).reverse (tableFrame 5).highIn=1 := by
  obtain ⟨hw6,a80,b80,c80,d80,f80,x80,_,i80⟩ :=
    N76RightPhaseSeventySixPrefix147161NineZero80.right228_phase76_prefix147161_fifth77_nine_zero80
      R h hw a76 b76 c76 d76 f77
  let I80 := exitCarry ((R 80).drop 6).reverse (tableFrame 4).highIn
  change I80=0 at i80
  have row80 := split_six (R 80) (hw6 (80 : Fin 228))
  rw [a80,b80,c80,d80,f80,x80] at row80
  have edge80 := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80
  rw [row80] at edge80
  have out81 := high_six (tableFrame 4) 8 8 17 12 18 9 9 0 8 16
    ((R 80).drop 6) (R 81) rfl rfl (hw6 (81 : Fin 228)) edge80
  change highPairValue 8 8 0 ((17+(12+(18+(9+(9+I80)/10)/10)/10)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 17 0 ((12+(18+(9+(9+I80)/10)/10)/10)/10)=coeff (R 81) 1 ∧
    highPairValue 17 12 0 ((18+(9+(9+I80)/10)/10)/10)=coeff (R 81) 2 ∧
    highPairValue 12 18 1 ((9+(9+I80)/10)/10)=coeff (R 81) 3 ∧
    highPairValue 18 9 1 ((9+I80)/10)=coeff (R 81) 4 ∧
    highPairValue 9 9 1 I80=coeff (R 81) 5 at out81
  have prefix81 : coeff (R 81) 0=16 ∧ coeff (R 81) 1=16 ∧
      coeff (R 81) 2=11 ∧ coeff (R 81) 3=12 ∧
      coeff (R 81) 4=8 ∧ coeff (R 81) 5=9 := by
    rw [i80] at out81
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at out81
    omega
  obtain ⟨a81,b81,c81,d81,f81,x81⟩ := prefix81
  let I81 := exitCarry ((R 81).drop 6).reverse (tableFrame 5).highIn
  let G81 := exitCarry ((R 81).drop 5).reverse (tableFrame 5).highIn
  let E81 := exitCarry ((R 81).drop 4).reverse (tableFrame 5).highIn
  let K81 := exitCarry ((R 81).drop 3).reverse (tableFrame 5).highIn
  have i81bound : I81≤1 := actual_suffix_bound R h (81 : Fin 228) 6
  have i81 : I81=0 := by
    apply Classical.byContradiction
    intro hn
    have one : I81=1 := by omega
    exact N76RightPhaseEightyOnePrefix1616111289NoOneSixth.right228_phase81_prefix1616111289_one_sixth_impossible
      R h hw6 a81 b81 c81 d81 f81 x81 one
  have g81rel := sixth_exit (R 81) (hw6 (81 : Fin 228)) (tableFrame 5).highIn
  change G81=(coeff (R 81) 5+I81)/10 at g81rel
  have g81 : G81=0 := by rw [x81,i81] at g81rel; omega
  have hw5 : 5≤(R 81).length := Nat.le_trans (by decide : 5≤6) (hw6 (81 : Fin 228))
  have e81rel := fifth_exit (R 81) hw5 (tableFrame 5).highIn
  change E81=(coeff (R 81) 4+G81)/10 at e81rel
  have e81 : E81=0 := by rw [f81,g81] at e81rel; omega
  have k81rel := fourth_exit (R 81) (hw (81 : Fin 228)) (tableFrame 5).highIn
  change K81=(coeff (R 81) 3+E81)/10 at k81rel
  have k81 : K81=1 := by rw [d81,e81] at k81rel; omega
  exact ⟨hw6,a81,b81,c81,d81,f81,x81,g81,i81,e81,k81⟩

#print axioms right228_phase76_prefix147161_fifth77_nine_zero81
end N76RightPhaseSeventySixPrefix147161NineZero81
