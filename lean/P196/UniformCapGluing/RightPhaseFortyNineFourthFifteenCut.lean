import P196.UniformCapGluing.RightPhaseFortyNineFourthLateCarryOptions
import P196.UniformCapGluing.RightPhaseFiftySevenThirdSevenCarry

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original phase49[8,14,9] branch cannot have its actual fourth
coefficient at phase53 equal to15. The proof keeps the original
high48/low49/high50/low51/high52 and moving53 frames, then uses the
actual55--57 third7 carry restriction. Width5 and width6 are derived
from actual zero-inlet exits; the remaining tails may be empty.
Copied support declarations receive zero repeated mathematical credit.
No native acceptance, new frozen selection, or whole P196 claim.
-/
namespace N76RightPhaseFortyNineFourthFifteenCut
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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem accepted_right_length
    (f : CapFrame) (l d v : Nat) (Q Z : List Nat)
    (hf : Shape f) (hcap : Accept (rightFrame f l d v) Q Z) :
    Q.length=Z.length := by
  have lo : (loPad (rightFrame f l d v) Q).length=1 := by
    unfold loPad
    split
    · exact hf.lowHead0
    · exact hf.lowHead1
  have hi : (hiPad (rightFrame f l d v) Q).length=f.highLeft0.length := by
    simp only [hiPad,rightFrame,ite_self,List.length_replicate]
  have ending : (endPad (rightFrame f l d v) Q).length=f.highRight0.length := by
    unfold endPad
    split
    · rfl
    · exact hf.highRight
  have lowLength : (lowOperand (rightFrame f l d v) Q).length=Q.length+1 := by
    simp only [lowOperand,List.length_append,digits_length,lo]
  have highLength : (highOperand (rightFrame f l d v) Q).length=Q.length+1 := by
    simp only [highOperand,List.length_append,List.length_reverse,digits_length,hi,ending]
    have hs := hf.highSum
    omega
  have targetLength :
      ((rightFrame f l d v).targetLeft++Z++(rightFrame f l d v).targetRight).length=
        Z.length+1 := by
    simp only [rightFrame,List.length_append,List.length_replicate]
    have hs := hf.targetSum
    omega
  have lengths := congrArg List.length hcap.2.2.1
  simp only [frameWindow_operands,List.length_zipWith,lowLength,highLength,
    Nat.min_eq_left (Nat.le_refl (Q.length+1)),targetLength] at lengths
  omega

private theorem actual_row_step_length
    (R : Nat → List Nat) (h : Right228 R 0) (t : Nat) (ht : t<228) :
    (R t).length=(R ((t+1)%228)).length := by
  have lengths := accepted_right_length (tableFrame (t%76))
    (sixCarry 0 t) (sixDigit 0 t) (sixValue 0 ((t+1)%228))
    ([sixValue 0 t,sixValue 0 t]++R t)
    ([sixValue 0 ((t+1)%228),sixValue 0 ((t+1)%228)]++R ((t+1)%228))
    (table_shape _ (Nat.mod_lt _ (by decide))) (h t ht)
  simp only [List.length_append,List.length_cons,List.length_nil] at lengths
  omega

private theorem actual_row_length
    (R : Nat → List Nat) (h : Right228 R 0) :
    ∀ t : Nat,t<228 → (R t).length=(R 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht0 : t<228 := by omega
    have step := actual_row_step_length R h t ht0
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt ht
    rw [hm] at step
    exact step.symm.trans (ih ht0)

private theorem zero_inlet_one_forces_width
    (V : List Nat) (j : Nat) (one : exitCarry (V.drop j).reverse 0=1) :
    j+1≤V.length := by
  by_cases enough : j+1≤V.length
  · exact enough
  · have len : (V.drop j).length=0 := by
      simp only [List.length_drop]
      omega
    have empty : V.drop j=[] := List.length_eq_zero_iff.mp len
    rw [empty] at one
    change 0=1 at one
    omega

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem five_bounds
    (R : Nat → List Nat) (h : Right228 R 0) (p : Fin 228)
    (hw : 5≤(R p).length) :
    coeff (R p) 0≤18 ∧ coeff (R p) 1≤18 ∧ coeff (R p) 2≤18 ∧
      coeff (R p) 3≤18 ∧ coeff (R p) 4≤18 := by
  have row := split_five (R p) hw
  have hb : bounded (R p) := by
    intro x hx
    exact (h p p.isLt).1 x (by simp [hx])
  rw [row] at hb
  exact ⟨hb _ (by simp),hb _ (by simp),hb _ (by simp),
    hb _ (by simp),hb _ (by simp)⟩

private theorem quotient_bound
    (a k : Nat) (ha : a≤18) (hk : k≤1) : (a+k)/10≤1 := by omega

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem high48_first_cases
    (a k : Nat) (ha : a≤18) (hk : k≤1)
    (he : highPairValue 2 a 0 k=8) : a=6 ∨ a=15 := by
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at he
  have q : (a+k)/10≤1 := by omega
  have small : (2+(a+k)/10)%10=2+(a+k)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [small] at he
  omega

private theorem high48_second_cases
    (a b k : Nat) (ha : a=6 ∨ a=15) (hb : b≤18) (hk : k≤1)
    (he : highPairValue a b 0 k=14) : b=8 ∨ b=17 := by
  rcases ha with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at he <;>
    omega

private theorem high48_third_cases
    (a b c k : Nat) (ha : a=6 ∨ a=15) (hb : b=8 ∨ b=17)
    (hc : c≤18) (hk : k≤1)
    (he : highPairValue b c (a/10) k=9) : c=1 ∨ c=10 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at he <;>
    omega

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

private theorem sixth_exit
    (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have row := split_six V hv
  have suffix : V.drop 5=coeff V 5::V.drop 6 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem prefixed_six_length
    (V : List Nat) (a b : Nat) (hv : 6≤V.length) :
    7<([a,b]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem actual54_pair26_next_pair
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6) :
    coeff (R 55) 0=4 ∧ coeff (R 55) 1=8 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have row54 := split_three (R 54) (hw (54 : Fin 228))
  rw [a54,b54] at row54
  change R 54=2::6::C 54::S 54 at row54
  have c54bound : C 54≤18 :=
    (h 54 (by decide)).1 (C 54) (by rw [row54]; simp)
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have out55 := high_three (tableFrame 54) 2 2 6 (C 54) 0 2 4
    (S 54) (R 55) rfl rfl (hw (55 : Fin 228)) edge54
  change
    highPairValue 2 2 0 ((6+(C 54+K 54)/10)/10)=coeff (R 55) 0 ∧
    highPairValue 2 6 0 ((C 54+K 54)/10)=coeff (R 55) 1 ∧
    highPairValue 6 (C 54) 0 (K 54)=C 55 at out55
  have q54bound : (C 54+K 54)/10≤1 := by omega
  have outer54 : (6+(C 54+K 54)/10)/10=0 := by omega
  have a55 : coeff (R 55) 0=4 := by
    simpa only [outer54,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.1.symm
  have b55 : coeff (R 55) 1=8 := by
    simpa only [highPairValue,outer54,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.2.1.symm
  exact ⟨a55,b55⟩

private theorem zero_inlet_width_all
    (R : Nat → List Nat) (h : Right228 R 0) (t j : Nat)
    (ht : t<228) (one : exitCarry ((R t).drop j).reverse 0=1) :
    ∀ p : Fin 228,j+1≤(R p).length := by
  have own := zero_inlet_one_forces_width (R t) j one
  intro p
  have localLength := actual_row_length R h p p.isLt
  have sourceLength := actual_row_length R h t ht
  omega

private theorem fourth15_predecessor
    (d e x y k : Nat) (he : e≤1) (hx : x≤18) (hy : y≤1)
    (hk : k=(x+y)/10) (hid : x+1=2*d+e)
    (hvalue : 15=(x+1)%10+6+k) :
    (d=4 ∧ e=1 ∧ x=8 ∧ k=0) ∨
      (d=9 ∧ e=0 ∧ x=17 ∧ k=1) := by
  have kb : k≤1 := by omega
  have kc : k=0 ∨ k=1 := by omega
  rcases kc with zero|one
  · left
    have dx : x=8 := by omega
    have dd : d=4 := by omega
    have ee : e=1 := by omega
    exact ⟨dd,ee,dx,zero⟩
  · right
    have dx : x=17 := by omega
    have dd : d=9 := by omega
    have ee : e=0 := by omega
    exact ⟨dd,ee,dx,one⟩

private theorem high54_fourth_twelve_upper
    (d e v : Nat) (hd : d≤18) (he : e≤1)
    (eq : highPairValue 12 d 0 e=v) : v≤12 := by
  have q : (d+e)/10≤1 := by omega
  have right : (12+(d+e)/10)%10=2+(d+e)/10 := by omega
  have left : (d+1)%10<10 := Nat.mod_lt _ (by decide)
  simp only [highPairValue,right,Nat.reduceAdd,Nat.reduceDiv] at eq
  omega

private theorem high56_from_large_fourth55
    (d e x y z : Nat) (hd : 10≤d ∧ d≤12)
    (he : e≤1) (hy : y≤1)
    (low : d%10+(d+e)%10=x)
    (high : highPairValue 9 x 1 y=z) :
    (x+y)/10=0 ∧ 10≤z := by
  have remD : d%10=d-10 := by omega
  have remE : (d+e)%10=d+e-10 := by omega
  rw [remD,remE] at low
  have xb : x≤5 := by omega
  have q : (x+y)/10=0 := by omega
  have rem : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  simp only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,rem] at high
  exact ⟨q,by omega⟩

private theorem fifth53_from_fourth55_nine
    (f g d e k : Nat) (hf : f≤18) (hg : g≤1)
    (hd : d≤18) (he : e≤1) (hk : k=(d+e)/10)
    (one : (f+g)/10=1)
    (low : (f+1)%10+(f+g)%10=d)
    (high : highPairValue 12 d 0 e=9) :
    (f=12 ∧ g=1) ∨ (f=17 ∧ g=0) := by
  have kb : k≤1 := by omega
  have rem : (12+k)%10=2+k := by omega
  change (d+1)%10+(12+(d+e)/10)%10=9 at high
  rw [← hk,rem] at high
  have dc : d=6 ∨ d=15 := by omega
  rcases dc with six|fifteen
  · left
    have ff : f=12 := by omega
    have gg : g=1 := by omega
    exact ⟨ff,gg⟩
  · right
    have ff : f=17 := by omega
    have gg : g=0 := by omega
    exact ⟨ff,gg⟩

private theorem high48_fourth_one
    (c d l e : Nat) (hc : c=1 ∨ c=10)
    (hd : d≤18) (hl : l≤1) (he : e≤1)
    (eq : highPairValue c d l e=1) :
    d=0 ∨ (d=9 ∧ e=1) := by
  have qb := quotient_bound d e hd he
  rcases hc with rfl|rfl
  · have left : (1+l)/10=0 := by omega
    have right : (1+(d+e)/10)%10=1+(d+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,left,right,Nat.add_zero] at eq
    exact Or.inl (by omega)
  · have left : (10+l)/10=1 := by omega
    have right : (10+(d+e)/10)%10=(d+e)/10 := by omega
    simp only [highPairValue,left,right] at eq
    by_cases zero : d=0
    · exact Or.inl zero
    · have nine : d=9 := by omega
      have one : e=1 := by omega
      exact Or.inr ⟨nine,one⟩

private theorem high48_fifth_upper_ten
    (d f l g v : Nat) (hf : f≤18) (hl : l≤1) (hg : g≤1)
    (hd : d=0 ∨ (d=9 ∧ (f+g)/10=1))
    (eq : highPairValue d f l g=v) : v≤10 := by
  have qb := quotient_bound f g hf hg
  rcases hd with zero|⟨nine,one⟩
  · rw [zero] at eq
    have lo : (0+l)/10=0 := by omega
    have hi : (0+(f+g)/10)%10=(f+g)/10 := by omega
    have rem : f%10<10 := Nat.mod_lt _ (by decide)
    simp only [highPairValue,lo,hi,Nat.add_zero] at eq
    omega
  · rw [nine] at eq
    have rem : (f+(9+l)/10)%10<10 := Nat.mod_lt _ (by decide)
    simp only [highPairValue,one,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at eq
    omega

private theorem low49_fourth_four
    (d e : Nat) (he : e≤1) (zero : (d+e)/10=0)
    (eq : (d+1)%10+(d+e)%10=4) : d=1 ∧ e=1 := by
  constructor <;> omega

private theorem fourth50_nine_fifth_impossible
    (f50 f51 f52 f53 g50 g51 g52 : Nat) (b52 : g52≤1)
    (zero50 : (9+(f50+g50)/10)/10=0)
    (zero51 : (f51+g51)/10=0)
    (eq50 : highPairValue 9 f50 0 g50=f51)
    (eq51 : (f51+1)%10+(f51+g51)%10=f52)
    (eq52 : highPairValue 17 f52 1 g52=f53)
    (lower : 12≤f53) : False := by
  have q50 : (f50+g50)/10=0 := by omega
  have small50 : f50≤9 := by omega
  have rem50 : f50%10=f50 := Nat.mod_eq_of_lt (by omega)
  simp only [highPairValue,q50,rem50,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero] at eq50
  have f51nine : f51=9 := by omega
  have g51zero : g51=0 := by omega
  rw [f51nine,g51zero] at eq51
  have f52nine : f52=9 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using eq51.symm
  rw [f52nine] at eq52
  have gc : g52=0 ∨ g52=1 := by omega
  rcases gc with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] at eq52 <;> omega

private theorem low49_one_high50_four
    (f49 f50 f51 g49 g50 g51 : Nat)
    (fb : f49≤10) (b49 : g49≤1) (b50 : g50≤1) (b51 : g51≤1)
    (one49 : (f49+g49)/10=1) (one51 : (f51+g51)/10=1)
    (low : f49%10+(f49+g49)%10=f50)
    (high : highPairValue 4 f50 0 g50=f51) :
    f49=9 ∧ g49=1 ∧ f50=9 := by
  by_cases nine : f49=9
  · have one : g49=1 := by omega
    rw [nine,one] at low
    have value : f50=9 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using low.symm
    exact ⟨nine,one,value⟩
  · have ten : f49=10 := by omega
    rw [ten] at low
    have rem : (10+g49)%10=g49 := by omega
    simp only [Nat.reduceMod,rem,Nat.zero_add] at low
    have small : f50≤1 := by omega
    have q : (f50+g50)/10=0 := by omega
    have r : f50%10=f50 := Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,q,r,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at high
    omega

private theorem fifth50_to53_fixed
    (f51 f52 f53 g50 g51 g52 g53 : Nat)
    (b50 : g50≤1) (b51 : g51≤1) (b52 : g52≤1)
    (eq50 : highPairValue 4 9 0 g50=f51)
    (eq51 : (f51+1)%10+(f51+g51)%10=f52)
    (eq52 : highPairValue 8 f52 1 g52=f53)
    (options : (f53=12 ∧ g53=1) ∨ (f53=17 ∧ g53=0)) :
    f51=14 ∧ g51=0 ∧ f52=9 ∧ g52=0 ∧ f53=17 ∧ g53=0 := by
  have c50 : g50=0 ∨ g50=1 := by omega
  have c51 : g51=0 ∨ g51=1 := by omega
  have c52 : g52=0 ∨ g52=1 := by omega
  rcases c50 with rfl|rfl <;> rcases c51 with rfl|rfl <;>
    rcases c52 with rfl|rfl
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eq50
  all_goals subst f51
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at eq51
  all_goals subst f52
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eq52
  all_goals subst f53
  all_goals
    first
    | exact ⟨rfl,rfl,rfl,rfl,rfl,by omega⟩
    | omega

private theorem low51_high52_zero_impossible
    (x y z i j k : Nat)
    (zero51 : (x+i)/10=0) (zero52 : (y+j)/10=0)
    (zero53 : (z+k)/10=0)
    (low : (x+1)%10+(x+i)%10=y)
    (high : highPairValue 9 y 0 j=z) : False := by
  have positive : 1≤y := by omega
  have rem : y%10=y := Nat.mod_eq_of_lt (by omega)
  simp only [highPairValue,zero52,rem,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero] at high
  omega

private theorem actual_fifteen_late_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a53 : coeff (R 53) 0=10) (b53 : coeff (R 53) 1=10)
    (c53 : coeff (R 53) 2=12) (d53 : coeff (R 53) 3=15)
    (one53 : exitCarry ((R 53).drop 4).reverse (tableFrame 53).highIn=1)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=12) (c55 : coeff (R 55) 2=9)
    (one55 : exitCarry ((R 55).drop 3).reverse (tableFrame 55).highIn=1) :
    (coeff (R 53) 4=12 ∧
      exitCarry ((R 53).drop 5).reverse (tableFrame 53).highIn=1) ∨
    (coeff (R 53) 4=17 ∧
      exitCarry ((R 53).drop 5).reverse (tableFrame 53).highIn=0) := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let S := fun t : Nat => (R t).drop 3
  let T := fun t : Nat => (R t).drop 4
  let U := fun t : Nat => (R t).drop 5
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  change E 53=1 at one53
  change K 55=1 at one55
  change (F 53=12 ∧ G 53=1) ∨ (F 53=17 ∧ G 53=0)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    (by decide : 3≤5).trans (hw5 p)
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    (by decide : 4≤5).trans (hw5 p)
  have d54b : D 54≤18 := (five_bounds R h 54 (hw5 54)).2.2.2.1
  have f53b : F 53≤18 := (five_bounds R h 53 (hw5 53)).2.2.2.2
  have e54b : E 54≤1 := actual_suffix_bound R h (54 : Fin 228) 4
  have e55b : E 55≤1 := actual_suffix_bound R h (55 : Fin 228) 4
  have e56b : E 56≤1 := actual_suffix_bound R h (56 : Fin 228) 4
  have g53b : G 53≤1 := actual_suffix_bound R h (53 : Fin 228) 5
  have rel54 : K 54=(D 54+E 54)/10 :=
    fourth_exit (R 54) (hw4 54) (tableFrame 54).highIn
  have rel55 : K 55=(D 55+E 55)/10 :=
    fourth_exit (R 55) (hw4 55) (tableFrame 55).highIn
  have rel56 : K 56=(D 56+E 56)/10 :=
    fourth_exit (R 56) (hw4 56) (tableFrame 56).highIn
  have rel57 : K 57=(D 57+E 57)/10 :=
    fourth_exit (R 57) (hw4 57) (tableFrame 57).highIn
  have target55 : 6<([4,4]++R (55 : Nat)).length :=
    padded_five_bound 4 (R 55) (hw5 55)
  have target56 : 6<([8,8]++R (56 : Nat)).length :=
    padded_five_bound 8 (R 56) (hw5 56)
  have target57 : 6<([16,16]++R (57 : Nat)).length :=
    padded_five_bound 16 (R 57) (hw5 57)
  obtain ⟨a55,b55⟩ := actual54_pair26_next_pair R h hw3 a54 b54

  have row54 := split_four (R 54) (hw4 54)
  rw [a54,b54,c54] at row54
  change R 54=2::6::12::D 54::T 54 at row54
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have fourth55 := actual_high_value (tableFrame 54) [2,2,2,6] (T 54)
    ([4,4]++R 55) 12 (D 54) 0 2 4 5 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target55) edge54
  change highPairValue 12 (D 54) 0 (E 54)=D 55 at fourth55
  have d55upper : D 55≤12 :=
    high54_fourth_twelve_upper (D 54) (E 54) (D 55) d54b e54b fourth55
  have d55lower : 9≤D 55 := by omega

  have row55three := split_three (R 55) (hw3 55)
  rw [a55,b55,c55] at row55three
  change R 55=4::8::9::S 55 at row55three
  have edge55three := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55three
  rw [row55three] at edge55three
  have out56 := low_three (tableFrame 55) 4 4 8 9 0 4 8
    (S 55) (R 56) rfl rfl (hw3 56) edge55three
  change lowJointValue 4 8 0 ((9+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 8 9 0 (K 55)=(coeff (R 56) 1,coeff (R 56) 2) at out56
  rw [one55] at out56
  change (8,17)=(coeff (R 56) 0,coeff (R 56) 1) ∧
    (17,9)=(coeff (R 56) 1,coeff (R 56) 2) at out56
  have a56 : coeff (R 56) 0=8 := (congrArg Prod.fst out56.1).symm
  have b56 : coeff (R 56) 1=17 := (congrArg Prod.snd out56.1).symm
  have c56 : coeff (R 56) 2=9 := (congrArg Prod.snd out56.2).symm
  clear edge55three out56 row55three

  have row55four := split_four (R 55) (hw4 55)
  rw [a55,b55,c55] at row55four
  change R 55=4::8::9::D 55::T 55 at row55four
  have edge55four := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55four
  rw [row55four] at edge55four
  have fourth56 := congrArg Prod.snd (actual_low_value (tableFrame 55)
    [4,4,4,8] (T 55) ([8,8]++R 56) 9 (D 55) 0 4 8 4 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target56) edge55four)
  change (D 55)%10+(D 55+E 55)%10=D 56 at fourth56
  have row56four := split_four (R 56) (hw4 56)
  rw [a56,b56,c56] at row56four
  change R 56=8::17::9::D 56::T 56 at row56four
  have edge56four := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56four
  rw [row56four] at edge56four
  have fourth57 := actual_high_value (tableFrame 56) [8,8,8,17] (T 56)
    ([16,16]++R 57) 9 (D 56) 0 8 16 5 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target57) edge56four
  change highPairValue 9 (D 56) 1 (E 56)=D 57 at fourth57

  have d55nine : D 55=9 := by
    by_cases nine : D 55=9
    · exact nine
    · have large : 10≤D 55 ∧ D 55≤12 := by omega
      have forced := high56_from_large_fourth55 (D 55) (E 55)
        (D 56) (E 56) (D 57) large e55b e56b fourth56 fourth57
      have zero56 : K 56=0 := rel56.trans forced.1
      have row56three := split_three (R 56) (hw3 56)
      rw [a56,b56,c56] at row56three
      change R 56=8::17::9::S 56 at row56three
      have edge56three := h 56 (by decide)
      change Accept (rightFrame (tableFrame 56) 0 8 16)
        ([8,8]++R 56) ([16,16]++R 57) at edge56three
      rw [row56three] at edge56three
      have out57 := high_three (tableFrame 56) 8 8 17 9 0 8 16
        (S 56) (R 57) rfl rfl (hw3 57) edge56three
      change highPairValue 8 8 0 ((17+(9+K 56)/10)/10)=coeff (R 57) 0 ∧
        highPairValue 8 17 0 ((9+K 56)/10)=coeff (R 57) 1 ∧
        highPairValue 17 9 0 (K 56)=coeff (R 57) 2 at out57
      rw [zero56] at out57
      change 16=coeff (R 57) 0 ∧ 16=coeff (R 57) 1 ∧
        7=coeff (R 57) 2 at out57
      have zero57 : K 57=0 :=
        N76RightPhaseFiftySevenThirdSevenCarry.right228_phase57_prefix16167_actual_carry_zero
          R h hw3 out57.1.symm out57.2.1.symm out57.2.2.symm
      have lower : 10≤D 57 := forced.2
      rw [rel57] at zero57
      omega

  have row53 := split_five (R 53) (hw5 53)
  rw [a53,b53,c53,d53] at row53
  change R 53=10::10::12::15::F 53::U 53 at row53
  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53] at edge53
  have target54 : 6<([2,2]++R (54 : Nat)).length :=
    padded_five_bound 2 (R 54) (hw5 54)
  have fourth54 := congrArg Prod.snd (actual_low_value (tableFrame 53)
    [10,10,10,10,12] (U 53) ([2,2]++R 54)
    15 (F 53) 1 1 2 4 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target54) edge53)
  change (F 53+1)%10+(F 53+G 53)%10=D 54 at fourth54
  have rel53 : E 53=(F 53+G 53)/10 :=
    fifth_exit (R 53) (hw5 53) (tableFrame 53).highIn
  have carry53 : (F 53+G 53)/10=1 := rel53.symm.trans one53
  rw [d55nine] at fourth55
  exact fifth53_from_fourth55_nine (F 53) (G 53) (D 54) (E 54) (K 54)
    f53b g53b d54b e54b rel54 carry53 fourth54 fourth55

private theorem actual48_fifth_upper_from_fourth_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d49 : coeff (R 49) 3=1) :
    coeff (R 49) 4≤10 := by
  let A := fun p : Nat => coeff (R p) 0
  let B := fun p : Nat => coeff (R p) 1
  let C := fun p : Nat => coeff (R p) 2
  let D := fun p : Nat => coeff (R p) 3
  let F := fun p : Nat => coeff (R p) 4
  let K := fun p j : Nat =>
    exitCarry ((R p).drop j).reverse (tableFrame p).highIn
  change D 49=1 at d49
  have long48 : 5≤(R (48 : Nat)).length := hw5 48
  have long49 : 5≤(R (49 : Nat)).length := hw5 49
  have target49 : 6<([4,4]++R (49 : Nat)).length :=
    padded_five_bound 4 (R 49) long49
  obtain ⟨a48b,b48b,c48b,d48b,f48b⟩ :=
    five_bounds R h (48 : Fin 228) long48
  change A 48≤18 at a48b
  change B 48≤18 at b48b
  change C 48≤18 at c48b
  change D 48≤18 at d48b
  change F 48≤18 at f48b
  have k483b : K 48 3≤1 := actual_suffix_bound R h (48 : Fin 228) 3
  have k484b : K 48 4≤1 := actual_suffix_bound R h (48 : Fin 228) 4
  have k485b : K 48 5≤1 := actual_suffix_bound R h (48 : Fin 228) 5
  have row48three := split_three (R 48) ((by decide : 3≤5).trans long48)
  change R 48=A 48::B 48::C 48::(R 48).drop 3 at row48three
  have edge48three := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48three
  rw [row48three] at edge48three
  have out48 := high_three (tableFrame 48) 2 (A 48) (B 48) (C 48)
    0 2 4 ((R 48).drop 3) (R 49) rfl rfl
    ((by decide : 3≤5).trans long49) edge48three
  have first48 := out48.1
  have second48 := out48.2.1
  have third48 := out48.2.2
  change highPairValue 2 (A 48) 0
    ((B 48+(C 48+K 48 3)/10)/10)=coeff (R 49) 0 at first48
  change highPairValue (A 48) (B 48) 0
    ((C 48+K 48 3)/10)=coeff (R 49) 1 at second48
  change highPairValue (B 48) (C 48) (A 48/10)
    (K 48 3)=coeff (R 49) 2 at third48
  rw [a49] at first48
  rw [b49] at second48
  rw [c49] at third48
  have q482b := quotient_bound (C 48) (K 48 3) c48b k483b
  have q481b := quotient_bound (B 48) ((C 48+K 48 3)/10) b48b q482b
  have a48cases := high48_first_cases (A 48)
    ((B 48+(C 48+K 48 3)/10)/10) a48b q481b first48
  have b48cases := high48_second_cases (A 48) (B 48)
    ((C 48+K 48 3)/10) a48cases b48b q482b second48
  have c48cases := high48_third_cases (A 48) (B 48) (C 48)
    (K 48 3) a48cases b48cases c48b k483b third48
  clear out48 edge48three first48 second48 third48 q481b q482b

  have row48four := split_four (R 48) ((by decide : 4≤5).trans long48)
  change R 48=A 48::B 48::C 48::D 48::(R 48).drop 4 at row48four
  have edge48four := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48four
  rw [row48four] at edge48four
  have fourth48 := actual_high_value (tableFrame 48)
    [2,2,A 48,B 48] ((R 48).drop 4) ([4,4]++R 49)
    (C 48) (D 48) 0 2 4 5 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target49) edge48four
  change highPairValue (C 48) (D 48)
    (exitCarry [2,2,A 48,B 48] 0) (K 48 4)=D 49 at fourth48
  rw [d49] at fourth48
  have low48four : exitCarry [2,2,A 48,B 48] 0≤1 := by
    rcases a48cases with ha|ha <;> rcases b48cases with hb|hb <;>
      simp only [ha,hb,exitCarry,Nat.reduceAdd,Nat.reduceDiv] <;> decide
  have d48cases := high48_fourth_one
    (C 48) (D 48) (exitCarry [2,2,A 48,B 48] 0) (K 48 4)
    c48cases d48b low48four k484b fourth48
  have rel48 : K 48 4=(F 48+K 48 5)/10 :=
    fifth_exit (R 48) long48 (tableFrame 48).highIn
  have d48correlated :
      D 48=0 ∨ (D 48=9 ∧ (F 48+K 48 5)/10=1) := by
    rcases d48cases with zero|⟨nine,one⟩
    · exact Or.inl zero
    · exact Or.inr ⟨nine,rel48.symm.trans one⟩
  have row48five := split_five (R 48) long48
  change R 48=A 48::B 48::C 48::D 48::F 48::(R 48).drop 5 at row48five
  have edge48five := h 48 (by decide)
  change Accept (rightFrame (tableFrame 48) 0 2 4)
    ([2,2]++R 48) ([4,4]++R 49) at edge48five
  rw [row48five] at edge48five
  have fifth48 := actual_high_value (tableFrame 48)
    [2,2,A 48,B 48,C 48] ((R 48).drop 5) ([4,4]++R 49)
    (D 48) (F 48) 0 2 4 6 rfl rfl target49 edge48five
  change highPairValue (D 48) (F 48)
    (exitCarry [2,2,A 48,B 48,C 48] 0) (K 48 5)=F 49 at fifth48
  have low48five : exitCarry [2,2,A 48,B 48,C 48] 0≤1 := by
    rcases a48cases with ha|ha <;> rcases b48cases with hb|hb <;>
      rcases c48cases with hc|hc <;>
      simp only [ha,hb,hc,exitCarry,Nat.reduceAdd,Nat.reduceDiv] <;> decide
  exact high48_fifth_upper_ten (D 48) (F 48)
    (exitCarry [2,2,A 48,B 48,C 48] 0) (K 48 5) (F 49)
    f48b low48five k485b d48correlated fifth48

/-- The actual fourth coefficient at original53 cannot be15 in the original49[8,14,9] branch. -/
theorem right228_phase49_fourth53_fifteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=15) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let T := fun t : Nat => (R t).drop 4
  let U := fun t : Nat => (R t).drop 5
  let K := fun t : Nat => exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  change D 53=15 at d53
  have late := N76RightPhaseFortyNineFourthLateCarryOptions.right228_phase49_prefix8149_late_fourth_carry_options
    R h hw a49 b49 c49
  have e53one : E 53=1 := late.2.2.2 d53
  have original53one : exitCarry ((R 53).drop 4).reverse 0=1 := e53one
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    zero_inlet_width_all R h 53 4 (by decide) original53one
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    (by decide : 4≤5).trans (hw5 p)

  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip
      R h hw a49 b49 c49 with
    ⟨⟨zero49,zero50,_one51,_oneK53⟩,⟨a50,b50,c50⟩,
      ⟨a51,b51,c51⟩,⟨a52,b52,c52⟩,⟨a53,b53,c53⟩,
      ⟨a54,b54⟩,⟨d50positive,d50upper,d51eq⟩,_oldWidths⟩
  change K 49=0 at zero49
  change K 50=0 at zero50
  change D 51=D 50+9 at d51eq
  change 1≤D 50 at d50positive
  change D 50≤9 at d50upper
  rcases N76RightPhaseFortyNinePrefix8149FourthOptions.right228_phase49_prefix8149_fourth_options
      R h hw a49 b49 c49 with
    ⟨_options50,_two,_range52,_lower53,⟨q55,_lower55⟩,
      ⟨d52eq,d53eq⟩,⟨c54eq,c55eq⟩,_widths52⟩
  change (C 55+K 55)/10=1 at q55
  change D 52+1=2*D 50+E 51 at d52eq
  change D 53=(D 52+1)%10+6+K 52 at d53eq
  change (D 53+1)%10+(D 53+E 53)%10=C 54 at c54eq
  change C 54%10+(6+(C 54+K 54)/10)%10=C 55 at c55eq
  rw [d53,e53one] at c54eq
  have c54twelve : C 54=12 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using c54eq.symm
  have k54b : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have q54 : (12+K 54)/10=1 := by omega
  rw [c54twelve,q54] at c55eq
  have c55nine : C 55=9 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using c55eq.symm
  have k55b : K 55≤1 := actual_suffix_bound R h (55 : Fin 228) 3
  have one55 : K 55=1 := by omega
  have fifthOptions := actual_fifteen_late_fifth_options R h hw5
    a53 b53 c53 d53 e53one a54 b54 c54twelve c55nine one55
  change (F 53=12 ∧ G 53=1) ∨ (F 53=17 ∧ G 53=0) at fifthOptions
  have f53lower : 12≤F 53 := by
    rcases fifthOptions with low|high <;> omega

  have d52b : D 52≤18 := (five_bounds R h 52 (hw5 52)).2.2.2.1
  have e49b : E 49≤1 := actual_suffix_bound R h (49 : Fin 228) 4
  have e51b : E 51≤1 := actual_suffix_bound R h (51 : Fin 228) 4
  have e52b : E 52≤1 := actual_suffix_bound R h (52 : Fin 228) 4
  have g49b : G 49≤1 := actual_suffix_bound R h (49 : Fin 228) 5
  have g50b : G 50≤1 := actual_suffix_bound R h (50 : Fin 228) 5
  have g51b : G 51≤1 := actual_suffix_bound R h (51 : Fin 228) 5
  have g52b : G 52≤1 := actual_suffix_bound R h (52 : Fin 228) 5
  have relK49 : K 49=(D 49+E 49)/10 :=
    fourth_exit (R 49) (hw4 49) (tableFrame 49).highIn
  have relK50 : K 50=(D 50+E 50)/10 :=
    fourth_exit (R 50) (hw4 50) (tableFrame 50).highIn
  have relK52 : K 52=(D 52+E 52)/10 :=
    fourth_exit (R 52) (hw4 52) (tableFrame 52).highIn
  have relE49 : E 49=(F 49+G 49)/10 :=
    fifth_exit (R 49) (hw5 49) (tableFrame 49).highIn
  have relE50 : E 50=(F 50+G 50)/10 :=
    fifth_exit (R 50) (hw5 50) (tableFrame 50).highIn
  have relE51 : E 51=(F 51+G 51)/10 :=
    fifth_exit (R 51) (hw5 51) (tableFrame 51).highIn
  rw [d53] at d53eq
  have predecessor := fourth15_predecessor (D 50) (E 51) (D 52) (E 52) (K 52)
    e51b d52b e52b relK52 d52eq d53eq
  have forward51 : (D 51+1)/10=1 := by omega
  have target50 : 6<([8,8]++R (50 : Nat)).length :=
    padded_five_bound 8 (R 50) (hw5 50)
  have target51 : 6<([16,16]++R (51 : Nat)).length :=
    padded_five_bound 16 (R 51) (hw5 51)
  have target52 : 6<([14,14]++R (52 : Nat)).length :=
    padded_five_bound 14 (R 52) (hw5 52)
  have target53 : 6<([10,10]++R (53 : Nat)).length :=
    padded_five_bound 10 (R 53) (hw5 53)

  have row50 := split_five (R 50) (hw5 50)
  rw [a50,b50,c50] at row50
  change R 50=17::8::9::D 50::F 50::U 50 at row50
  have edge50 := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50
  rw [row50] at edge50
  have fifth51 := actual_high_value (tableFrame 50) [8,8,17,8,9] (U 50)
    ([16,16]++R 51) (D 50) (F 50) 0 8 16 6 rfl rfl target51 edge50
  change highPairValue (D 50) (F 50) 0 (G 50)=F 51 at fifth51

  have row51 := split_five (R 51) (hw5 51)
  rw [a51,b51,c51] at row51
  change R 51=16::16::17::D 51::F 51::U 51 at row51
  have edge51 := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51
  rw [row51] at edge51
  have fifth52 := congrArg Prod.snd (actual_low_value (tableFrame 51)
    [16,16,16,16,17] (U 51) ([14,14]++R 52)
    (D 51) (F 51) 1 7 14 5 rfl rfl target52 edge51)
  change (F 51+(D 51+1)/10)%10+(F 51+G 51)%10=F 52 at fifth52
  rw [forward51] at fifth52

  have row52 := split_five (R 52) (hw5 52)
  rw [a52,b52,c52] at row52
  change R 52=14::14::16::D 52::F 52::U 52 at row52
  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have fifth53 := actual_high_value (tableFrame 52) [14,14,14,14,16] (U 52)
    ([10,10]++R 53) (D 52) (F 52) 1 5 10 6 rfl rfl target53 edge52
  change highPairValue (D 52) (F 52) 1 (G 52)=F 53 at fifth53
  have zero50f : (D 50+(F 50+G 50)/10)/10=0 := by
    rw [← relE50]
    exact relK50.symm.trans zero50

  have d50four : D 50=4 := by
    rcases predecessor with four|nine
    · exact four.1
    · rcases nine with ⟨d50nine,e51zero,d52seventeen,_k52one⟩
      have zero51f : (F 51+G 51)/10=0 := relE51.symm.trans e51zero
      rw [d50nine] at zero50f fifth51
      rw [d52seventeen] at fifth53
      exact False.elim (fourth50_nine_fifth_impossible
        (F 50) (F 51) (F 52) (F 53) (G 50) (G 51) (G 52)
        g52b zero50f zero51f fifth51 fifth52 fifth53 f53lower)
  have selected : E 51=1 ∧ D 52=8 ∧ K 52=0 := by
    rcases predecessor with four|nine
    · exact four.2
    · omega
  obtain ⟨e51one,d52eight,_k52zero⟩ := selected
  have d51thirteen : D 51=13 := by omega

  have row49four := split_four (R 49) (hw4 49)
  rw [a49,b49,c49] at row49four
  change R 49=8::14::9::D 49::T 49 at row49four
  have edge49four := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49four
  rw [row49four] at edge49four
  have fourth50 := congrArg Prod.snd (actual_low_value (tableFrame 49)
    [4,4,8,14] (T 49) ([8,8]++R 50)
    9 (D 49) 0 4 8 4 rfl rfl
    (Nat.lt_trans (by decide : 5<6) target50) edge49four)
  change (D 49+1)%10+(D 49+E 49)%10=D 50 at fourth50
  rw [d50four] at fourth50
  have zero49four : (D 49+E 49)/10=0 := relK49.symm.trans zero49
  obtain ⟨d49one,e49one⟩ := low49_fourth_four (D 49) (E 49)
    e49b zero49four fourth50
  have f49upper : F 49≤10 :=
    actual48_fifth_upper_from_fourth_one R h hw5 a49 b49 c49 d49one
  have row49five := split_five (R 49) (hw5 49)
  rw [a49,b49,c49] at row49five
  change R 49=8::14::9::D 49::F 49::U 49 at row49five
  have edge49five := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49five
  rw [row49five] at edge49five
  have fifth50 := congrArg Prod.snd (actual_low_value (tableFrame 49)
    [4,4,8,14,9] (U 49) ([8,8]++R 50)
    (D 49) (F 49) 0 4 8 5 rfl rfl target50 edge49five)
  change (F 49+(D 49+1)/10)%10+(F 49+G 49)%10=F 50 at fifth50
  rw [d49one] at fifth50
  change (F 49)%10+(F 49+G 49)%10=F 50 at fifth50
  have one49f : (F 49+G 49)/10=1 := relE49.symm.trans e49one
  have one51f : (F 51+G 51)/10=1 := relE51.symm.trans e51one
  rw [d50four] at fifth51
  obtain ⟨_f49nine,g49one,f50nine⟩ :=
    low49_one_high50_four (F 49) (F 50) (F 51) (G 49) (G 50) (G 51)
      f49upper g49b g50b g51b one49f one51f fifth50 fifth51
  rw [f50nine] at fifth51
  rw [d52eight] at fifth53
  obtain ⟨f51fourteen,g51zero,f52nine,g52zero,_f53seventeen,g53zero⟩ :=
    fifth50_to53_fixed (F 51) (F 52) (F 53) (G 50) (G 51) (G 52) (G 53)
      g50b g51b g52b fifth51 fifth52 fifth53 fifthOptions

  have original49one : exitCarry ((R 49).drop 5).reverse 0=1 := g49one
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    zero_inlet_width_all R h 49 5 (by decide) original49one
  let X := fun t : Nat => coeff (R t) 5
  let V := fun t : Nat => (R t).drop 6
  let I := fun t : Nat => exitCarry (V t).reverse (tableFrame t).highIn
  have relG51 : G 51=(X 51+I 51)/10 :=
    sixth_exit (R 51) (hw6 51) (tableFrame 51).highIn
  have relG52 : G 52=(X 52+I 52)/10 :=
    sixth_exit (R 52) (hw6 52) (tableFrame 52).highIn
  have relG53 : G 53=(X 53+I 53)/10 :=
    sixth_exit (R 53) (hw6 53) (tableFrame 53).highIn
  have target52six : 7<([14,14]++R (52 : Nat)).length :=
    prefixed_six_length (R 52) 14 14 (hw6 52)
  have target53six : 7<([10,10]++R (53 : Nat)).length :=
    prefixed_six_length (R 53) 10 10 (hw6 53)
  have row51six := split_six (R 51) (hw6 51)
  rw [a51,b51,c51,d51thirteen,f51fourteen] at row51six
  change R 51=16::16::17::13::14::X 51::V 51 at row51six
  have edge51six := h 51 (by decide)
  change Accept (rightFrame (tableFrame 51) 1 7 14)
    ([16,16]++R 51) ([14,14]++R 52) at edge51six
  rw [row51six] at edge51six
  have sixth52 := congrArg Prod.snd (actual_low_value (tableFrame 51)
    [16,16,16,16,17,13] (V 51) ([14,14]++R 52)
    14 (X 51) 1 7 14 6 rfl rfl target52six edge51six)
  change (X 51+1)%10+(X 51+I 51)%10=X 52 at sixth52
  have row52six := split_six (R 52) (hw6 52)
  rw [a52,b52,c52,d52eight,f52nine] at row52six
  change R 52=14::14::16::8::9::X 52::V 52 at row52six
  have edge52six := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52six
  rw [row52six] at edge52six
  have sixth53 := actual_high_value (tableFrame 52) [14,14,14,14,16,8] (V 52)
    ([10,10]++R 53) 9 (X 52) 1 5 10 7 rfl rfl target53six edge52six
  change highPairValue 9 (X 52) 0 (I 52)=X 53 at sixth53
  exact low51_high52_zero_impossible (X 51) (X 52) (X 53) (I 51) (I 52) (I 53)
    (relG51.symm.trans g51zero) (relG52.symm.trans g52zero)
    (relG53.symm.trans g53zero) sixth52 sixth53

end N76RightPhaseFortyNineFourthFifteenCut

#print axioms N76RightPhaseFortyNineFourthFifteenCut.right228_phase49_fourth53_fifteen_impossible
