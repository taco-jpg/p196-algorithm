import P196.UniformCapGluing.RightPhaseNinetyThreePrefix1616Third1415Cut
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual86 prefix[8,8,13,9] with fifth10 or11 reaches actual92[8,8,6or7],
which is excluded by the retained actual93 third14/15 argument.
Actual85 prefix[4,4,6,9,15] projects into that excluded interval.
Both endpoints derive global width5 from the nonzero fifth coefficient.
The ten generic projection helpers are exact copies, with no new credit.
All actual inlet and moving-crop conventions remain the original ones.
-/
namespace N76RightPhaseEightySixPrefix88139Fifth1011Cut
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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem high_five
    (f : CapFrame) (u a b c d e l x v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 5≤Z.length)
    (he : Accept (rightFrame f l x v)
      (u::u::a::b::c::d::e::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+(d+(e+k)/10)/10)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+(d+(e+k)/10)/10)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) ((d+(e+k)/10)/10)=coeff Z 2 ∧
    highPairValue c d (exitCarry [u,u,a,b] l) ((e+k)/10)=coeff Z 3 ∧
    highPairValue d e (exitCarry [u,u,a,b,c] l) k=coeff Z 4 := by
  have bound := padded_five_bound v Z hz
  have h0 := actual_high_value f [u] (b::c::d::e::T) ([v,v]++Z)
    u a l x v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::d::e::T) ([v,v]++Z)
    a b l x v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] (d::e::T) ([v,v]++Z)
    b c l x v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    (by omega) he
  have h3 := actual_high_value f [u,u,a,b] (e::T) ([v,v]++Z)
    c d l x v 5 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length+1=0+5 from rfl))
    (by omega) he
  have h4 := actual_high_value f [u,u,a,b,c] T ([v,v]++Z)
    d e l x v 6 hh
    (by simpa only [hm] using (show ([u,u,a,b,c] : List Nat).length+1=0+6 from rfl))
    bound he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h0
  rw [reverse_exit,reverse_exit,reverse_exit] at h1
  rw [reverse_exit,reverse_exit] at h2
  rw [reverse_exit] at h3
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem low_five
    (f : CapFrame) (u a b c d e l x v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 5≤Z.length)
    (he : Accept (rightFrame f l x v)
      (u::u::a::b::c::d::e::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+(d+(e+k)/10)/10)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue c d (exitCarry [u,u,a,b] l) ((e+k)/10)=
      (coeff Z 2,coeff Z 3) ∧
    lowJointValue d e (exitCarry [u,u,a,b,c] l) k=
      (coeff Z 3,coeff Z 4) := by
  have bound := padded_five_bound v Z hz
  have h0 := actual_low_value f [u,u] (c::d::e::T) ([v,v]++Z)
    a b l x v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a,b] (e::T) ([v,v]++Z)
    c d l x v 4 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length=0+4 from rfl))
    (by omega) he
  have h2 := actual_low_value f [u,u,a,b,c] T ([v,v]++Z)
    d e l x v 5 hh
    (by simpa only [hm] using (show ([u,u,a,b,c] : List Nat).length=0+5 from rfl))
    bound he
  rw [reverse_exit,reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

private theorem low_moving_four
    (f : CapFrame) (u a b c d e l x v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=1)
    (hz : 4≤Z.length)
    (he : Accept (rightFrame f l x v)
      (u::u::a::b::c::d::e::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue b c (exitCarry [u,u,a] l) ((d+(e+k)/10)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue c d (exitCarry [u,u,a,b] l) ((e+k)/10)=
      (coeff Z 1,coeff Z 2) ∧
    lowJointValue d e (exitCarry [u,u,a,b,c] l) k=
      (coeff Z 2,coeff Z 3) := by
  have bound := padded_four_bound v Z hz
  have h0 := actual_low_value f [u,u,a] (d::e::T) ([v,v]++Z)
    b c l x v 2 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length=1+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a,b] (e::T) ([v,v]++Z)
    c d l x v 3 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length=1+3 from rfl))
    (by omega) he
  have h2 := actual_low_value f [u,u,a,b,c] T ([v,v]++Z)
    d e l x v 4 hh
    (by simpa only [hm] using (show ([u,u,a,b,c] : List Nat).length=1+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩



private theorem original86_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 10≤f) (fhi : f≤11)
    (steps :
      highPairValue 8 8 0 ((8+(13+(9+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 8 8 0 ((13+(9+(f+k)/10)/10)/10)=b ∧
      highPairValue 8 13 0 ((9+(f+k)/10)/10)=c ∧
      highPairValue 13 9 0 ((f+k)/10)=d ∧
      highPairValue 9 f 1 k=e) :
    a=16 ∧ b=16 ∧ c=12 ∧ d=4 ∧ 1≤e ∧ e≤2 := by
  have ff : f=10 ∨ f=11 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original87_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 1≤f) (fhi : f≤2)
    (steps :
      lowJointValue 16 16 1 ((12+(4+(f+k)/10)/10)/10)=(a,b) ∧
      lowJointValue 12 4 1 ((f+k)/10)=(c,d) ∧
      lowJointValue 4 f 1 k=(d,e)) :
    a=14 ∧ b=14 ∧ c=5 ∧ d=9 ∧ 2≤e ∧ e≤5 := by
  have ff : f=1 ∨ f=2 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original88_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 2≤f) (fhi : f≤5)
    (steps :
      highPairValue 14 14 1 ((14+(5+(9+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 14 14 1 ((5+(9+(f+k)/10)/10)/10)=b ∧
      highPairValue 14 5 1 ((9+(f+k)/10)/10)=c ∧
      highPairValue 5 9 1 ((f+k)/10)=d ∧
      highPairValue 9 f 0 k=e) :
    a=10 ∧ b=10 ∧ c=10 ∧ d=14 ∧ 11≤e ∧ e≤14 := by
  have ff : f=2 ∨ f=3 ∨ f=4 ∨ f=5 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original89_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 11≤f) (fhi : f≤14)
    (steps :
      lowJointValue 10 10 1 ((10+(14+(f+k)/10)/10)/10)=(a,b) ∧
      lowJointValue 10 14 1 ((f+k)/10)=(c,d) ∧
      lowJointValue 14 f 1 k=(d,e)) :
    a=2 ∧ b=2 ∧ c=2 ∧ d=10 ∧ 3≤e ∧ e≤10 := by
  have ff : f=11 ∨ f=12 ∨ f=13 ∨ f=14 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original90_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 3≤f) (fhi : f≤10)
    (steps :
      highPairValue 2 2 0 ((2+(2+(10+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 2 2 0 ((2+(10+(f+k)/10)/10)/10)=b ∧
      highPairValue 2 2 0 ((10+(f+k)/10)/10)=c ∧
      highPairValue 2 10 0 ((f+k)/10)=d ∧
      highPairValue 10 f 0 k=e) :
    a=4 ∧ b=4 ∧ c=4 ∧ d=3 ∧ e≤9 := by
  have ff : f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original91_scalar
    (f k a b c d : Nat) (hk : k≤1)
    (fhi : f≤9)
    (steps :
      lowJointValue 4 4 0 ((3+(f+k)/10)/10)=(a,b) ∧
      lowJointValue 4 3 0 ((f+k)/10)=(b,c) ∧
      lowJointValue 3 f 0 k=(c,d)) :
    a=8 ∧ b=8 ∧ 6≤c ∧ c≤7 := by
  have ff : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem nonzero_fifth_width (V : List Nat)
    (hf : 0<coeff V 4) : 5≤V.length := by
  match V with
  | a::b::c::d::e::T =>
      simp only [List.length_cons]
      omega
  | [] => simp [coeff] at hf
  | [_] => simp [coeff] at hf
  | [_,_] => simp [coeff] at hf
  | [_,_,_] => simp [coeff] at hf
  | [_,_,_,_] => simp [coeff] at hf

theorem right228_phase86_prefix88139_fifth10to11_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a86 : coeff (R 86) 0=8) (b86 : coeff (R 86) 1=8)
    (c86 : coeff (R 86) 2=13) (d86 : coeff (R 86) 3=9)
    (f86lo : 10≤coeff (R 86) 4) (f86hi : coeff (R 86) 4≤11) : False := by
  have local5 : 5≤(R 86).length := nonzero_fifth_width (R 86) (by omega)
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (86 : Fin 228) 5 local5
  have hw4 : ∀ p : Fin 228,4≤(R p).length :=
    fun p => Nat.le_trans (by decide : 4≤5) (hw5 p)
  let K (t : Nat) :=
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn

  have kb86 : K 86≤1 := actual_suffix_bound R h (86 : Fin 228) 5
  have row86 := split_five (R 86) (hw5 (86 : Fin 228))
  rw [a86,b86,c86,d86] at row86
  have edge86 := h 86 (by decide)
  change Accept (rightFrame (tableFrame 10) 0 8 16)
    ([8,8]++R 86) ([16,16]++R 87) at edge86
  rw [row86] at edge86
  have out87 := high_five (tableFrame 10) 8 8 8 13 9 (coeff (R 86) 4)
    0 8 16 ((R 86).drop 5) (R 87) rfl rfl
    (hw5 (87 : Fin 228)) edge86
  change highPairValue 8 8 0 ((8+(13+(9+((coeff (R 86) 4)+(K 86))/10)/10)/10)/10)=coeff (R 87) 0 ∧
    highPairValue 8 8 0 ((13+(9+((coeff (R 86) 4)+(K 86))/10)/10)/10)=coeff (R 87) 1 ∧
    highPairValue 8 13 0 ((9+((coeff (R 86) 4)+(K 86))/10)/10)=coeff (R 87) 2 ∧
    highPairValue 13 9 0 (((coeff (R 86) 4)+(K 86))/10)=coeff (R 87) 3 ∧
    highPairValue 9 (coeff (R 86) 4) 1 (K 86)=coeff (R 87) 4 at out87
  obtain ⟨a87,b87,c87,d87,f87lo,f87hi⟩ := original86_scalar
    (coeff (R 86) 4) (K 86)
    (coeff (R 87) 0) (coeff (R 87) 1) (coeff (R 87) 2) (coeff (R 87) 3) (coeff (R 87) 4)
    kb86 f86lo f86hi out87

  have kb87 : K 87≤1 := actual_suffix_bound R h (87 : Fin 228) 5
  have row87 := split_five (R 87) (hw5 (87 : Fin 228))
  rw [a87,b87,c87,d87] at row87
  have edge87 := h 87 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 7 14)
    ([16,16]++R 87) ([14,14]++R 88) at edge87
  rw [row87] at edge87
  have out88 := low_five (tableFrame 11) 16 16 16 12 4 (coeff (R 87) 4)
    1 7 14 ((R 87).drop 5) (R 88) rfl rfl
    (hw5 (88 : Fin 228)) edge87
  change lowJointValue 16 16 1 ((12+(4+((coeff (R 87) 4)+(K 87))/10)/10)/10)=(coeff (R 88) 0,coeff (R 88) 1) ∧
    lowJointValue 12 4 1 (((coeff (R 87) 4)+(K 87))/10)=(coeff (R 88) 2,coeff (R 88) 3) ∧
    lowJointValue 4 (coeff (R 87) 4) 1 (K 87)=(coeff (R 88) 3,coeff (R 88) 4) at out88
  obtain ⟨a88,b88,c88,d88,f88lo,f88hi⟩ := original87_scalar
    (coeff (R 87) 4) (K 87)
    (coeff (R 88) 0) (coeff (R 88) 1) (coeff (R 88) 2) (coeff (R 88) 3) (coeff (R 88) 4)
    kb87 f87lo f87hi out88

  have kb88 : K 88≤1 := actual_suffix_bound R h (88 : Fin 228) 5
  have row88 := split_five (R 88) (hw5 (88 : Fin 228))
  rw [a88,b88,c88,d88] at row88
  have edge88 := h 88 (by decide)
  change Accept (rightFrame (tableFrame 12) 1 5 10)
    ([14,14]++R 88) ([10,10]++R 89) at edge88
  rw [row88] at edge88
  have out89 := high_five (tableFrame 12) 14 14 14 5 9 (coeff (R 88) 4)
    1 5 10 ((R 88).drop 5) (R 89) rfl rfl
    (hw5 (89 : Fin 228)) edge88
  change highPairValue 14 14 1 ((14+(5+(9+((coeff (R 88) 4)+(K 88))/10)/10)/10)/10)=coeff (R 89) 0 ∧
    highPairValue 14 14 1 ((5+(9+((coeff (R 88) 4)+(K 88))/10)/10)/10)=coeff (R 89) 1 ∧
    highPairValue 14 5 1 ((9+((coeff (R 88) 4)+(K 88))/10)/10)=coeff (R 89) 2 ∧
    highPairValue 5 9 1 (((coeff (R 88) 4)+(K 88))/10)=coeff (R 89) 3 ∧
    highPairValue 9 (coeff (R 88) 4) 0 (K 88)=coeff (R 89) 4 at out89
  obtain ⟨a89,b89,c89,d89,f89lo,f89hi⟩ := original88_scalar
    (coeff (R 88) 4) (K 88)
    (coeff (R 89) 0) (coeff (R 89) 1) (coeff (R 89) 2) (coeff (R 89) 3) (coeff (R 89) 4)
    kb88 f88lo f88hi out89

  have kb89 : K 89≤1 := actual_suffix_bound R h (89 : Fin 228) 5
  have row89 := split_five (R 89) (hw5 (89 : Fin 228))
  rw [a89,b89,c89,d89] at row89
  have edge89 := h 89 (by decide)
  change Accept (rightFrame (tableFrame 13) 1 1 2)
    ([10,10]++R 89) ([2,2]++R 90) at edge89
  rw [row89] at edge89
  have out90 := low_five (tableFrame 13) 10 10 10 10 14 (coeff (R 89) 4)
    1 1 2 ((R 89).drop 5) (R 90) rfl rfl
    (hw5 (90 : Fin 228)) edge89
  change lowJointValue 10 10 1 ((10+(14+((coeff (R 89) 4)+(K 89))/10)/10)/10)=(coeff (R 90) 0,coeff (R 90) 1) ∧
    lowJointValue 10 14 1 (((coeff (R 89) 4)+(K 89))/10)=(coeff (R 90) 2,coeff (R 90) 3) ∧
    lowJointValue 14 (coeff (R 89) 4) 1 (K 89)=(coeff (R 90) 3,coeff (R 90) 4) at out90
  obtain ⟨a90,b90,c90,d90,f90lo,f90hi⟩ := original89_scalar
    (coeff (R 89) 4) (K 89)
    (coeff (R 90) 0) (coeff (R 90) 1) (coeff (R 90) 2) (coeff (R 90) 3) (coeff (R 90) 4)
    kb89 f89lo f89hi out90

  have kb90 : K 90≤1 := actual_suffix_bound R h (90 : Fin 228) 5
  have row90 := split_five (R 90) (hw5 (90 : Fin 228))
  rw [a90,b90,c90,d90] at row90
  have edge90 := h 90 (by decide)
  change Accept (rightFrame (tableFrame 14) 0 2 4)
    ([2,2]++R 90) ([4,4]++R 91) at edge90
  rw [row90] at edge90
  have out91 := high_five (tableFrame 14) 2 2 2 2 10 (coeff (R 90) 4)
    0 2 4 ((R 90).drop 5) (R 91) rfl rfl
    (hw5 (91 : Fin 228)) edge90
  change highPairValue 2 2 0 ((2+(2+(10+((coeff (R 90) 4)+(K 90))/10)/10)/10)/10)=coeff (R 91) 0 ∧
    highPairValue 2 2 0 ((2+(10+((coeff (R 90) 4)+(K 90))/10)/10)/10)=coeff (R 91) 1 ∧
    highPairValue 2 2 0 ((10+((coeff (R 90) 4)+(K 90))/10)/10)=coeff (R 91) 2 ∧
    highPairValue 2 10 0 (((coeff (R 90) 4)+(K 90))/10)=coeff (R 91) 3 ∧
    highPairValue 10 (coeff (R 90) 4) 0 (K 90)=coeff (R 91) 4 at out91
  obtain ⟨a91,b91,c91,d91,f91hi⟩ := original90_scalar
    (coeff (R 90) 4) (K 90)
    (coeff (R 91) 0) (coeff (R 91) 1) (coeff (R 91) 2) (coeff (R 91) 3) (coeff (R 91) 4)
    kb90 f90lo f90hi out91

  have kb91 : K 91≤1 := actual_suffix_bound R h (91 : Fin 228) 5
  have row91 := split_five (R 91) (hw5 (91 : Fin 228))
  rw [a91,b91,c91,d91] at row91
  have edge91 := h 91 (by decide)
  change Accept (rightFrame (tableFrame 15) 0 4 8)
    ([4,4]++R 91) ([8,8]++R 92) at edge91
  rw [row91] at edge91
  have out92 := low_moving_four (tableFrame 15) 4 4 4 4 3 (coeff (R 91) 4)
    0 4 8 ((R 91).drop 5) (R 92) rfl rfl
    (hw4 (92 : Fin 228)) edge91
  change lowJointValue 4 4 0 ((3+((coeff (R 91) 4)+(K 91))/10)/10)=(coeff (R 92) 0,coeff (R 92) 1) ∧
    lowJointValue 4 3 0 (((coeff (R 91) 4)+(K 91))/10)=(coeff (R 92) 1,coeff (R 92) 2) ∧
    lowJointValue 3 (coeff (R 91) 4) 0 (K 91)=(coeff (R 92) 2,coeff (R 92) 3) at out92
  obtain ⟨a92,b92,c92lo,c92hi⟩ := original91_scalar
    (coeff (R 91) 4) (K 91)
    (coeff (R 92) 0) (coeff (R 92) 1) (coeff (R 92) 2) (coeff (R 92) 3)
    kb91 f91hi out92

  exact N76RightPhaseNinetyThreePrefix1616Third1415Cut.right228_phase92_prefix88_third6to7_impossible
    R h a92 b92 c92lo c92hi

private theorem original85_fifteen_scalar
    (k a b c d e : Nat) (hk : k≤1)
    (steps :
      lowJointValue 4 4 0 ((6+(9+(15+k)/10)/10)/10)=(a,b) ∧
      lowJointValue 6 9 0 ((15+k)/10)=(c,d) ∧
      lowJointValue 9 15 0 k=(d,e)) :
    a=8 ∧ b=8 ∧ c=13 ∧ d=9 ∧ e=10+k := by
  have kk : k=0 ∨ k=1 := by omega
  rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq]
      at steps <;> omega

theorem right228_phase85_prefix446915_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=15) : False := by
  have local5 : 5≤(R 85).length := nonzero_fifth_width (R 85) (by omega)
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (85 : Fin 228) 5 local5
  let K := exitCarry ((R 85).drop 5).reverse (tableFrame 9).highIn
  have kb85 : K≤1 := actual_suffix_bound R h (85 : Fin 228) 5
  have row85 := split_five (R 85) (hw5 (85 : Fin 228))
  rw [a85,b85,c85,d85,f85] at row85
  have edge85 := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85
  rw [row85] at edge85
  have out86 := low_five (tableFrame 9) 4 4 4 6 9 15
    0 4 8 ((R 85).drop 5) (R 86) rfl rfl
    (hw5 (86 : Fin 228)) edge85
  change lowJointValue 4 4 0 ((6+(9+(15+K)/10)/10)/10)=
      (coeff (R 86) 0,coeff (R 86) 1) ∧
    lowJointValue 6 9 0 ((15+K)/10)=(coeff (R 86) 2,coeff (R 86) 3) ∧
    lowJointValue 9 15 0 K=(coeff (R 86) 3,coeff (R 86) 4) at out86
  obtain ⟨a86,b86,c86,d86,f86⟩ := original85_fifteen_scalar K
    (coeff (R 86) 0) (coeff (R 86) 1) (coeff (R 86) 2)
    (coeff (R 86) 3) (coeff (R 86) 4) kb85 out86
  have f86lo : 10≤coeff (R 86) 4 := by omega
  have f86hi : coeff (R 86) 4≤11 := by omega
  exact right228_phase86_prefix88139_fifth10to11_impossible
    R h a86 b86 c86 d86 f86lo f86hi

#print axioms right228_phase86_prefix88139_fifth10to11_impossible
#print axioms right228_phase85_prefix446915_impossible
end N76RightPhaseEightySixPrefix88139Fifth1011Cut
