import P196.UniformCapGluing.RightPhaseNinetyTwoPrefix890899Cuts
import P196.UniformCapGluing.RightPhaseNinetyTwoPrefix891Cut


/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original84 prefix[2,2,4,5] with fifth coefficient5 through8
reaches original85 prefix[4,4,6,9] with fifth coefficient10 through13.
A separate public original85 cut retains the exact original85--91 proof
from the frozen fifth14-through17 source; that copied flow receives no
repeated mathematical credit. It appears only once in this module.
The moving91 targetLeft has length1 and is retained exactly.
Both actual92 adapter sources and all existing public types are unchanged.
All omitted tails remain symbolic, with the original high inlets and
actual low inlets. No diagnostic graph or new rank table is a premise.
-/
namespace N76RightPhaseEightyFourPrefix2245Fifth5To8Cut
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

private theorem original84_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 5≤f) (fhi : f≤8)
    (steps :
      highPairValue 2 2 0 ((2+(4+(5+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 2 2 0 ((4+(5+(f+k)/10)/10)/10)=b ∧
      highPairValue 2 4 0 ((5+(f+k)/10)/10)=c ∧
      highPairValue 4 5 0 ((f+k)/10)=d ∧
      highPairValue 5 f 0 k=e) :
    a=4 ∧ b=4 ∧ c=6 ∧ d=9 ∧ 10≤e ∧ e≤13 := by
  have ff : f=5 ∨ f=6 ∨ f=7 ∨ f=8 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original85_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 10≤f) (fhi : f≤13)
    (steps :
      lowJointValue 4 4 0 ((6+(9+(f+k)/10)/10)/10)=(a,b) ∧
      lowJointValue 6 9 0 ((f+k)/10)=(c,d) ∧
      lowJointValue 9 f 0 k=(d,e)) :
    a=8 ∧ b=8 ∧ c=13 ∧ d=9 ∧ e≤7 := by
  have ff : f=10 ∨ f=11 ∨ f=12 ∨ f=13 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original86_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (fhi : f≤7)
    (steps :
      highPairValue 8 8 0 ((8+(13+(9+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 8 8 0 ((13+(9+(f+k)/10)/10)/10)=b ∧
      highPairValue 8 13 0 ((9+(f+k)/10)/10)=c ∧
      highPairValue 13 9 0 ((f+k)/10)=d ∧
      highPairValue 9 f 1 k=e) :
    a=16 ∧ b=16 ∧ c=12 ∧ d=3 ∧ 10≤e ∧ e≤17 := by
  have ff : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original87_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 10≤f) (fhi : f≤17)
    (steps :
      lowJointValue 16 16 1 ((12+(3+(f+k)/10)/10)/10)=(a,b) ∧
      lowJointValue 12 3 1 ((f+k)/10)=(c,d) ∧
      lowJointValue 3 f 1 k=(d,e)) :
    a=14 ∧ b=14 ∧ c=5 ∧ d=8 ∧ e≤15 := by
  have ff : f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original88_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (fhi : f≤15)
    (steps :
      highPairValue 14 14 1 ((14+(5+(8+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 14 14 1 ((5+(8+(f+k)/10)/10)/10)=b ∧
      highPairValue 14 5 1 ((8+(f+k)/10)/10)=c ∧
      highPairValue 5 8 1 ((f+k)/10)=d ∧
      highPairValue 8 f 0 k=e) :
    a=10 ∧ b=10 ∧ c=10 ∧ d=13 ∧ 8≤e ∧ e≤18 := by
  have ff : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original89_scalar
    (f k a b c d e : Nat) (hk : k≤1)
    (flo : 8≤f) (fhi : f≤18)
    (steps :
      lowJointValue 10 10 1 ((10+(13+(f+k)/10)/10)/10)=(a,b) ∧
      lowJointValue 10 13 1 ((f+k)/10)=(c,d) ∧
      lowJointValue 13 f 1 k=(d,e)) :
    a=2 ∧ b=2 ∧ c=2 ∧ (d=7 ∧ (e=9 ∨ e=17 ∨ e=18) ∨ d=8 ∧ e≤18) := by
  have ff : f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original90_scalar
    (s f k a b c d e : Nat) (hk : k≤1)
    (shape : s=7 ∧ (f=9 ∨ f=17 ∨ f=18) ∨ s=8 ∧ f≤18)
    (steps :
      highPairValue 2 2 0 ((2+(2+(s+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 2 2 0 ((2+(s+(f+k)/10)/10)/10)=b ∧
      highPairValue 2 2 0 ((s+(f+k)/10)/10)=c ∧
      highPairValue 2 s 0 ((f+k)/10)=d ∧
      highPairValue s f 0 k=e) :
    a=4 ∧ b=4 ∧ c=4 ∧ (d=9 ∧ 15≤e ∧ e≤17 ∨ d=10 ∧ 8≤e ∧ e≤18) := by
  have kk : k=0 ∨ k=1 := by omega
  rcases shape with ⟨rfl,hf⟩ | ⟨rfl,hf⟩
  · rcases hf with rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega
  · have ff : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
    rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
      simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

private theorem original91_scalar
    (s f k a b c d : Nat) (hk : k≤1)
    (shape : s=9 ∧ 15≤f ∧ f≤17 ∨ s=10 ∧ 8≤f ∧ f≤18)
    (steps :
      lowJointValue 4 4 0 ((s+(f+k)/10)/10)=(a,b) ∧
      lowJointValue 4 s 0 ((f+k)/10)=(b,c) ∧
      lowJointValue s f 0 k=(c,d)) :
    a=8 ∧ b=9 ∧ (c=0 ∨ c=1 ∨ (c=9 ∧ 10≤d ∧ d≤15)) := by
  have kk : k=0 ∨ k=1 := by omega
  rcases shape with ⟨rfl,hflo,hfhi⟩ | ⟨rfl,hflo,hfhi⟩
  · have ff : f=15 ∨ f=16 ∨ f=17 := by omega
    rcases ff with rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
      simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega
  · have ff : f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
    rcases ff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
      simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at steps <;> omega

theorem right228_phase85_prefix4469_fifth10to13_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85lo : 10≤coeff (R 85) 4) (f85hi : coeff (R 85) 4≤13) :
    False := by
  have hw4 : ∀ p : Fin 228,4≤(R p).length :=
    fun p => Nat.le_trans (by decide : 4≤5) (hw5 p)
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    fun p => Nat.le_trans (by decide : 3≤5) (hw5 p)
  let K (t : Nat) :=
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn

  have kb85 : K 85≤1 := actual_suffix_bound R h (85 : Fin 228) 5
  have row85 := split_five (R 85) (hw5 (85 : Fin 228))
  rw [a85,b85,c85,d85] at row85
  have edge85 := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85
  rw [row85] at edge85
  have out86 := low_five (tableFrame 9) 4 4 4 6 9 (coeff (R 85) 4)
    0 4 8 ((R 85).drop 5) (R 86) rfl rfl
    (hw5 (86 : Fin 228)) edge85
  change lowJointValue 4 4 0 ((6+(9+((coeff (R 85) 4)+(K 85))/10)/10)/10)=(coeff (R 86) 0,coeff (R 86) 1) ∧
    lowJointValue 6 9 0 (((coeff (R 85) 4)+(K 85))/10)=(coeff (R 86) 2,coeff (R 86) 3) ∧
    lowJointValue 9 (coeff (R 85) 4) 0 (K 85)=(coeff (R 86) 3,coeff (R 86) 4) at out86
  obtain ⟨a86,b86,c86,d86,f86hi⟩ := original85_scalar
    (coeff (R 85) 4) (K 85)
    (coeff (R 86) 0) (coeff (R 86) 1) (coeff (R 86) 2) (coeff (R 86) 3) (coeff (R 86) 4)
    kb85 f85lo f85hi out86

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
    kb86 f86hi out87

  have kb87 : K 87≤1 := actual_suffix_bound R h (87 : Fin 228) 5
  have row87 := split_five (R 87) (hw5 (87 : Fin 228))
  rw [a87,b87,c87,d87] at row87
  have edge87 := h 87 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 7 14)
    ([16,16]++R 87) ([14,14]++R 88) at edge87
  rw [row87] at edge87
  have out88 := low_five (tableFrame 11) 16 16 16 12 3 (coeff (R 87) 4)
    1 7 14 ((R 87).drop 5) (R 88) rfl rfl
    (hw5 (88 : Fin 228)) edge87
  change lowJointValue 16 16 1 ((12+(3+((coeff (R 87) 4)+(K 87))/10)/10)/10)=(coeff (R 88) 0,coeff (R 88) 1) ∧
    lowJointValue 12 3 1 (((coeff (R 87) 4)+(K 87))/10)=(coeff (R 88) 2,coeff (R 88) 3) ∧
    lowJointValue 3 (coeff (R 87) 4) 1 (K 87)=(coeff (R 88) 3,coeff (R 88) 4) at out88
  obtain ⟨a88,b88,c88,d88,f88hi⟩ := original87_scalar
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
  have out89 := high_five (tableFrame 12) 14 14 14 5 8 (coeff (R 88) 4)
    1 5 10 ((R 88).drop 5) (R 89) rfl rfl
    (hw5 (89 : Fin 228)) edge88
  change highPairValue 14 14 1 ((14+(5+(8+((coeff (R 88) 4)+(K 88))/10)/10)/10)/10)=coeff (R 89) 0 ∧
    highPairValue 14 14 1 ((5+(8+((coeff (R 88) 4)+(K 88))/10)/10)/10)=coeff (R 89) 1 ∧
    highPairValue 14 5 1 ((8+((coeff (R 88) 4)+(K 88))/10)/10)=coeff (R 89) 2 ∧
    highPairValue 5 8 1 (((coeff (R 88) 4)+(K 88))/10)=coeff (R 89) 3 ∧
    highPairValue 8 (coeff (R 88) 4) 0 (K 88)=coeff (R 89) 4 at out89
  obtain ⟨a89,b89,c89,d89,f89lo,f89hi⟩ := original88_scalar
    (coeff (R 88) 4) (K 88)
    (coeff (R 89) 0) (coeff (R 89) 1) (coeff (R 89) 2) (coeff (R 89) 3) (coeff (R 89) 4)
    kb88 f88hi out89

  have kb89 : K 89≤1 := actual_suffix_bound R h (89 : Fin 228) 5
  have row89 := split_five (R 89) (hw5 (89 : Fin 228))
  rw [a89,b89,c89,d89] at row89
  have edge89 := h 89 (by decide)
  change Accept (rightFrame (tableFrame 13) 1 1 2)
    ([10,10]++R 89) ([2,2]++R 90) at edge89
  rw [row89] at edge89
  have out90 := low_five (tableFrame 13) 10 10 10 10 13 (coeff (R 89) 4)
    1 1 2 ((R 89).drop 5) (R 90) rfl rfl
    (hw5 (90 : Fin 228)) edge89
  change lowJointValue 10 10 1 ((10+(13+((coeff (R 89) 4)+(K 89))/10)/10)/10)=(coeff (R 90) 0,coeff (R 90) 1) ∧
    lowJointValue 10 13 1 (((coeff (R 89) 4)+(K 89))/10)=(coeff (R 90) 2,coeff (R 90) 3) ∧
    lowJointValue 13 (coeff (R 89) 4) 1 (K 89)=(coeff (R 90) 3,coeff (R 90) 4) at out90
  obtain ⟨a90,b90,c90,shape90⟩ := original89_scalar
    (coeff (R 89) 4) (K 89)
    (coeff (R 90) 0) (coeff (R 90) 1) (coeff (R 90) 2) (coeff (R 90) 3) (coeff (R 90) 4)
    kb89 f89lo f89hi out90

  have kb90 : K 90≤1 := actual_suffix_bound R h (90 : Fin 228) 5
  have row90 := split_five (R 90) (hw5 (90 : Fin 228))
  rw [a90,b90,c90] at row90
  have edge90 := h 90 (by decide)
  change Accept (rightFrame (tableFrame 14) 0 2 4)
    ([2,2]++R 90) ([4,4]++R 91) at edge90
  rw [row90] at edge90
  have out91 := high_five (tableFrame 14) 2 2 2 2 (coeff (R 90) 3) (coeff (R 90) 4)
    0 2 4 ((R 90).drop 5) (R 91) rfl rfl
    (hw5 (91 : Fin 228)) edge90
  change highPairValue 2 2 0 ((2+(2+((coeff (R 90) 3)+((coeff (R 90) 4)+(K 90))/10)/10)/10)/10)=coeff (R 91) 0 ∧
    highPairValue 2 2 0 ((2+((coeff (R 90) 3)+((coeff (R 90) 4)+(K 90))/10)/10)/10)=coeff (R 91) 1 ∧
    highPairValue 2 2 0 (((coeff (R 90) 3)+((coeff (R 90) 4)+(K 90))/10)/10)=coeff (R 91) 2 ∧
    highPairValue 2 (coeff (R 90) 3) 0 (((coeff (R 90) 4)+(K 90))/10)=coeff (R 91) 3 ∧
    highPairValue (coeff (R 90) 3) (coeff (R 90) 4) 0 (K 90)=coeff (R 91) 4 at out91
  obtain ⟨a91,b91,c91,shape91⟩ := original90_scalar
    (coeff (R 90) 3) (coeff (R 90) 4) (K 90)
    (coeff (R 91) 0) (coeff (R 91) 1) (coeff (R 91) 2) (coeff (R 91) 3) (coeff (R 91) 4)
    kb90 shape90 out91

  have kb91 : K 91≤1 := actual_suffix_bound R h (91 : Fin 228) 5
  have row91 := split_five (R 91) (hw5 (91 : Fin 228))
  rw [a91,b91,c91] at row91
  have edge91 := h 91 (by decide)
  change Accept (rightFrame (tableFrame 15) 0 4 8)
    ([4,4]++R 91) ([8,8]++R 92) at edge91
  rw [row91] at edge91
  have out92 := low_moving_four (tableFrame 15) 4 4 4 4 (coeff (R 91) 3) (coeff (R 91) 4)
    0 4 8 ((R 91).drop 5) (R 92) rfl rfl
    (hw4 (92 : Fin 228)) edge91
  change lowJointValue 4 4 0 (((coeff (R 91) 3)+((coeff (R 91) 4)+(K 91))/10)/10)=(coeff (R 92) 0,coeff (R 92) 1) ∧
    lowJointValue 4 (coeff (R 91) 3) 0 (((coeff (R 91) 4)+(K 91))/10)=(coeff (R 92) 1,coeff (R 92) 2) ∧
    lowJointValue (coeff (R 91) 3) (coeff (R 91) 4) 0 (K 91)=(coeff (R 92) 2,coeff (R 92) 3) at out92
  obtain ⟨a92,b92,cases92⟩ := original91_scalar
    (coeff (R 91) 3) (coeff (R 91) 4) (K 91)
    (coeff (R 92) 0) (coeff (R 92) 1) (coeff (R 92) 2) (coeff (R 92) 3)
    kb91 shape91 out92

  rcases cases92 with zero92 | one92 | ⟨nine92,d92lo,d92hi⟩
  · exact N76RightPhaseNinetyTwoPrefix890899Cuts.right228_phase92_prefix890_impossible
      R h hw3 a92 b92 zero92
  · exact N76RightPhaseNinetyTwoPrefix891Cut.right228_phase92_prefix891_impossible
      R h hw4 a92 b92 one92
  · exact N76RightPhaseNinetyTwoPrefix890899Cuts.right228_phase92_prefix899_fourth10to16_impossible
      R h hw3 a92 b92 nine92 d92lo (Nat.le_trans d92hi (by decide : 15≤16))


theorem right228_phase84_prefix2245_fifth5to8_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=2)
    (c84 : coeff (R 84) 2=4) (d84 : coeff (R 84) 3=5)
    (f84lo : 5≤coeff (R 84) 4) (f84hi : coeff (R 84) 4≤8) :
    False := by
  let K (t : Nat) :=
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn

  have kb84 : K 84≤1 := actual_suffix_bound R h (84 : Fin 228) 5
  have row84 := split_five (R 84) (hw5 (84 : Fin 228))
  rw [a84,b84,c84,d84] at row84
  have edge84 := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84
  rw [row84] at edge84
  have out85 := high_five (tableFrame 8) 2 2 2 4 5 (coeff (R 84) 4)
    0 2 4 ((R 84).drop 5) (R 85) rfl rfl
    (hw5 (85 : Fin 228)) edge84
  change highPairValue 2 2 0 ((2+(4+(5+((coeff (R 84) 4)+(K 84))/10)/10)/10)/10)=coeff (R 85) 0 ∧
    highPairValue 2 2 0 ((4+(5+((coeff (R 84) 4)+(K 84))/10)/10)/10)=coeff (R 85) 1 ∧
    highPairValue 2 4 0 ((5+((coeff (R 84) 4)+(K 84))/10)/10)=coeff (R 85) 2 ∧
    highPairValue 4 5 0 (((coeff (R 84) 4)+(K 84))/10)=coeff (R 85) 3 ∧
    highPairValue 5 (coeff (R 84) 4) 0 (K 84)=coeff (R 85) 4 at out85
  obtain ⟨a85,b85,c85,d85,f85lo,f85hi⟩ := original84_scalar
    (coeff (R 84) 4) (K 84)
    (coeff (R 85) 0) (coeff (R 85) 1) (coeff (R 85) 2) (coeff (R 85) 3) (coeff (R 85) 4)
    kb84 f84lo f84hi out85

  exact right228_phase85_prefix4469_fifth10to13_impossible
    R h hw5 a85 b85 c85 d85 f85lo f85hi

#print axioms right228_phase85_prefix4469_fifth10to13_impossible
#print axioms right228_phase84_prefix2245_fifth5to8_impossible
end N76RightPhaseEightyFourPrefix2245Fifth5To8Cut
