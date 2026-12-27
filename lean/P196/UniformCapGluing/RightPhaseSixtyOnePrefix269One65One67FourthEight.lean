import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual61[2,6,9], fourth61 in7/8, and actual drop3 exits65=67=1
force fourth61=8 and its same-row drop4 exit61=1. Independent widths>=5.
The retained61--65 flow and fourteen routine supports receive zero
repeated mathematical credit. No pending donor module is imported.
-/
namespace N76RightPhaseSixtyOnePrefix269One65One67FourthEight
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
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

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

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

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_carry_cases
    (d61 d63 d64 d65 d66 d67 e61 e63 e64 e65 e66 e67 : Nat)
    (he61 : e61≤1) (he63 : e63≤1) (he64 : e64≤1)
    (he65 : e65≤1) (he66 : e66≤1) (he67 : e67≤1)
    (hd61 : d61=7 ∨ d61=8)
    (h63 : d63=2*d61+e61)
    (h64 : d64+19=2*d63+e63)
    (h65 : d65=d64%10+5+(d64+e64)/10)
    (one65 : (d65+e65)/10=1)
    (h66 : d66=(d65+1)%10+(d65+e65)%10)
    (h67 : d67=d66%10+6+(d66+e66)/10)
    (one67 : (d67+e67)/10=1) :
    (d61=7 ∧ e61=0 ∧ e63=0 ∧ d64=9 ∧ d65=14+e64) ∨
      (d61=8 ∧ e61=1) := by
  have exact64 : d64=4*d61+2*e61+e63-19 := by omega
  have ce61 : e61=0 ∨ e61=1 := by omega
  have ce63 : e63=0 ∨ e63=1 := by omega
  have ce64 : e64=0 ∨ e64=1 := by omega
  have ce65 : e65=0 ∨ e65=1 := by omega
  have ce66 : e66=0 ∨ e66=1 := by omega
  have ce67 : e67=0 ∨ e67=1 := by omega
  rcases hd61 with hd|hd <;>
    rcases ce61 with h61|h61 <;>
      rcases ce63 with h63e|h63e <;>
        rcases ce64 with h64e|h64e <;>
          rcases ce65 with h65e|h65e <;>
            rcases ce66 with h66e|h66e <;>
              rcases ce67 with h67e|h67e <;>
                simp_all only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,
                  Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,
                  Nat.mul_zero,Nat.mul_one] <;>
                  first
                  | exact Or.inl ⟨by omega,by omega,by omega,by omega,by omega⟩
                  | exact Or.inr ⟨by omega,by omega⟩
                  | omega

private theorem first_family_fifth_impossible
    (d66 d67 f63 f64 f65 f66 f67 e64 e65 e66 e67
      g63 g64 g65 g66 g67 : Nat)
    (he64 : e64≤1) (he65 : e65≤1) (he66 : e66≤1) (he67 : e67≤1)
    (hg63 : g63≤1) (hg64 : g64≤1) (hg65 : g65≤1)
    (hg66 : g66≤1) (hg67 : g67≤1)
    (lower63 : 4≤f63) (upper63 : f63≤9)
    (zero63 : (f63+g63)/10=0)
    (fifth64 : f64=(f63+1)%10+(f63+g63)%10)
    (rel64 : e64=(f64+g64)/10)
    (fifth65 : f65=f64%10+(9+e64)%10)
    (rel65 : e65=(f65+g65)/10)
    (fifth66 : f66=(f65+1)%10+(f65+g65)%10)
    (rel66 : e66=(f66+g66)/10)
    (fifth67 : f67=(f66+d66/10)%10+(d66+e66)%10)
    (rel67 : e67=(f67+g67)/10)
    (fourth66 : d66=(14+e64+1)%10+(14+e64+e65)%10)
    (fourth67 : d67=d66%10+6+(d66+e66)/10)
    (one67 : (d67+e67)/10=1) : False := by
  have cases64 : e64=0 ∨ e64=1 := by omega
  rcases cases64 with zero64|one64
  · have f64small : f64≤9 := by omega
    have f63cases : f63=4 ∨ f63=5 ∨ f63=6 ∨ f63=7 ∨ f63=8 ∨ f63=9 := by omega
    have g63cases : g63=0 ∨ g63=1 := by omega
    have f64nine : f64=9 := by
      rcases f63cases with hf|hf|hf|hf|hf|hf <;>
        rcases g63cases with hg|hg <;>
          simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero,Nat.zero_add] <;> omega
    have f65eighteen : f65=18 := by
      simpa only [f64nine,zero64,Nat.reduceAdd,Nat.reduceMod] using fifth65
    have one65 : e65=1 := by omega
    have d66ten : d66=10 := by
      simpa only [zero64,one65,Nat.reduceAdd,Nat.reduceMod] using fourth66
    have q66 : (10+e66)/10=1 := by omega
    have d67seven : d67=7 := by
      simpa only [d66ten,q66,Nat.reduceAdd,Nat.reduceMod] using fourth67
    omega
  · have f65rem : f65=f64%10 := by
      simpa only [one64,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using fifth65
    have f65bound : f65≤9 := by
      have hmod := Nat.mod_lt f64 (by decide : 0<10)
      omega
    have cases65 : e65=0 ∨ e65=1 := by omega
    rcases cases65 with zero65|one65
    · have d66eleven : d66=11 := by
        simpa only [one64,zero65,Nat.reduceAdd,Nat.reduceMod] using fourth66
      have q66 : (11+e66)/10=1 := by omega
      have d67eight : d67=8 := by
        simpa only [d66eleven,q66,Nat.reduceAdd,Nat.reduceMod] using fourth67
      omega
    · have f65nine : f65=9 := by omega
      have g65one : g65=1 := by omega
      have f66zero : f66=0 := by
        simpa only [f65nine,g65one,Nat.reduceAdd,Nat.reduceMod] using fifth66
      have e66zero : e66=0 := by omega
      have d66twelve : d66=12 := by
        simpa only [one64,one65,Nat.reduceAdd,Nat.reduceMod] using fourth66
      have f67three : f67=3 := by
        simpa only [f66zero,d66twelve,e66zero,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using fifth67
      have e67zero : e67=0 := by omega
      have d67nine : d67=9 := by
        simpa only [d66twelve,e66zero,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using fourth67
      omega

/-- The two original late drop3 exits restrict the original fourth61 inlet. -/
theorem right228_phase61_prefix269_one65_one67_fourth_eight
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=9)
    (d61 : coeff (R 61) 3=7 ∨ coeff (R 61) 3=8)
    (one65 : exitCarry ((R 65).drop 3).reverse (tableFrame 65).highIn=1)
    (one67 : exitCarry ((R 67).drop 3).reverse (tableFrame 67).highIn=1) :
    coeff (R 61) 3=8 ∧
      exitCarry ((R 61).drop 4).reverse (tableFrame 61).highIn=1 := by
  have hw (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let S := fun t : Nat => (R t).drop 3
  let T := fun t : Nat => (R t).drop 4
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  change D 61=7 ∨ D 61=8 at d61
  have e61b : E 61≤1 := actual_suffix_bound R h (61 : Fin 228) 4
  have e62b : E 62≤1 := actual_suffix_bound R h (62 : Fin 228) 4
  have e63b : E 63≤1 := actual_suffix_bound R h (63 : Fin 228) 4
  have k62b : K 62≤1 := actual_suffix_bound R h (62 : Fin 228) 3
  have k64b : K 64≤1 := actual_suffix_bound R h (64 : Fin 228) 3
  have k65b : K 65≤1 := actual_suffix_bound R h (65 : Fin 228) 3
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k67b : K 67≤1 := actual_suffix_bound R h (67 : Fin 228) 3
  have k68b : K 68≤1 := actual_suffix_bound R h (68 : Fin 228) 3
  have rel61 : K 61=(D 61+E 61)/10 :=
    fourth_exit (R 61) (hw (61 : Fin 228)) _
  have zero61 : K 61=0 := by omega

  have row61 := split_three (R 61) (hw3 (61 : Fin 228))
  rw [a61,b61,c61] at row61
  change R 61=2::6::9::S 61 at row61
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have out62 := low_three (tableFrame 61) 4 2 6 9 0 4 8
    (S 61) (R 62) rfl rfl (hw3 (62 : Fin 228)) edge61
  change lowJointValue 2 6 0 ((9+K 61)/10)=
      (coeff (R 62) 0,coeff (R 62) 1) ∧
    lowJointValue 6 9 0 (K 61)=(coeff (R 62) 1,C 62) at out62
  have a62 : coeff (R 62) 0=4 := by
    simpa only [zero61,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out62.1).symm
  have b62 : coeff (R 62) 1=12 := by
    simpa only [zero61,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out62.1).symm
  have c62 : C 62=18 := by
    simpa only [zero61,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out62.2).symm
  clear row61 edge61 out62

  have row61four := split_four (R 61) (hw (61 : Fin 228))
  rw [a61,b61,c61] at row61four
  change R 61=2::6::9::D 61::T 61 at row61four
  have edge61four := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61four
  rw [row61four] at edge61four
  have fourth62 := congrArg Prod.snd
    (actual_low_value (tableFrame 61) [4,4,2,6] (T 61)
      ([8,8]++R 62) 9 (D 61) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 62) (hw (62 : Fin 228))) edge61four)
  change D 61%10+(D 61+E 61)%10=D 62 at fourth62
  have d62eq : D 62=2*D 61+E 61 := by omega
  have d62bounds : 14≤D 62 ∧ D 62≤17 := by omega
  clear row61four edge61four fourth62

  have row62 := split_three (R 62) (hw3 (62 : Fin 228))
  rw [a62,b62,show coeff (R 62) 2=18 from c62] at row62
  change R 62=4::12::18::S 62 at row62
  have edge62 := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at edge62
  rw [row62] at edge62
  have out63 := high_three (tableFrame 62) 8 4 12 18 0 8 16
    (S 62) (R 63) rfl rfl (hw3 (63 : Fin 228)) edge62
  change highPairValue 8 4 0 ((12+(18+K 62)/10)/10)=coeff (R 63) 0 ∧
    highPairValue 4 12 0 ((18+K 62)/10)=coeff (R 63) 1 ∧
    highPairValue 12 18 0 (K 62)=C 63 at out63
  have q62 : (18+K 62)/10=1 := by omega
  have a63 : coeff (R 63) 0=12 := by
    simpa only [highPairValue,q62,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.1.symm
  have b63 : coeff (R 63) 1=7 := by
    simpa only [highPairValue,q62,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.1.symm
  have c63 : C 63=12 := by
    simpa only [highPairValue,q62,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.2.symm
  clear row62 edge62 out63

  have row62four := split_four (R 62) (hw (62 : Fin 228))
  rw [a62,b62,show coeff (R 62) 2=18 from c62] at row62four
  change R 62=4::12::18::D 62::T 62 at row62four
  have edge62four := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at edge62four
  rw [row62four] at edge62four
  have fourth63 := actual_high_value (tableFrame 62) [8,8,4,12] (T 62)
    ([16,16]++R 63) 18 (D 62) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 63) (hw (63 : Fin 228))) edge62four
  change highPairValue 18 (D 62) 1 (E 62)=D 63 at fourth63
  have q62four : (D 62+E 62)/10=1 := by omega
  simp only [highPairValue,q62four,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod] at fourth63
  have d63eq : D 63=D 62 := by omega
  have rel63 : K 63=(D 63+E 63)/10 :=
    fourth_exit (R 63) (hw (63 : Fin 228)) _
  have one63 : K 63=1 := by omega
  clear row62four edge62four fourth63

  have row63 := split_three (R 63) (hw3 (63 : Fin 228))
  rw [a63,b63,show coeff (R 63) 2=12 from c63] at row63
  change R 63=12::7::12::S 63 at row63
  have edge63 := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at edge63
  rw [row63] at edge63
  have out64 := low_three (tableFrame 63) 16 12 7 12 1 7 14
    (S 63) (R 64) rfl rfl (hw3 (64 : Fin 228)) edge63
  change lowJointValue 12 7 1 ((12+K 63)/10)=
      (coeff (R 64) 0,coeff (R 64) 1) ∧
    lowJointValue 7 12 1 (K 63)=(coeff (R 64) 1,C 64) at out64
  have a64 : coeff (R 64) 0=5 := by
    simpa only [one63,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out64.1).symm
  have b64 : coeff (R 64) 1=16 := by
    simpa only [one63,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out64.1).symm
  have c64 : C 64=5 := by
    simpa only [one63,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out64.2).symm
  clear row63 edge63 out64

  have row64 := split_three (R 64) (hw3 (64 : Fin 228))
  rw [a64,b64,show coeff (R 64) 2=5 from c64] at row64
  change R 64=5::16::5::S 64 at row64
  have edge64 := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at edge64
  rw [row64] at edge64
  have out65 := high_three (tableFrame 64) 14 5 16 5 1 5 10
    (S 64) (R 65) rfl rfl (hw3 (65 : Fin 228)) edge64
  change highPairValue 14 5 1 ((16+(5+K 64)/10)/10)=coeff (R 65) 0 ∧
    highPairValue 5 16 1 ((5+K 64)/10)=coeff (R 65) 1 ∧
    highPairValue 16 5 0 (K 64)=C 65 at out65
  have q64 : (5+K 64)/10=0 := by omega
  have a65 : coeff (R 65) 0=10 := by
    simpa only [highPairValue,q64,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.1.symm
  have b65 : coeff (R 65) 1=12 := by
    simpa only [highPairValue,q64,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.2.1.symm
  have c65 : C 65=12 := by
    simpa only [highPairValue,q64,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.2.2.symm
  clear row64 edge64 out65

  have row65 := split_three (R 65) (hw3 (65 : Fin 228))
  rw [a65,b65,show coeff (R 65) 2=12 from c65] at row65
  change R 65=10::12::12::S 65 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have out66 := low_three (tableFrame 65) 10 10 12 12 1 1 2
    (S 65) (R 66) rfl rfl (hw3 (66 : Fin 228)) edge65
  change lowJointValue 10 12 1 ((12+K 65)/10)=
      (coeff (R 66) 0,coeff (R 66) 1) ∧
    lowJointValue 12 12 1 (K 65)=(coeff (R 66) 1,C 66) at out66
  have q65 : (12+K 65)/10=1 := by omega
  have a66 : coeff (R 66) 0=2 := by
    simpa only [lowJointValue,q65,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out66.1).symm
  have b66 : coeff (R 66) 1=6 := by
    simpa only [lowJointValue,lowPairValue,q65,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd out66.1).symm
  have third66 := congrArg Prod.snd out66.2
  change 3+(12+K 65)%10=C 66 at third66
  have rem65 : (12+K 65)%10=2+K 65 := by omega
  rw [rem65] at third66
  have c66 : C 66=5+K 65 := by omega
  clear row65 edge65 out66 third66

  change K 65=1 at one65
  change K 67=1 at one67
  change D 61=8 ∧ E 61=1
  have e64b : E 64≤1 := actual_suffix_bound R h (64 : Fin 228) 4
  have e65b : E 65≤1 := actual_suffix_bound R h (65 : Fin 228) 4
  have e66b : E 66≤1 := actual_suffix_bound R h (66 : Fin 228) 4
  have e67b : E 67≤1 := actual_suffix_bound R h (67 : Fin 228) 4
  have rel64 : K 64=(D 64+E 64)/10 :=
    fourth_exit (R 64) (hw (64 : Fin 228)) _
  have rel65 : K 65=(D 65+E 65)/10 :=
    fourth_exit (R 65) (hw (65 : Fin 228)) _
  have rel66 : K 66=(D 66+E 66)/10 :=
    fourth_exit (R 66) (hw (66 : Fin 228)) _
  have rel67 : K 67=(D 67+E 67)/10 :=
    fourth_exit (R 67) (hw (67 : Fin 228)) _

  have row63four := split_four (R 63) (hw (63 : Fin 228))
  rw [a63,b63,show coeff (R 63) 2=12 from c63] at row63four
  change R 63=12::7::12::D 63::T 63 at row63four
  have edge63four := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at edge63four
  rw [row63four] at edge63four
  have fourth64 := congrArg Prod.snd
    (actual_low_value (tableFrame 63) [16,16,12,7] (T 63)
      ([14,14]++R 64) 12 (D 63) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 64) (hw (64 : Fin 228))) edge63four)
  change (D 63+1)%10+(D 63+E 63)%10=D 64 at fourth64
  have rem63a : (D 63+1)%10+10=D 63+1 := by omega
  have rem63b : (D 63+E 63)%10+10=D 63+E 63 := by omega
  have d64eq : D 64+19=2*D 63+E 63 := by omega
  have d64bounds : 9≤D 64 ∧ D 64≤16 := by omega
  clear row63four edge63four fourth64

  have row64four := split_four (R 64) (hw (64 : Fin 228))
  rw [a64,b64,show coeff (R 64) 2=5 from c64] at row64four
  change R 64=5::16::5::D 64::T 64 at row64four
  have edge64four := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at edge64four
  rw [row64four] at edge64four
  have fourth65 := actual_high_value (tableFrame 64) [14,14,5,16] (T 64)
    ([10,10]++R 65) 5 (D 64) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 65) (hw (65 : Fin 228))) edge64four
  change D 64%10+(5+(D 64+E 64)/10)%10=D 65 at fourth65
  rw [←rel64] at fourth65
  have rem64 : (5+K 64)%10=5+K 64 := Nat.mod_eq_of_lt (by omega)
  rw [rem64] at fourth65
  have d65eq : D 65=D 64%10+5+K 64 := by omega
  clear row64four edge64four fourth65

  have row65four := split_four (R 65) (hw (65 : Fin 228))
  rw [a65,b65,show coeff (R 65) 2=12 from c65] at row65four
  change R 65=10::12::12::D 65::T 65 at row65four
  have edge65four := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65four
  rw [row65four] at edge65four
  have fourth66 := congrArg Prod.snd
    (actual_low_value (tableFrame 65) [10,10,10,12] (T 65)
      ([2,2]++R 66) 12 (D 65) 1 1 2 4 rfl rfl
      (padded_four_bound 2 (R 66) (hw (66 : Fin 228))) edge65four)
  change (D 65+1)%10+(D 65+E 65)%10=D 66 at fourth66
  have d66eq : D 66=(D 65+1)%10+(D 65+E 65)%10 := fourth66.symm
  clear row65four edge65four fourth66

  have c66six : C 66=6 := by omega
  have row66four := split_four (R 66) (hw (66 : Fin 228))
  rw [a66,b66,show coeff (R 66) 2=6 from c66six] at row66four
  change R 66=2::6::6::D 66::T 66 at row66four
  have edge66four := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66four
  rw [row66four] at edge66four
  have fourth67 := actual_high_value (tableFrame 66) [2,2,2,6] (T 66)
    ([4,4]++R 67) 6 (D 66) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 67) (hw (67 : Fin 228))) edge66four
  change D 66%10+(6+(D 66+E 66)/10)%10=D 67 at fourth67
  have rem66four : (6+(D 66+E 66)/10)%10=6+(D 66+E 66)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [rem66four] at fourth67
  have d67eq : D 67=D 66%10+6+(D 66+E 66)/10 := by
    simpa only [Nat.add_assoc] using fourth67.symm
  clear row66four edge66four fourth67

  have d63scalar : D 63=2*D 61+E 61 := d63eq.trans d62eq
  have d65scalar : D 65=D 64%10+5+(D 64+E 64)/10 := by
    simpa only [rel64] using d65eq
  have one65scalar : (D 65+E 65)/10=1 := by rw [←rel65,one65]
  have one67scalar : (D 67+E 67)/10=1 := by rw [←rel67,one67]
  have options := fourth_carry_cases
    (D 61) (D 63) (D 64) (D 65) (D 66) (D 67)
    (E 61) (E 63) (E 64) (E 65) (E 66) (E 67)
    e61b e63b e64b e65b e66b e67b d61 d63scalar d64eq
    d65scalar one65scalar d66eq d67eq one67scalar
  rcases options with ⟨d61seven,e61zero,e63zero,d64nine,d65selected⟩|selected
  ·
    let F := fun t : Nat => coeff (R t) 4
    let U := fun t : Nat => (R t).drop 5
    let G := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
    have d62fourteen : D 62=14 := by omega
    have d63fourteen : D 63=14 := by omega
    have g63b : G 63≤1 := actual_suffix_bound R h (63 : Fin 228) 5
    have g64b : G 64≤1 := actual_suffix_bound R h (64 : Fin 228) 5
    have g65b : G 65≤1 := actual_suffix_bound R h (65 : Fin 228) 5
    have g66b : G 66≤1 := actual_suffix_bound R h (66 : Fin 228) 5
    have g67b : G 67≤1 := actual_suffix_bound R h (67 : Fin 228) 5
    have relE62 : E 62=(F 62+G 62)/10 := fifth_exit (R 62) (hw5 62) _
    have relE63 : E 63=(F 63+G 63)/10 := fifth_exit (R 63) (hw5 63) _
    have relE64 : E 64=(F 64+G 64)/10 := fifth_exit (R 64) (hw5 64) _
    have relE65 : E 65=(F 65+G 65)/10 := fifth_exit (R 65) (hw5 65) _
    have relE66 : E 66=(F 66+G 66)/10 := fifth_exit (R 66) (hw5 66) _
    have relE67 : E 67=(F 67+G 67)/10 := fifth_exit (R 67) (hw5 67) _
  
    have row62five := split_five (R 62) (hw5 62)
    rw [a62,b62,show coeff (R 62) 2=18 from c62,
      show coeff (R 62) 3=14 from d62fourteen] at row62five
    change R 62=4::12::18::14::F 62::U 62 at row62five
    have edge62five := h 62 (by decide)
    change Accept (rightFrame (tableFrame 62) 0 8 16)
      ([8,8]++R 62) ([16,16]++R 63) at edge62five
    rw [row62five] at edge62five
    have fifth63 := actual_high_value (tableFrame 62)
      [8,8,4,12,18] (U 62) ([16,16]++R 63)
      14 (F 62) 0 8 16 6 rfl rfl
      (padded_five_bound 16 (R 63) (hw5 63)) edge62five
    change (F 62+1)%10+(14+(F 62+G 62)/10)%10=F 63 at fifth63
    rw [←relE62] at fifth63
    have remE62 : (14+E 62)%10=4+E 62 := by omega
    rw [remE62] at fifth63
    have lower63 : 4≤F 63 := by omega
    have zero63 : (F 63+G 63)/10=0 := by rw [←relE63,e63zero]
    have upper63 : F 63≤9 := by omega
    clear row62five edge62five fifth63
  
    have row63five := split_five (R 63) (hw5 63)
    rw [a63,b63,show coeff (R 63) 2=12 from c63,
      show coeff (R 63) 3=14 from d63fourteen] at row63five
    change R 63=12::7::12::14::F 63::U 63 at row63five
    have edge63five := h 63 (by decide)
    change Accept (rightFrame (tableFrame 63) 1 7 14)
      ([16,16]++R 63) ([14,14]++R 64) at edge63five
    rw [row63five] at edge63five
    have fifth64 := congrArg Prod.snd (actual_low_value (tableFrame 63)
      [16,16,12,7,12] (U 63) ([14,14]++R 64)
      14 (F 63) 1 7 14 5 rfl rfl
      (padded_five_bound 14 (R 64) (hw5 64)) edge63five)
    change (F 63+1)%10+(F 63+G 63)%10=F 64 at fifth64
    have f64eq : F 64=(F 63+1)%10+(F 63+G 63)%10 := fifth64.symm
    clear row63five edge63five fifth64
  
    have row64five := split_five (R 64) (hw5 64)
    rw [a64,b64,show coeff (R 64) 2=5 from c64,
      show coeff (R 64) 3=9 from d64nine] at row64five
    change R 64=5::16::5::9::F 64::U 64 at row64five
    have edge64five := h 64 (by decide)
    change Accept (rightFrame (tableFrame 64) 1 5 10)
      ([14,14]++R 64) ([10,10]++R 65) at edge64five
    rw [row64five] at edge64five
    have fifth65 := actual_high_value (tableFrame 64)
      [14,14,5,16,5] (U 64) ([10,10]++R 65)
      9 (F 64) 1 5 10 6 rfl rfl
      (padded_five_bound 10 (R 65) (hw5 65)) edge64five
    change F 64%10+(9+(F 64+G 64)/10)%10=F 65 at fifth65
    rw [←relE64] at fifth65
    have f65eq : F 65=F 64%10+(9+E 64)%10 := fifth65.symm
    clear row64five edge64five fifth65
  
    have row65five := split_five (R 65) (hw5 65)
    rw [a65,b65,show coeff (R 65) 2=12 from c65] at row65five
    change R 65=10::12::12::D 65::F 65::U 65 at row65five
    have edge65five := h 65 (by decide)
    change Accept (rightFrame (tableFrame 65) 1 1 2)
      ([10,10]++R 65) ([2,2]++R 66) at edge65five
    rw [row65five] at edge65five
    have fifth66 := congrArg Prod.snd (actual_low_value (tableFrame 65)
      [10,10,10,12,12] (U 65) ([2,2]++R 66)
      (D 65) (F 65) 1 1 2 5 rfl rfl
      (padded_five_bound 2 (R 66) (hw5 66)) edge65five)
    change (F 65+(D 65+1)/10)%10+(F 65+G 65)%10=F 66 at fifth66
    have carryD65 : (D 65+1)/10=1 := by omega
    rw [carryD65] at fifth66
    have f66eq : F 66=(F 65+1)%10+(F 65+G 65)%10 := fifth66.symm
    clear row65five edge65five fifth66
  
    have row66five := split_five (R 66) (hw5 66)
    rw [a66,b66,show coeff (R 66) 2=6 from c66six] at row66five
    change R 66=2::6::6::D 66::F 66::U 66 at row66five
    have edge66five := h 66 (by decide)
    change Accept (rightFrame (tableFrame 66) 0 2 4)
      ([2,2]++R 66) ([4,4]++R 67) at edge66five
    rw [row66five] at edge66five
    have fifth67 := actual_high_value (tableFrame 66)
      [2,2,2,6,6] (U 66) ([4,4]++R 67)
      (D 66) (F 66) 0 2 4 6 rfl rfl
      (padded_five_bound 4 (R 67) (hw5 67)) edge66five
    change (F 66+D 66/10)%10+(D 66+(F 66+G 66)/10)%10=F 67 at fifth67
    rw [←relE66] at fifth67
    have f67eq : F 67=(F 66+D 66/10)%10+(D 66+E 66)%10 := fifth67.symm
    clear row66five edge66five fifth67
  
    have d66scalar : D 66=(14+E 64+1)%10+(14+E 64+E 65)%10 := by
      simpa only [d65selected] using d66eq
    exact False.elim (first_family_fifth_impossible
      (D 66) (D 67) (F 63) (F 64) (F 65) (F 66) (F 67)
      (E 64) (E 65) (E 66) (E 67) (G 63) (G 64) (G 65) (G 66) (G 67)
      e64b e65b e66b e67b g63b g64b g65b g66b g67b
      lower63 upper63 zero63 f64eq relE64 f65eq relE65 f66eq relE66
      f67eq relE67 d66scalar d67eq one67scalar)
  · exact selected

end N76RightPhaseSixtyOnePrefix269One65One67FourthEight

#print axioms N76RightPhaseSixtyOnePrefix269One65One67FourthEight.right228_phase61_prefix269_one65_one67_fourth_eight
