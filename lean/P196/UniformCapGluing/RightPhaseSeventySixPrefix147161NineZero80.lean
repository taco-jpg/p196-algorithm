import P196.UniformCapGluing.RightPhaseSeventySixPrefix147161NineNext
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147161LateCarries
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147UpperThirdCarries
import P196.UniformCapGluing.RightPhaseSeventySixPrefix145To147Carries
import P196.UniformCapGluing.RightPhaseEightyPrefix817121899NoOneFifth
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Connect the actual original76[14,7,16,1], fifth77=9 branch to the
original80 zero-carry restriction, retaining every original phase and
the actual nested suffixes. Imported reductions receive no repeated credit.
-/
namespace N76RightPhaseSeventySixPrefix147161NineZero80
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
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

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem low_six
    (f : CapFrame) (u a b c d e x l digit v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 6≤Z.length)
    (he : Accept (rightFrame f l digit v)
      (u::u::a::b::c::d::e::x::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+(d+(e+(x+k)/10)/10)/10)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue c d (exitCarry [u,u,a,b] l) ((e+(x+k)/10)/10)=
      (coeff Z 2,coeff Z 3) ∧
    lowJointValue e x (exitCarry [u,u,a,b,c,d] l) (k)=
      (coeff Z 4,coeff Z 5) := by
  have bound : 7<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::d::e::x::T) ([v,v]++Z)
    a b l digit v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h0
  have h2 := actual_low_value f [u,u,a,b] (e::x::T) ([v,v]++Z)
    c d l digit v 4 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length=0+4 from rfl))
    (by omega) he
  rw [reverse_exit,reverse_exit] at h2
  have h4 := actual_low_value f [u,u,a,b,c,d] T ([v,v]++Z)
    e x l digit v 6 hh
    (by simpa only [hm] using (show ([u,u,a,b,c,d] : List Nat).length=0+6 from rfl))
    (by omega) he
  exact ⟨h0,h2,h4⟩

theorem right228_phase76_prefix147161_fifth77_nine_zero80
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7)
    (c76 : coeff (R 76) 2=16) (d76 : coeff (R 76) 3=1)
    (f77 : coeff (R 77) 4=9) :
    (∀ p : Fin 228,6≤(R p).length) ∧
    coeff (R 80) 0=8 ∧ coeff (R 80) 1=17 ∧
    coeff (R 80) 2=12 ∧ coeff (R 80) 3=18 ∧
    coeff (R 80) 4=9 ∧ coeff (R 80) 5=9 ∧
    exitCarry ((R 80).drop 5).reverse (tableFrame 4).highIn=0 ∧
    exitCarry ((R 80).drop 6).reverse (tableFrame 4).highIn=0 := by
  obtain ⟨hw6,_,f79,_,_,_,_,x79,i79⟩ :=
    N76RightPhaseSeventySixPrefix147161NineNext.right228_phase76_prefix147161_fifth77_nine_sixth_descent
      R h hw a76 b76 c76 d76 f77
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have prior :=
    N76RightPhaseSeventySixPrefix145To147Carries.right228_phase76_prefix145_to147_carry_refinement
      R h hw3 7 (Or.inr (Or.inr rfl)) a76 b76
  obtain ⟨_,_,_,_,_,a79,b79raw,_,_,_,_⟩ := prior
  have upper :=
    N76RightPhaseSeventySixPrefix147UpperThirdCarries.right228_phase76_prefix147_upper_third_carry_refinement
      R h hw3 a76 b76 (by omega) (by omega)
  obtain ⟨_,q77,_,_,_,_,_,sixteen⟩ := upper
  change exitCarry ((R 77).drop 2).reverse (tableFrame 1).highIn=1 at q77
  change coeff (R 79) 1=7+
    exitCarry ((R 77).drop 2).reverse (tableFrame 1).highIn at b79raw
  have b79 : coeff (R 79) 1=8 := by
    simpa only [q77,Nat.reduceAdd] using b79raw
  have upper16 := sixteen c76
  let K78 := exitCarry ((R 78).drop 3).reverse (tableFrame 2).highIn
  let E78 := exitCarry ((R 78).drop 4).reverse (tableFrame 2).highIn
  have c79rel : coeff (R 79) 2=15+K78 := upper16.2.2.2
  have late :=
    N76RightPhaseSeventySixPrefix147161LateCarries.right228_phase76_prefix147161_late_carries
      R h hw a76 b76 c76 d76
  have d78 : coeff (R 78) 3=18 := late.2.2.2.1
  have d79 : coeff (R 79) 3=8 := late.2.2.2.2.1
  have e78bound : E78≤1 := actual_suffix_bound R h (78 : Fin 228) 4
  have k78rel := fourth_exit (R 78) (hw (78 : Fin 228)) (tableFrame 2).highIn
  change K78=(coeff (R 78) 3+E78)/10 at k78rel
  have k78 : K78=1 := by rw [d78] at k78rel; omega
  have c79 : coeff (R 79) 2=16 := by
    simpa only [k78,Nat.reduceAdd] using c79rel

  let I79 := exitCarry ((R 79).drop 6).reverse (tableFrame 3).highIn
  change I79=1 at i79
  have row79 := split_six (R 79) (hw6 (79 : Fin 228))
  rw [a79,b79,c79,d79,f79,x79] at row79
  have edge79 := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79
  rw [row79] at edge79
  have out80 := low_six (tableFrame 3) 4 4 8 16 8 9 9 0 4 8
    ((R 79).drop 6) (R 80) rfl rfl (hw6 (80 : Fin 228)) edge79
  change lowJointValue 4 8 0 ((16+(8+(9+(9+I79)/10)/10)/10)/10)=
      (coeff (R 80) 0,coeff (R 80) 1) ∧
    lowJointValue 16 8 0 ((9+(9+I79)/10)/10)=
      (coeff (R 80) 2,coeff (R 80) 3) ∧
    lowJointValue 9 9 0 I79=(coeff (R 80) 4,coeff (R 80) 5) at out80
  rw [i79] at out80
  have prefix80 : coeff (R 80) 0=8 ∧ coeff (R 80) 1=17 ∧
      coeff (R 80) 2=12 ∧ coeff (R 80) 3=18 ∧
      coeff (R 80) 4=9 ∧ coeff (R 80) 5=9 := by
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Prod.mk.injEq] at out80
    omega
  obtain ⟨a80,b80,c80,d80,f80,x80⟩ := prefix80
  let G80 := exitCarry ((R 80).drop 5).reverse (tableFrame 4).highIn
  let I80 := exitCarry ((R 80).drop 6).reverse (tableFrame 4).highIn
  have g80bound : G80≤1 := actual_suffix_bound R h (80 : Fin 228) 5
  have g80cases : G80=0 ∨ G80=1 := by omega
  have g80 : G80=0 := by
    rcases g80cases with zero|one
    · exact zero
    · exact False.elim
        (N76RightPhaseEightyPrefix817121899NoOneFifth.right228_phase80_prefix817121899_one_fifth_impossible
          R h hw6 a80 b80 c80 d80 f80 x80 one)
  have i80bound : I80≤1 := actual_suffix_bound R h (80 : Fin 228) 6
  have tail80 := sixth_exit (R 80) (hw6 (80 : Fin 228)) (tableFrame 4).highIn
  change G80=(coeff (R 80) 5+I80)/10 at tail80
  rw [g80,x80] at tail80
  have i80 : I80=0 := by omega
  exact ⟨hw6,a80,b80,c80,d80,f80,x80,g80,i80⟩

#print axioms right228_phase76_prefix147161_fifth77_nine_zero80
end N76RightPhaseSeventySixPrefix147161NineZero80
