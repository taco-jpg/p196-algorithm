import P196.UniformCapGluing.RightPhaseThirtyEightPrefix4410

/-!
SOURCE ONLY, UNCOMPILED, OUTSIDE ALL FROZEN NATIVE INPUTS.

This conditional physical cut starts from the actual phase32 prefix
[17,3,9,9], reverse drop-four exits E32=0 and E33=1. It excludes E35=1
using the complete original edges32 through37 and the separately
proposed actual phase38 prefix exclusion.

Every fourth-coefficient recurrence keeps the actual same-word suffix.
The low inlet and replacement digit are the original six-cycle collar
parameters, including the nonzero low inlets at phases33,34,35.
Widths are independently variable and only bounded below by four.
-/
namespace N76RightPhaseThirtyTwoZeroThenOne
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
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

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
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

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
private theorem actual_high_three
    (f : CapFrame) (u v l d a b c : Nat) (T Z : List Nat)
    (hH : f.highLeft0.length=1) (hZ : f.targetLeft.length=0)
    (h0 : exitCarry [u] l=u/10)
    (hL : exitCarry [u,u] l=u/10) (hz : 3≤Z.length)
    (edge : Accept (rightFrame f l d v) ([u,u]++a::b::c::T) ([v,v]++Z)) :
    highPairValue u a (u/10)
        ((b+(c+exitCarry T.reverse f.highIn)/10)/10)=coeff Z 0 ∧
    highPairValue a b (u/10)
        ((c+exitCarry T.reverse f.highIn)/10)=coeff Z 1 ∧
    highPairValue b c ((a+u/10)/10)
        (exitCarry T.reverse f.highIn)=coeff Z 2 := by
  have zlen : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pa := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hH (by simp [hZ]) (by omega) edge
  have pb := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hH (by simp [hZ]) (by omega) edge
  have pc := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hH (by simp [hZ]) zlen edge
  have low3 : exitCarry [u,u,a] l=(a+u/10)/10 := by
    change exitCarry ([u,u]++[a]) l=(a+u/10)/10
    rw [exit_append,hL]
    rfl
  rw [h0,reverse_exit,reverse_exit] at pa
  rw [hL,reverse_exit] at pb
  rw [low3] at pc
  exact ⟨pa,pb,pc⟩

/- Exact private support from the repaired Phase38 proposal; zero new credit. -/
private theorem actual_low_three
    (f : CapFrame) (u v l d a b c : Nat) (T Z : List Nat)
    (hH : f.highLeft0.length=0) (hZ : f.targetLeft.length=0)
    (hL : exitCarry [u,u] l=u/10) (hz : 3≤Z.length)
    (edge : Accept (rightFrame f l d v) ([u,u]++a::b::c::T) ([v,v]++Z)) :
    lowJointValue a b (u/10)
        ((c+exitCarry T.reverse f.highIn)/10)=(coeff Z 0,coeff Z 1) ∧
    lowJointValue b c ((a+u/10)/10)
        (exitCarry T.reverse f.highIn)=(coeff Z 1,coeff Z 2) := by
  have zlen : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pab := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hH (by simp [hZ]) (by omega) edge
  have pbc := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hH (by simp [hZ]) zlen edge
  have low3 : exitCarry [u,u,a] l=(a+u/10)/10 := by
    change exitCarry ([u,u]++[a]) l=(a+u/10)/10
    rw [exit_append,hL]
    rfl
  rw [hL,reverse_exit] at pab
  rw [low3] at pbc
  exact ⟨pab,pbc⟩

/- Exact private splitting support from the pending actual C14 adapter. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem actual_high_four
    (f : CapFrame) (u v l g a b c d : Nat) (T Z : List Nat)
    (hH : f.highLeft0.length=1) (hZ : f.targetLeft.length=0)
    (h0 : exitCarry [u] l=u/10)
    (hL : exitCarry [u,u] l=u/10) (hz : 4≤Z.length)
    (edge : Accept (rightFrame f l g v)
      ([u,u]++a::b::c::d::T) ([v,v]++Z)) :
    highPairValue u a (u/10)
      ((b+(c+(d+exitCarry T.reverse f.highIn)/10)/10)/10)=coeff Z 0 ∧
    highPairValue a b (u/10)
      ((c+(d+exitCarry T.reverse f.highIn)/10)/10)=coeff Z 1 ∧
    highPairValue b c ((a+u/10)/10)
      ((d+exitCarry T.reverse f.highIn)/10)=coeff Z 2 ∧
    highPairValue c d ((b+(a+u/10)/10)/10)
      (exitCarry T.reverse f.highIn)=coeff Z 3 := by
  obtain ⟨pa,pb,pc⟩ :=
    actual_high_three f u v l g a b c (d::T) Z hH hZ h0 hL (by omega) edge
  rw [reverse_exit] at pa pb pc
  have zlen : 5<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pd := actual_high_value f [u,u,a,b] T ([v,v]++Z)
    c d l g v 5 hH (by simp [hZ]) zlen edge
  have low4 : exitCarry [u,u,a,b] l=(b+(a+u/10)/10)/10 := by
    change exitCarry ([u,u]++[a,b]) l=(b+(a+u/10)/10)/10
    rw [exit_append,hL]
    rfl
  rw [low4] at pd
  exact ⟨pa,pb,pc,pd⟩

private theorem actual_low_four
    (f : CapFrame) (u v l g a b c d : Nat) (T Z : List Nat)
    (hH : f.highLeft0.length=0) (hZ : f.targetLeft.length=0)
    (hL : exitCarry [u,u] l=u/10) (hz : 4≤Z.length)
    (edge : Accept (rightFrame f l g v)
      ([u,u]++a::b::c::d::T) ([v,v]++Z)) :
    lowJointValue a b (u/10)
      ((c+(d+exitCarry T.reverse f.highIn)/10)/10)=(coeff Z 0,coeff Z 1) ∧
    lowJointValue b c ((a+u/10)/10)
      ((d+exitCarry T.reverse f.highIn)/10)=(coeff Z 1,coeff Z 2) ∧
    lowJointValue c d ((b+(a+u/10)/10)/10)
      (exitCarry T.reverse f.highIn)=(coeff Z 2,coeff Z 3) := by
  obtain ⟨pab,pbc⟩ :=
    actual_low_three f u v l g a b c (d::T) Z hH hZ hL (by omega) edge
  rw [reverse_exit] at pab pbc
  have zlen : 5<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pcd := actual_low_value f [u,u,a,b] T ([v,v]++Z)
    c d l g v 4 hH (by simp [hZ]) zlen edge
  have low4 : exitCarry [u,u,a,b] l=(b+(a+u/10)/10)/10 := by
    change exitCarry ([u,u]++[a,b]) l=(b+(a+u/10)/10)/10
    rw [exit_append,hL]
    rfl
  rw [low4] at pcd
  exact ⟨pab,pbc,pcd⟩

/-- The actual phase32 prefix and two actual suffix exits force E35=0.
No independent exterior carry is introduced. -/
theorem right228_phase32_prefix17399_zero32_one33_forces_zero35
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a32 : coeff (R 32) 0=17) (b32 : coeff (R 32) 1=3)
    (c32 : coeff (R 32) 2=9) (d32 : coeff (R 32) 3=9)
    (e32 : exitCarry ((R 32).drop 4).reverse (tableFrame 32).highIn=0)
    (e33 : exitCarry ((R 33).drop 4).reverse (tableFrame 33).highIn=1) :
    exitCarry ((R 35).drop 4).reverse (tableFrame 35).highIn=0 := by
  let T := fun p : Nat => (R p).drop 4
  let E := fun p : Nat => exitCarry (T p).reverse (tableFrame (p%76)).highIn
  have ebound (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have he32 : E 32=0 := e32
  have he33 : E 33=1 := e33
  have he34 : E 34≤1 := ebound (34 : Fin 228)
  have he35 : E 35≤1 := ebound (35 : Fin 228)
  have he36 : E 36≤1 := ebound (36 : Fin 228)
  have he37 : E 37≤1 := ebound (37 : Fin 228)
  change E 35=0
  rcases carry_cases (E 35) he35 with zero35|one35
  · exact zero35
  · exfalso
    have row32 := split_four (R 32) (hw (32 : Fin 228))
    rw [a32,b32,c32,d32] at row32
    change R 32=17::3::9::9::T 32 at row32
    have edge32 := h 32 (by decide)
    change Accept (rightFrame (tableFrame 32) 0 8 16)
      ([8,8]++R 32) ([16,16]++R 33) at edge32
    rw [row32] at edge32
    obtain ⟨p32a,p32b,p32c,p32d⟩ :=
      actual_high_four (tableFrame 32) 8 16 0 8 17 3 9 9 (T 32) (R 33)
        (by rfl) (by rfl) (by rfl) (by rfl) (hw (33 : Fin 228)) edge32
    change highPairValue 8 17 0 ((3+(9+(9+E 32)/10)/10)/10)=coeff (R 33) 0 at p32a
    change highPairValue 17 3 0 ((9+(9+E 32)/10)/10)=coeff (R 33) 1 at p32b
    change highPairValue 3 9 1 ((9+E 32)/10)=coeff (R 33) 2 at p32c
    change highPairValue 9 9 0 (E 32)=coeff (R 33) 3 at p32d
    rw [he32] at p32a p32b p32c p32d
    have values33 : coeff (R 33) 0=16 ∧ coeff (R 33) 1=11 ∧
        coeff (R 33) 2=12 ∧ coeff (R 33) 3=18 := by
      simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using
        And.intro p32a.symm (And.intro p32b.symm (And.intro p32c.symm p32d.symm))

    have row33 := split_four (R 33) (hw (33 : Fin 228))
    rw [values33.1,values33.2.1,values33.2.2.1,values33.2.2.2] at row33
    change R 33=16::11::12::18::T 33 at row33
    have edge33 := h 33 (by decide)
    change Accept (rightFrame (tableFrame 33) 1 7 14)
      ([16,16]++R 33) ([14,14]++R 34) at edge33
    rw [row33] at edge33
    obtain ⟨p33ab,p33bc,p33cd⟩ :=
      actual_low_four (tableFrame 33) 16 14 1 7 16 11 12 18 (T 33) (R 34)
        (by rfl) (by rfl) (by rfl) (hw (34 : Fin 228)) edge33
    change lowJointValue 16 11 1 ((12+(18+E 33)/10)/10)=
      (coeff (R 34) 0,coeff (R 34) 1) at p33ab
    change lowJointValue 11 12 1 ((18+E 33)/10)=
      (coeff (R 34) 1,coeff (R 34) 2) at p33bc
    change lowJointValue 12 18 1 (E 33)=
      (coeff (R 34) 2,coeff (R 34) 3) at p33cd
    rw [he33] at p33ab p33bc p33cd
    have values34 : coeff (R 34) 0=14 ∧ coeff (R 34) 1=4 ∧
        coeff (R 34) 2=6 ∧ coeff (R 34) 3=18 := by
      have pa := congrArg Prod.fst p33ab
      have pb := congrArg Prod.snd p33ab
      have pc := congrArg Prod.snd p33bc
      have pd := congrArg Prod.snd p33cd
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using
        And.intro pa.symm (And.intro pb.symm (And.intro pc.symm pd.symm))

    have row34 := split_four (R 34) (hw (34 : Fin 228))
    rw [values34.1,values34.2.1,values34.2.2.1,values34.2.2.2] at row34
    change R 34=14::4::6::18::T 34 at row34
    have edge34 := h 34 (by decide)
    change Accept (rightFrame (tableFrame 34) 1 5 10)
      ([14,14]++R 34) ([10,10]++R 35) at edge34
    rw [row34] at edge34
    obtain ⟨p34a,p34b,p34c,p34d⟩ :=
      actual_high_four (tableFrame 34) 14 10 1 5 14 4 6 18 (T 34) (R 35)
        (by rfl) (by rfl) (by rfl) (by rfl) (hw (35 : Fin 228)) edge34
    change highPairValue 14 14 1 ((4+(6+(18+E 34)/10)/10)/10)=coeff (R 35) 0 at p34a
    change highPairValue 14 4 1 ((6+(18+E 34)/10)/10)=coeff (R 35) 1 at p34b
    change highPairValue 4 6 1 ((18+E 34)/10)=coeff (R 35) 2 at p34c
    change highPairValue 6 18 0 (E 34)=coeff (R 35) 3 at p34d
    have values35 : coeff (R 35) 0=10 ∧ coeff (R 35) 1=9 ∧
        coeff (R 35) 2=10 ∧ coeff (R 35) 3=15 := by
      rcases carry_cases (E 34) he34 with he|he
      all_goals
        rw [he] at p34a p34b p34c p34d
        simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using
          And.intro p34a.symm (And.intro p34b.symm (And.intro p34c.symm p34d.symm))

    have row35 := split_four (R 35) (hw (35 : Fin 228))
    rw [values35.1,values35.2.1,values35.2.2.1,values35.2.2.2] at row35
    change R 35=10::9::10::15::T 35 at row35
    have edge35 := h 35 (by decide)
    change Accept (rightFrame (tableFrame 35) 1 1 2)
      ([10,10]++R 35) ([2,2]++R 36) at edge35
    rw [row35] at edge35
    obtain ⟨p35ab,p35bc,p35cd⟩ :=
      actual_low_four (tableFrame 35) 10 2 1 1 10 9 10 15 (T 35) (R 36)
        (by rfl) (by rfl) (by rfl) (hw (36 : Fin 228)) edge35
    change lowJointValue 10 9 1 ((10+(15+E 35)/10)/10)=
      (coeff (R 36) 0,coeff (R 36) 1) at p35ab
    change lowJointValue 9 10 1 ((15+E 35)/10)=
      (coeff (R 36) 1,coeff (R 36) 2) at p35bc
    change lowJointValue 10 15 1 (E 35)=
      (coeff (R 36) 2,coeff (R 36) 3) at p35cd
    rw [one35] at p35ab p35bc p35cd
    have values36 : coeff (R 36) 0=2 ∧ coeff (R 36) 1=0 ∧
        coeff (R 36) 2=2 ∧ coeff (R 36) 3=12 := by
      have pa := congrArg Prod.fst p35ab
      have pb := congrArg Prod.snd p35ab
      have pc := congrArg Prod.snd p35bc
      have pd := congrArg Prod.snd p35cd
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using
        And.intro pa.symm (And.intro pb.symm (And.intro pc.symm pd.symm))

    have row36 := split_four (R 36) (hw (36 : Fin 228))
    rw [values36.1,values36.2.1,values36.2.2.1,values36.2.2.2] at row36
    change R 36=2::0::2::12::T 36 at row36
    have edge36 := h 36 (by decide)
    change Accept (rightFrame (tableFrame 36) 0 2 4)
      ([2,2]++R 36) ([4,4]++R 37) at edge36
    rw [row36] at edge36
    obtain ⟨p36a,p36b,p36c,p36d⟩ :=
      actual_high_four (tableFrame 36) 2 4 0 2 2 0 2 12 (T 36) (R 37)
        (by rfl) (by rfl) (by rfl) (by rfl) (hw (37 : Fin 228)) edge36
    change highPairValue 2 2 0 ((0+(2+(12+E 36)/10)/10)/10)=coeff (R 37) 0 at p36a
    change highPairValue 2 0 0 ((2+(12+E 36)/10)/10)=coeff (R 37) 1 at p36b
    change highPairValue 0 2 0 ((12+E 36)/10)=coeff (R 37) 2 at p36c
    change highPairValue 2 12 0 (E 36)=coeff (R 37) 3 at p36d
    have values37 : coeff (R 37) 0=4 ∧ coeff (R 37) 1=2 ∧
        coeff (R 37) 2=2 ∧ coeff (R 37) 3=5 := by
      rcases carry_cases (E 36) he36 with he|he
      all_goals
        rw [he] at p36a p36b p36c p36d
        simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using
          And.intro p36a.symm (And.intro p36b.symm (And.intro p36c.symm p36d.symm))

    have row37 := split_four (R 37) (hw (37 : Fin 228))
    rw [values37.1,values37.2.1,values37.2.2.1,values37.2.2.2] at row37
    change R 37=4::2::2::5::T 37 at row37
    have edge37 := h 37 (by decide)
    change Accept (rightFrame (tableFrame 37) 0 4 8)
      ([4,4]++R 37) ([8,8]++R 38) at edge37
    rw [row37] at edge37
    have len38 : 4≤(R (38 : Nat)).length := hw (38 : Fin 228)
    have zlen38 : 4<([8,8]++R (38 : Nat)).length := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have p37ab := actual_low_value (tableFrame 37) [4,4,4] (5::T 37)
      ([8,8]++R 38) 2 2 0 4 8 2 (by rfl) (by rfl) (by omega) edge37
    have p37bc := actual_low_value (tableFrame 37) [4,4,4,2] (T 37)
      ([8,8]++R 38) 2 5 0 4 8 3 (by rfl) (by rfl) zlen38 edge37
    rw [reverse_exit] at p37ab
    change lowJointValue 2 2 0 ((5+E 37)/10)=
      (coeff (R 38) 0,coeff (R 38) 1) at p37ab
    change lowJointValue 2 5 0 (E 37)=
      (coeff (R 38) 1,coeff (R 38) 2) at p37bc
    have q37 : (5+E 37)/10=0 := by omega
    rw [q37] at p37ab
    have a38 : coeff (R 38) 0=4 := by
      have pa := congrArg Prod.fst p37ab
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using pa.symm
    have b38 : coeff (R 38) 1=4 := by
      have pb := congrArg Prod.snd p37ab
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using pb.symm
    have pc38 := congrArg Prod.snd p37bc
    change (5+(2+0)/10)%10+(5+E 37)%10=coeff (R 38) 2 at pc38
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at pc38
    have c38 : coeff (R 38) 2=10 ∨ coeff (R 38) 2=11 := by omega
    have hw3 (p : Fin 228) : 3≤(R p).length := by
      have hp := hw p
      omega
    exact N76RightPhaseThirtyEightPrefix4410.right228_phase38_prefix4410_4411_impossible
      R h hw3 a38 b38 c38

end N76RightPhaseThirtyTwoZeroThenOne
#print axioms N76RightPhaseThirtyTwoZeroThenOne.right228_phase32_prefix17399_zero32_one33_forces_zero35
