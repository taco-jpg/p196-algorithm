import P196.UniformCapGluing.RightPhaseThirtyNineEighteenToThirtySix

/-!
SOURCE ONLY, UNCOMPILED.
This continuation uses the original physical phase38--40 edges to bind
the third coefficient at38 to the previously derived pair at41.
It then propagates the original phase36[2,0,0] case through the moving37
edge and retains both fourth-coefficient ranges at37: two through four,
or six through nine. The earlier single-range draft is rejected history.
All reverse carries belong to their own original suffix and inlet.
No constant cap width or independent exterior carry is assumed.
-/
namespace N76RightPhaseThirtyNineLateThirdBounds
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseThirtyNineEighteenToThirtySix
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

private theorem actual_coefficient_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    coeff (R t) j≤18 := by
  cases e : (R t).drop j with
  | nil => simp [coeff,e]
  | cons x xs =>
    have hm : x∈R t :=
      List.mem_of_mem_drop (show x∈(R t).drop j from by rw [e]; simp)
    have hx := (h t t.isLt).1 x (by simp [hm])
    simpa only [coeff,e,List.headD_cons] using hx

/-- The actual high38/low39/high40 equations impose a third-cell interval.
The quantities at38,39,40 are actual drop-three exits, not free ports. -/
theorem right228_phase38_prefix40_third38_bounds_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a38 : coeff (R 38) 0=4) (b38 : coeff (R 38) 1=0) :
    4≤coeff (R 39) 2 ∧
    coeff (R 39) 2+
      exitCarry ((R 39).drop 3).reverse (tableFrame 39).highIn≤9 ∧
    coeff (R 39) 2=coeff (R 38) 2%10+
      (coeff (R 38) 2+
        exitCarry ((R 38).drop 3).reverse (tableFrame 38).highIn)/10 ∧
    coeff (R 40) 2=2*coeff (R 39) 2+
      exitCarry ((R 39).drop 3).reverse (tableFrame 39).highIn ∧
    coeff (R 41) 2=coeff (R 40) 2%10 ∧
    ((4≤coeff (R 38) 2 ∧ coeff (R 38) 2≤9) ∨
     (13≤coeff (R 38) 2 ∧ coeff (R 38) 2≤18)) := by
  let C := fun t : Nat => coeff (R t) 2
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let J38 := (C 38+K 38)/10
  let J39 := (C 39+K 39)/10
  let J40 := (C 40+K 40)/10
  have k38bound : K 38≤1 := actual_suffix_bound R h (38 : Fin 228) 3
  have k39bound : K 39≤1 := actual_suffix_bound R h (39 : Fin 228) 3
  have k40bound : K 40≤1 := actual_suffix_bound R h (40 : Fin 228) 3
  have c38bound : C 38≤18 := actual_coefficient_bound R h (38 : Fin 228) 2
  have c39bound : C 39≤18 := actual_coefficient_bound R h (39 : Fin 228) 2
  have c40bound : C 40≤18 := actual_coefficient_bound R h (40 : Fin 228) 2
  have j38bound : J38≤1 := by omega
  have j39bound : J39≤1 := by omega
  have j40bound : J40≤1 := by omega
  obtain ⟨a40,b40,_a41,b41⟩ :=
    right228_phase38_prefix40_phase41_pair1015 R h hw a38 b38
  clear _a41
  have len38 : 3≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have len39 : 3≤(R (39 : Nat)).length := hw (39 : Fin 228)
  have len40 : 3≤(R (40 : Nat)).length := hw (40 : Fin 228)
  have len41 : 3≤(R (41 : Nat)).length := hw (41 : Fin 228)
  have row38 := split_three (R 38) len38
  rw [a38,b38] at row38
  have edge38 := h 38 (by decide)
  change Accept (rightFrame (tableFrame 38) 0 8 16)
    ([8,8]++R 38) ([16,16]++R 39) at edge38
  rw [row38] at edge38
  have out39 := high_three (tableFrame 38) 8 4 0 (C 38) 0 8 16
    ((R 38).drop 3) (R 39) rfl rfl len39 edge38
  change highPairValue 8 4 0 ((0+J38)/10)=coeff (R 39) 0 ∧
    highPairValue 4 0 0 J38=coeff (R 39) 1 ∧
    highPairValue 0 (C 38) 0 (K 38)=C 39 at out39
  have outer38 : (0+J38)/10=0 := by omega
  have a39 : coeff (R 39) 0=12 := by
    simpa only [highPairValue,outer38,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out39.1.symm
  have b39 : coeff (R 39) 1=4 := by
    have hb := out39.2.1
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at hb
    omega
  have relation39 : C 39=C 38%10+J38 := by
    have hc := out39.2.2
    change C 38%10+(0+J38)%10=C 39 at hc
    omega
  clear out39 edge38 row38

  have row39 := split_three (R 39) len39
  rw [a39,b39] at row39
  have edge39 := h 39 (by decide)
  change Accept (rightFrame (tableFrame 39) 1 7 14)
    ([16,16]++R 39) ([14,14]++R 40) at edge39
  rw [row39] at edge39
  have out40 := low_three (tableFrame 39) 16 12 4 (C 39) 1 7 14
    ((R 39).drop 3) (R 40) rfl rfl len40 edge39
  change lowJointValue 12 4 1 J39=
      (coeff (R 40) 0,coeff (R 40) 1) ∧
    lowJointValue 4 (C 39) 1 (K 39)=
      (coeff (R 40) 1,C 40) at out40
  have second40 := congrArg Prod.snd out40.1
  rw [b40] at second40
  simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
    Prod.snd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at second40
  have zero39 : J39=0 := by omega
  have upper39 : C 39+K 39≤9 := by omega
  have relation40 : C 40=2*C 39+K 39 := by
    have third40 := congrArg Prod.snd out40.2
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.snd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at third40
    omega
  clear out40 second40 edge39 row39

  have row40 := split_three (R 40) len40
  rw [a40,b40] at row40
  have edge40 := h 40 (by decide)
  change Accept (rightFrame (tableFrame 40) 1 5 10)
    ([14,14]++R 40) ([10,10]++R 41) at edge40
  rw [row40] at edge40
  have out41 := high_three (tableFrame 40) 14 5 9 (C 40) 1 5 10
    ((R 40).drop 3) (R 41) rfl rfl len41 edge40
  change highPairValue 14 5 1 ((9+J40)/10)=coeff (R 41) 0 ∧
    highPairValue 5 9 1 J40=coeff (R 41) 1 ∧
    highPairValue 9 (C 40) 0 (K 40)=C 41 at out41
  have second41 := out41.2.1
  rw [b41] at second41
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at second41
  have one40 : J40=1 := by omega
  have lower39 : 4≤C 39 := by omega
  have relation41 : C 41=C 40%10 := by
    have third41 := out41.2.2
    change C 40%10+(9+J40)%10=C 41 at third41
    simpa only [one40,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]
      using third41.symm
  have cases38 : (4≤C 38 ∧ C 38≤9) ∨ (13≤C 38 ∧ C 38≤18) := by
    omega
  exact ⟨lower39,upper39,relation39,relation40,relation41,cases38⟩

/-- The physical moving37 third cell is twice its source fourth cell plus
the same-suffix exit. The zero drop-three exit supplies the no-wrap bound. -/
private theorem actual_prefix200_fourth37_bounds
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=0)
    (c36 : coeff (R 36) 2=0) :
    (2≤coeff (R 37) 3 ∧ coeff (R 37) 3≤4) ∨
    (6≤coeff (R 37) 3 ∧ coeff (R 37) 3≤9) := by
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide) (hw p)
  let K36 := exitCarry ((R 36).drop 3).reverse (tableFrame 36).highIn
  let K37 := exitCarry ((R 37).drop 3).reverse (tableFrame 37).highIn
  let D37 := coeff (R 37) 3
  let E37 := exitCarry ((R 37).drop 4).reverse (tableFrame 37).highIn
  have k36bound : K36≤1 := actual_suffix_bound R h (36 : Fin 228) 3
  have e37bound : E37≤1 := actual_suffix_bound R h (37 : Fin 228) 4
  have zero37 : K37=0 :=
    right228_phase36_prefix200_exit37_zero R h hw3 a36 b36 c36
  have len36 : 3≤(R (36 : Nat)).length := hw3 (36 : Fin 228)
  have len37 : 4≤(R (37 : Nat)).length := hw (37 : Fin 228)
  have len38 : 4≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have row36 := split_three (R 36) len36
  rw [a36,b36,c36] at row36
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [row36] at edge36
  have out37 := high_three (tableFrame 36) 2 2 0 0 0 2 4
    ((R 36).drop 3) (R 37) rfl rfl (by omega) edge36
  change highPairValue 2 2 0 ((0+(0+K36)/10)/10)=coeff (R 37) 0 ∧
    highPairValue 2 0 0 ((0+K36)/10)=coeff (R 37) 1 ∧
    highPairValue 0 0 0 K36=coeff (R 37) 2 at out37
  have quotient36 : (0+K36)/10=0 := by omega
  have a37 : coeff (R 37) 0=4 := by
    simpa only [highPairValue,quotient36,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out37.1.symm
  have b37 : coeff (R 37) 1=2 := by
    simpa only [highPairValue,quotient36,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out37.2.1.symm
  have c37 : coeff (R 37) 2=0 := by
    simpa only [highPairValue,quotient36,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out37.2.2.symm
  clear out37 edge36 row36

  have row37three := split_three (R 37) (by omega)
  rw [a37,b37,c37] at row37three
  have edge37three := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37three
  rw [row37three] at edge37three
  have long38 : 2+1<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair38 := actual_low_value (tableFrame 37) [4,4,4] ((R 37).drop 3)
    ([8,8]++R 38) 2 0 0 4 8 2 rfl rfl long38 edge37three
  change lowJointValue 2 0 0 K37=(coeff (R 38) 0,coeff (R 38) 1)
    at pair38
  have a38 : coeff (R 38) 0=4 := by
    have ha := congrArg Prod.fst pair38
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.fst,zero37,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using ha.symm
  have b38 : coeff (R 38) 1=0 := by
    have hb := congrArg Prod.snd pair38
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.snd,zero37,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hb.symm
  clear pair38 edge37three row37three

  have row37 := split_four (R 37) len37
  rw [a37,b37,c37] at row37
  have tail37 : (R 37).drop 3=D37::(R 37).drop 4 := by
    rw [row37]
    rfl
  have exit37 : K37=(D37+E37)/10 := by
    change exitCarry ((R 37).drop 3).reverse (tableFrame 37).highIn=
      (D37+E37)/10
    rw [tail37,reverse_exit]
  have no_wrap : D37+E37≤9 := by omega
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have long38third : 3+1<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third38 := actual_low_value (tableFrame 37) [4,4,4,2] ((R 37).drop 4)
    ([8,8]++R 38) 0 D37 0 4 8 3 rfl rfl long38third edge37
  change lowJointValue 0 D37 0 E37=(coeff (R 38) 1,coeff (R 38) 2)
    at third38
  have c38eq : coeff (R 38) 2=2*D37+E37 := by
    have hc := congrArg Prod.snd third38
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.snd,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hc
    omega
  obtain ⟨_lower39,_upper39,_relation39,_relation40,_relation41,cases38⟩ :=
    right228_phase38_prefix40_third38_bounds_trace R h hw3 a38 b38
  clear _lower39 _upper39 _relation39 _relation40 _relation41
  change (2≤D37 ∧ D37≤4) ∨ (6≤D37 ∧ D37≤9)
  rcases cases38 with small | large
  · left
    omega
  · right
    omega

/-- Original C9/fourth18/zero33 retains fourth37=2,3,4,6,7,8,9. -/
theorem right228_phase30_prefix26918_zero33_fourth37_bounds
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30nine : coeff (R 30) 2=9) (d30eighteen : coeff (R 30) 3=18)
    (zero33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=0) :
    (2≤coeff (R 37) 3 ∧ coeff (R 37) 3≤4) ∨
    (6≤coeff (R 37) 3 ∧ coeff (R 37) 3≤9) := by
  obtain ⟨_c33,_c34,_c35,a36,b36,_bound36,cases36⟩ :=
    right228_phase30_prefix269_fourth18_to_phase36
      R h hw a30 b30 c30nine d30eighteen
  clear _c33 _c34 _c35 _bound36
  have c36 : coeff (R 36) 2=0 := by
    rcases cases36 with first | second
    · exact first.2.2
    · omega
  exact actual_prefix200_fourth37_bounds R h hw a36 b36 c36

end N76RightPhaseThirtyNineLateThirdBounds

#print axioms N76RightPhaseThirtyNineLateThirdBounds.right228_phase38_prefix40_third38_bounds_trace
#print axioms N76RightPhaseThirtyNineLateThirdBounds.right228_phase30_prefix26918_zero33_fourth37_bounds
