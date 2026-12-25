import P196.UniformCapGluing.RightPhaseEightResidualCuts
import P196.UniformCapGluing.RightPhaseEightPair172

/-!
Uncompiled actual-row consequence of the q14 branch.
The first eight physical opening pairs and the actual high6 window give
phase7 third11. The actual moving low7 window then allows phase8 second2
or3. Pair172 excludes2, forcing second3 and the same phase7 suffix carry1.
The phase8 third coefficient is at most10, without a third-value premise.
No rank,
independent suffix carry, cap witness or actual196 entry is introduced.
-/
namespace N76RightPhaseEightFourteenSecond3
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseEightResidualCuts N76RightPhaseEightPair172
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c =>
      have hz : c=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hc)
      subst c
      exact Or.inr rfl

private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

/- EXACT REUSED SUPPORT: six_trace_only_wrapper -/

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

private theorem high6_fourteen (k y : Nat) (hk : k≤1)
    (he : highPairValue 6 14 0 k=y) : y=11 := by
  have hc : (14+k)/10=1 := by omega
  change 14%10+(6+(14+k)/10)%10=y at he
  rw [hc] at he
  simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using he.symm

/-- Actual q14 opening rows force phase8 second3 and the actual reverse
carry from phase7 drop3. The second3 conclusion is not a premise. -/
theorem right228_root22_head17_fourteen_forces_second_three
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14) :
    coeff (R 7) 2=11 ∧ coeff (R 8) 1=3 ∧
      exitCarry ((R 7).drop 3).reverse (tableFrame 7).highIn=1 := by
  have opening := right228_root22_head17_opening_pairs R h hw W hroot head8
  have p6 := opening 6 (by decide)
  change coeff (R 6) 0=2 ∧ coeff (R 6) 1=6 at p6
  have p7 := opening 7 (by decide)
  change coeff (R 7) 0=4 ∧ coeff (R 7) 1=8 at p7
  have row6 := split_three (R 6)
    (Nat.le_trans (by decide : 3≤4) (hw (6 : Fin 228)))
  rw [p6.1,p6.2,fourteen] at row6
  have edge6 := h 6 (by decide)
  change Accept (rightFrame (tableFrame 6) 0 2 4)
    ([2,2]++R 6) ([4,4]++R 7) at edge6
  rw [row6] at edge6
  have hz6 : 4<([4,4]++R 7).length := by
    have hh := hw (7 : Fin 228)
    change 4≤(R 7).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have e6 := actual_high_value (tableFrame 6) [2,2,2] ((R 6).drop 3)
    ([4,4]++R 7) 6 14 0 2 4 4
    (by rfl) (by rfl) hz6 edge6
  change highPairValue 6 14 0
    (exitCarry ((R 6).drop 3).reverse (tableFrame 6).highIn)=coeff (R 7) 2 at e6
  have k6 := actual_suffix_bound R h (6 : Fin 228) 3
  have q7 := high6_fourteen _ _ k6 e6
  have row7 := split_four (R 7) (hw (7 : Fin 228))
  rw [p7.1,p7.2,q7] at row7
  have edge7 := h 7 (by decide)
  change Accept (rightFrame (tableFrame 7) 0 4 8)
    ([4,4]++R 7) ([8,8]++R 8) at edge7
  rw [row7] at edge7
  have hz7 : 3+1<([8,8]++R 8).length := by
    have hh := hw (8 : Fin 228)
    change 4≤(R 8).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have e7 := actual_low_value (tableFrame 7) [4,4,4,8] ((R 7).drop 4)
    ([8,8]++R 8) 11 (coeff (R 7) 3) 0 4 8 3
    (by rfl) (by rfl) hz7 edge7
  change lowJointValue 11 (coeff (R 7) 3) 0
    (exitCarry ((R 7).drop 4).reverse (tableFrame 7).highIn)=
    (coeff (R 8) 1,coeff (R 8) 2) at e7
  have out := congrArg Prod.fst e7
  change 11%10+(11+(coeff (R 7) 3+
    exitCarry ((R 7).drop 4).reverse (tableFrame 7).highIn)/10)%10=
    coeff (R 8) 1 at out
  have drop7 : (R 7).drop 3=coeff (R 7) 3::(R 7).drop 4 :=
    congrArg (fun L : List Nat => L.drop 3) row7
  have exit7 := congrArg
    (fun L : List Nat => exitCarry L.reverse (tableFrame 7).highIn) drop7
  change exitCarry ((R 7).drop 3).reverse (tableFrame 7).highIn =
    exitCarry (coeff (R 7) 3::(R 7).drop 4).reverse
      (tableFrame 7).highIn at exit7
  rw [reverse_exit] at exit7
  rw [←exit7] at out
  have k7 : exitCarry ((R 7).drop 3).reverse (tableFrame 7).highIn ≤ 1 :=
    actual_suffix_bound R h (7 : Fin 228) 3
  rcases carry_cases _ k7 with zero|one
  · rw [zero] at out
    have second2 : coeff (R 8) 1=2 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using out.symm
    have hw3 : ∀ p : Fin 228,3≤(R p).length := by
      intro p
      exact Nat.le_trans (by decide : 3≤4) (hw p)
    exact False.elim (right228_phase8_ne_17_2 R h hw3 ⟨head8,second2⟩)
  · rw [one] at out
    have second3 : coeff (R 8) 1=3 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using out.symm
    exact ⟨q7,second3,one⟩

private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega

private theorem high14_upper (q k y : Nat) (hq : q≤18) (hk : k≤1)
    (he : highPairValue 14 q 0 k=y) : y≤14 := by
  change (q+1)%10+(14+(q+k)/10)%10=y at he
  have hc : (q+k)/10≤1 := by omega
  have hm : (14+(q+k)/10)%10=4+(q+k)/10 := by omega
  rw [hm] at he
  have hx : (q+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem low11_third_upper (q k y : Nat)
    (hq : q≤14) (hk : k≤1) (hc : (q+k)/10=1)
    (he : lowJointValue 11 q 0 k=(3,y)) : y≤10 := by
  have out := congrArg Prod.snd he
  change (q+1)%10+(q+k)%10=y at out
  omega

/-- The same original q14 assumptions bound phase8 third by10.
Only the actual high6 and moving low7 windows are used after second3
has been derived; there is no phase8 third-value premise. -/
theorem right228_root22_head17_fourteen_phase8_third_le_ten
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (fourteen : coeff (R 6) 2=14) :
    coeff (R 8) 2≤10 := by
  have facts := right228_root22_head17_fourteen_forces_second_three
    R h hw W hroot head8 fourteen
  have opening := right228_root22_head17_opening_pairs R h hw W hroot head8
  have p6 := opening 6 (by decide)
  change coeff (R 6) 0=2 ∧ coeff (R 6) 1=6 at p6
  have p7 := opening 7 (by decide)
  change coeff (R 7) 0=4 ∧ coeff (R 7) 1=8 at p7
  have row6 := split_four (R 6) (hw (6 : Fin 228))
  rw [p6.1,p6.2,fourteen] at row6
  have row7 := split_four (R 7) (hw (7 : Fin 228))
  rw [p7.1,p7.2,facts.1] at row7
  have edge6 := h 6 (by decide)
  change Accept (rightFrame (tableFrame 6) 0 2 4)
    ([2,2]++R 6) ([4,4]++R 7) at edge6
  rw [row6] at edge6
  have hz6 : 5<([4,4]++R 7).length := by
    have hh := hw (7 : Fin 228)
    change 4≤(R 7).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have e6 := actual_high_value (tableFrame 6) [2,2,2,6] ((R 6).drop 4)
    ([4,4]++R 7) 14 (coeff (R 6) 3) 0 2 4 5
    (by rfl) (by rfl) hz6 edge6
  change highPairValue 14 (coeff (R 6) 3) 0
    (exitCarry ((R 6).drop 4).reverse (tableFrame 6).highIn)=coeff (R 7) 3 at e6
  have k6 := actual_suffix_bound R h (6 : Fin 228) 4
  have upper := high14_upper _ _ _
    (Nat.le_of_lt_succ (coeff_lt R h (6 : Fin 228) 3)) k6 e6
  have edge7 := h 7 (by decide)
  change Accept (rightFrame (tableFrame 7) 0 4 8)
    ([4,4]++R 7) ([8,8]++R 8) at edge7
  rw [row7] at edge7
  have hz7 : 3+1<([8,8]++R 8).length := by
    have hh := hw (8 : Fin 228)
    change 4≤(R 8).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have e7 := actual_low_value (tableFrame 7) [4,4,4,8] ((R 7).drop 4)
    ([8,8]++R 8) 11 (coeff (R 7) 3) 0 4 8 3
    (by rfl) (by rfl) hz7 edge7
  change lowJointValue 11 (coeff (R 7) 3) 0
    (exitCarry ((R 7).drop 4).reverse (tableFrame 7).highIn)=
    (coeff (R 8) 1,coeff (R 8) 2) at e7
  rw [facts.2.1] at e7
  have drop7 : (R 7).drop 3=coeff (R 7) 3::(R 7).drop 4 :=
    congrArg (fun L : List Nat => L.drop 3) row7
  have carry := facts.2.2
  rw [drop7,reverse_exit] at carry
  exact low11_third_upper _ _ _ upper
    (actual_suffix_bound R h (7 : Fin 228) 4) carry e7

#print axioms right228_root22_head17_fourteen_forces_second_three
#print axioms right228_root22_head17_fourteen_phase8_third_le_ten
end N76RightPhaseEightFourteenSecond3
