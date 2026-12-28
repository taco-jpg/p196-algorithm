import P196.UniformCapGluing.RightPhaseSeventySixPrefix1459Fourth1011One77

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual76 fourth10/11 family has a correlated fifth-column selection.
The already retained actual77 drop-four exit1 is reused; the new proof
uses the original76 high projection and the same actual drop-five exits.
Six routine supports receive zero repeated mathematical credit.
The finite arithmetic split is a Lean proof, not an external evaluator.
-/
namespace N76RightPhaseSeventySixPrefix1459Fourth1011FifthOptions
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem fifth_choices
    (d f g g' f' e : Nat)
    (hd : d=10 ∨ d=11) (hf : f≤18) (hg : g≤1) (hg' : g'≤1)
    (he : e=(f+g)/10)
    (hv : highPairValue d f 0 g=f')
    (hc : (f'+g')/10=1) :
    (d=10 ∧
      ((f=8 ∧ e=0 ∧ f'=9 ∧ g'=1) ∨
       (f=17 ∧ e=1 ∧ f'=9 ∧ g'=1) ∨
       (f=18 ∧ e=1 ∧ f'=10))) ∨
    (d=11 ∧
      ((f=7 ∧ e=0 ∧ f'=9 ∧ g'=1) ∨
       (f=8 ∧ e=0 ∧ f'=10) ∨
       (f=16 ∧ e=1 ∧ f'=9 ∧ g'=1) ∨
       (f=17 ∧ e=1 ∧ f'=10) ∨
       (f=18 ∧ e=1 ∧ f'=11))) := by
  have fs : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  have gs : g=0 ∨ g=1 := by omega
  have gs' : g'=0 ∨ g'=1 := by omega
  rcases hd with hdval|hdval <;>
    rcases fs with hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval|hfval <;>
    rcases gs with hgval|hgval <;> rcases gs' with hgprime|hgprime <;>
    subst d <;> subst f <;> subst g <;> subst g'
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at hv
    subst f'
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] at he
    subst e
    simp_all

theorem right228_phase76_prefix1459_fourth1011_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9)
    (d76 : coeff (R 76) 3=10 ∨ coeff (R 76) 3=11) :
    let D := fun t : Nat => coeff (R t) 3
    let F := fun t : Nat => coeff (R t) 4
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
    E 77=1 ∧
      ((D 76=10 ∧
        ((F 76=8 ∧ E 76=0 ∧ F 77=9 ∧ G 77=1) ∨
         (F 76=17 ∧ E 76=1 ∧ F 77=9 ∧ G 77=1) ∨
         (F 76=18 ∧ E 76=1 ∧ F 77=10))) ∨
       (D 76=11 ∧
        ((F 76=7 ∧ E 76=0 ∧ F 77=9 ∧ G 77=1) ∨
         (F 76=8 ∧ E 76=0 ∧ F 77=10) ∨
         (F 76=16 ∧ E 76=1 ∧ F 77=9 ∧ G 77=1) ∨
         (F 76=17 ∧ E 76=1 ∧ F 77=10) ∨
         (F 76=18 ∧ E 76=1 ∧ F 77=11)))) := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw p)
  have one77 :=
    N76RightPhaseSeventySixPrefix1459Fourth1011One77.right228_phase76_prefix1459_fourth1011_one77
      R h hw4 a76 b76 c76 d76
  change E 77=1 at one77
  change D 76=10 ∨ D 76=11 at d76
  change E 77=1 ∧
    ((D 76=10 ∧
      ((F 76=8 ∧ E 76=0 ∧ F 77=9 ∧ G 77=1) ∨
       (F 76=17 ∧ E 76=1 ∧ F 77=9 ∧ G 77=1) ∨
       (F 76=18 ∧ E 76=1 ∧ F 77=10))) ∨
     (D 76=11 ∧
      ((F 76=7 ∧ E 76=0 ∧ F 77=9 ∧ G 77=1) ∨
       (F 76=8 ∧ E 76=0 ∧ F 77=10) ∨
       (F 76=16 ∧ E 76=1 ∧ F 77=9 ∧ G 77=1) ∨
       (F 76=17 ∧ E 76=1 ∧ F 77=10) ∨
       (F 76=18 ∧ E 76=1 ∧ F 77=11))))
  have row76 := split_five (R 76) (hw (76 : Fin 228))
  rw [a76,b76,c76] at row76
  change R 76=14::5::9::D 76::F 76::(R 76).drop 5 at row76
  have f76b : F 76≤18 := by
    have hb := (h 76 (by decide)).1
    change bounded ([14,14]++R 76) at hb
    exact hb (F 76) (by rw [row76]; simp)
  have e76eq : E 76=(F 76+G 76)/10 :=
    fifth_exit (R 76) (hw (76 : Fin 228)) (tableFrame 0).highIn
  have e77eq : E 77=(F 77+G 77)/10 :=
    fifth_exit (R 77) (hw (77 : Fin 228)) (tableFrame 1).highIn
  have g76b : G 76≤1 := actual_suffix_bound R h (76 : Fin 228) 5
  have g77b : G 77≤1 := actual_suffix_bound R h (77 : Fin 228) 5
  have edge76 := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76
  rw [row76] at edge76
  have fifth77 := actual_high_value (tableFrame 0) [14,14,14,5,9]
    ((R 76).drop 5) ([10,10]++R 77) (D 76) (F 76) 1 5 10 6 rfl rfl
    (padded_five_bound 10 (R 77) (hw (77 : Fin 228))) edge76
  change highPairValue (D 76) (F 76) 0 (G 76)=F 77 at fifth77
  have carry77 : (F 77+G 77)/10=1 := by
    rw [←e77eq,one77]
  refine ⟨one77,?_⟩
  exact fifth_choices (D 76) (F 76) (G 76) (G 77) (F 77) (E 76)
    d76 f76b g76b g77b e76eq fifth77 carry77

#print axioms right228_phase76_prefix1459_fourth1011_fifth_options
end N76RightPhaseSeventySixPrefix1459Fourth1011FifthOptions
