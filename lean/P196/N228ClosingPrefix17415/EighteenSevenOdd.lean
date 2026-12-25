import P196.N228ClosingPrefix17415.FourteenNineEven

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem odd_low_one_large_checked : ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    EarlierFinite.oddCell 0 1 x.val r.val (if j.val=0 then 7 else 16) →
      10<x.val := by
  unfold EarlierFinite.oddCell
  decide +kernel

private theorem odd_low_one_large (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=7 ∨ y=16) (h : EarlierFinite.oddCell 0 1 x r y) : 10<x := by
  rcases hy with rfl|rfl
  · exact odd_low_one_large_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_low_one_large_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_high_zero_small_checked : ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    EarlierFinite.oddCell 1 0 x.val r.val (if j.val=0 then 7 else 16) →
      x.val<8 := by
  unfold EarlierFinite.oddCell
  decide +kernel

private theorem odd_high_zero_small (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=7 ∨ y=16) (h : EarlierFinite.oddCell 1 0 x r y) : x<8 := by
  rcases hy with rfl|rfl
  · exact odd_high_zero_small_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_high_zero_small_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_one_zero_impossible_checked : ∀ x : Fin 19, ∀ r : Fin 2,
    EarlierFinite.oddCell 1 0 x.val r.val 0 → False := by
  unfold EarlierFinite.oddCell
  decide +kernel

private theorem odd_source_six (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (u v w x y z : Nat)
    (gf : Geometry f) (h : Accept f P (u::v::w::x::y::z::T)) :
    ∃ a b c d e g A, P=a::b::c::d::e::g::A := by
  have hn := accepted_length f P (u::v::w::x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c P =>
        cases P with
        | nil => simp at hn
        | cons d P =>
          cases P with
          | nil => simp at hn
          | cons e P =>
            cases P with
            | nil => simp at hn
            | cons g A => exact ⟨a,b,c,d,e,g,A,rfl⟩

private theorem formula73_six (a b c d e f k : Nat) :
    prefixFrame f1 [a,b,c,d,e,f] k =
      [(a+1)%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(e+(f+k)/10)%10,
       (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(f+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem odd_carry_bound (x r : Nat) (hx : x≤18) (hr : r≤1) :
    (x+r)/10≤1 := by omega

/-- Necessary six-cell predecessor shape from the same two actual earlier edges. -/
theorem literal_72_73_eighteen_source_shape
    (U V T : List Nat) (x y z q w : Nat)
    (hx : x=7 ∨ x=16) (hy : y=5 ∨ y=14) (hz : z=2 ∨ z=11)
    (hq : q=7 ∨ q=16)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V (1::x::y::z::q::w::T)) :
    ∃ f F, V=10::7::12::10::13::f::F ∧ q=7 ∧
      EarlierFinite.oddCell 1 0 f (exitCarry F.reverse 0) w := by
  obtain ⟨a,b,c,d,e,f,F,rfl⟩ :=
    odd_source_six f1 V T 1 x y z q w (by decide) h73
  have ha := h73.1 a (by simp)
  have hb := h73.1 b (by simp)
  have hc := h73.1 c (by simp)
  have hd := h73.1 d (by simp)
  have he := h73.1 e (by simp)
  have hf := h73.1 f (by simp)
  let k := exitCarry F.reverse 0
  let r := (f+k)/10
  let s := (e+r)/10
  let t := (d+s)/10
  let u := (c+t)/10
  let v := (b+u)/10
  have hk : k≤1 := exit_bound F.reverse 0 (by decide)
    (fun p hp => h73.1 p (by simp [List.mem_reverse.mp hp]))
  have hr : r≤1 := odd_carry_bound f k hf hk
  have hs : s≤1 := odd_carry_bound e r he hr
  have ht : t≤1 := odd_carry_bound d s hd hs
  have hu : u≤1 := odd_carry_bound c t hc ht
  have hv : v≤1 := odd_carry_bound b u hb hu
  have hg := ((accept1 (a::b::c::d::e::f::F) (1::x::y::z::q::w::T)).mp h73).2.1
  rw [high_cons,high_cons,high_cons,high_cons,high_cons,high_cons] at hg
  change (a+v)/10=1 at hg
  have hp := take_window_prefix f1 [a,b,c,d,e,f] F
  have hwin := h73.2.2.1
  change frameWindow f1 ([a,b,c,d,e,f]++F)=
    f1.targetLeft++(1::x::y::z::q::w::T)++f1.targetRight at hwin
  rw [hwin] at hp
  have hp' : prefixFrame f1 [a,b,c,d,e,f] (exitCarry F.reverse 0)=[1,x,y,z,q,w] := by
    simpa [f1] using hp.symm
  rw [formula73_six] at hp'
  simp only [List.cons.injEq] at hp'
  have h0 : (a+1)%10+(a+v)%10=1 := hp'.1
  have h1 : (b+(a+1)/10)%10+(b+u)%10=x := hp'.2.1
  have h2 : (c+(b+(a+1)/10)/10)%10+(c+t)%10=y := hp'.2.2.1
  have h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(d+s)%10=z := hp'.2.2.2.1
  have h4 : (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(e+r)%10=q := hp'.2.2.2.2.1
  have h5 : (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(f+k)%10=w :=
    hp'.2.2.2.2.2.1
  have cell0 : EarlierFinite.oddCell 1 1 a v 1 := ⟨hg,h0⟩
  obtain ⟨rfl,hv0⟩ := FourteenNineFinite.odd_head_one a v ha hv cell0
  have cell1 : EarlierFinite.oddCell 1 0 b u x := by
    refine ⟨hv0,?_⟩
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h1
  obtain ⟨B1,B2,B3,B4,B5,B6⟩ :=
    fourteen_nine_phase72_bounds U (f::F) b c d e h72
  rcases FourteenNineFinite.odd_second_one b u x hb hu hx cell1 with
    ⟨hb3,hu0⟩ | ⟨hb7,hu1⟩
  · subst b
    have cell2 : EarlierFinite.oddCell 0 u c t y := by
      refine ⟨rfl,?_⟩
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
    rcases FourteenNineFinite.odd_third_one u c t y hu hc ht hy cell2 with
      ⟨_,hc2,ht1⟩ | ⟨_,hc7,ht0⟩ | ⟨hu1,_,_⟩ | ⟨hu1,_,_⟩
    · subst c
      have cell3 : EarlierFinite.oddCell 0 1 d s z := by
        refine ⟨ht1,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
      rcases FourteenNineFinite.odd_fourth_after_two d s z hd hs hz cell3 with hd11|hd15
      · subst d
        exact False.elim ((by decide : ¬(11≤10)) (B2 rfl rfl))
      · subst d
        exact False.elim ((by decide : ¬(15≤10)) (B2 rfl rfl))
    · subst c
      have cell3 : EarlierFinite.oddCell 0 0 d s z := by
        refine ⟨ht0,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
      rcases FourteenNineFinite.odd_fourth_after_seven d s z hd hs hz cell3 with
        ⟨hd1,_⟩ | ⟨hd5,hs1⟩
      · subst d
        exact False.elim ((by decide : ¬(4≤1)) (B3 rfl rfl))
      · subst d
        have cell4 : EarlierFinite.oddCell 0 1 e r q := by
          refine ⟨hs1,?_⟩
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using h4
        have hlarge := odd_low_one_large e r q he hr hq cell4
        have hsmall := B4 rfl rfl rfl
        omega
    · exact False.elim ((by decide : (0:Nat)≠1) (hu0.symm.trans hu1))
    · exact False.elim ((by decide : (0:Nat)≠1) (hu0.symm.trans hu1))
  · subst b
    have cell2 : EarlierFinite.oddCell 0 u c t y := by
      refine ⟨rfl,?_⟩
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
    rcases FourteenNineFinite.odd_third_one u c t y hu hc ht hy cell2 with
      ⟨hu0,_,_⟩ | ⟨hu0,_,_⟩ | ⟨_,hc12,ht1⟩ | ⟨_,hc17,_⟩
    · exact False.elim ((by decide : (1:Nat)≠0) (hu1.symm.trans hu0))
    · exact False.elim ((by decide : (1:Nat)≠0) (hu1.symm.trans hu0))
    · subst c
      have cell3 : EarlierFinite.oddCell 1 1 d s z := by
        refine ⟨ht1,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
      rcases FourteenNineFinite.odd_fourth_after_twelve d s z hd hs hz cell3 with
        ⟨hd10,hs1⟩ | ⟨hd15,hs0⟩
      · subst d
        have cell4 : EarlierFinite.oddCell 1 1 e r q := by
          refine ⟨hs1,?_⟩
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using h4
        rcases EarlierFinite.odd_second_restricted e r q he hr hq cell4 with
          ⟨he13,hr0⟩ | ⟨he17,_⟩
        · subst e
          have hq7 : q=7 := by
            simpa only [hr0,Nat.reduceAdd,Nat.reduceMod] using cell4.2.symm
          have cell5 : EarlierFinite.oddCell 1 0 f k w := by
            refine ⟨hr0,?_⟩
            simpa only [Nat.reduceAdd,Nat.reduceDiv] using h5
          exact ⟨f,F,rfl,hq7,cell5⟩
        · subst e
          exact False.elim ((by decide : ¬(17≤14)) (B5 rfl rfl rfl))
      · subst d
        have cell4 : EarlierFinite.oddCell 1 0 e r q := by
          refine ⟨hs0,?_⟩
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using h4
        have hsmall := odd_high_zero_small e r q he hr hq cell4
        have hlarge := B6 rfl rfl rfl
        omega
    · subst c
      exact False.elim ((by decide : ¬(17≤16)) (B1 rfl))


/-- The prior whole-prefix exclusion is retained through the shared shape lemma. -/
theorem literal_72_73_no_eighteen_seven_source
    (U V T : List Nat) (x y z q w : Nat)
    (hx : x=7 ∨ x=16) (hy : y=5 ∨ y=14) (hz : z=2 ∨ z=11)
    (hq : q=7 ∨ q=16) (hw : w=0 ∨ q=16)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V (1::x::y::z::q::w::T)) : False := by
  obtain ⟨f,F,hV,hq7,hcell⟩ :=
    literal_72_73_eighteen_source_shape U V T x y z q w hx hy hz hq h72 h73
  have hf : f≤18 := h73.1 f (by rw [hV]; simp)
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun p hp => h73.1 p (by rw [hV]; simp [List.mem_reverse.mp hp]))
  have hw0 : w=0 := by omega
  exact odd_one_zero_impossible_checked ⟨f,by omega⟩ ⟨exitCarry F.reverse 0,by omega⟩
    (by simpa only [hw0] using hcell)

#print axioms literal_72_73_eighteen_source_shape
#print axioms literal_72_73_no_eighteen_seven_source
end N228ClosingPrefix17415
