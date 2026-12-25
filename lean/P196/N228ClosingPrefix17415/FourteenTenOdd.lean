import P196.N228ClosingPrefix17415.FourteenNineOdd

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem fifth_five_high_checked :
    ∀ hi : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
    EarlierFinite.oddCell 1 hi.val x.val r.val 5 →
      x.val=2+10*hi.val ∧ r.val=0 := by
  unfold EarlierFinite.oddCell
  decide +kernel

private theorem fifth_five_high (hi x r : Nat)
    (hhi : hi≤1) (hx : x≤18) (hr : r≤1)
    (h : EarlierFinite.oddCell 1 hi x r 5) :
    x=2+10*hi ∧ r=0 := by
  exact fifth_five_high_checked ⟨hi,by omega⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_source_five (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (v w x y z : Nat)
    (gf : Geometry f) (h : Accept f P (v::w::x::y::z::T)) :
    ∃ a b c d e A, P=a::b::c::d::e::A := by
  have hn := accepted_length f P (v::w::x::y::z::T) gf h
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
          | cons e A => exact ⟨a,b,c,d,e,A,rfl⟩

private theorem formula73_five (a b c d e k : Nat) :
    prefixFrame f1 [a,b,c,d,e] k =
      [(a+1)%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+(d+(e+k)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(d+(e+k)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(e+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem odd_carry_bound (x r : Nat) (hx : x≤18) (hr : r≤1) :
    (x+r)/10≤1 := by omega

/-- Two actual earlier edges cannot return this six-cell phase74 source prefix.
The final zero is a physical cell of the same word, with its actual suffix carry. -/
theorem literal_72_73_no_fourteen_ten_source
    (U V T : List Nat) (x y z : Nat)
    (hx : x=7 ∨ x=16) (hy : y=5 ∨ y=14) (hz : z=2 ∨ z=11)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V (1::x::y::z::5::0::T)) : False := by
  obtain ⟨a,b,c,d,e,F,rfl⟩ :=
    odd_source_five f1 V (0::T) 1 x y z 5 (by decide) h73
  have ha := h73.1 a (by simp)
  have hb := h73.1 b (by simp)
  have hc := h73.1 c (by simp)
  have hd := h73.1 d (by simp)
  have he := h73.1 e (by simp)
  let k := exitCarry F.reverse 0
  let r := (e+k)/10
  let s := (d+r)/10
  let t := (c+s)/10
  let u := (b+t)/10
  have hk : k≤1 := exit_bound F.reverse 0 (by decide)
    (fun q hq => h73.1 q (by simp [List.mem_reverse.mp hq]))
  have hr : r≤1 := odd_carry_bound e k he hk
  have hs : s≤1 := odd_carry_bound d r hd hr
  have ht : t≤1 := odd_carry_bound c s hc hs
  have hu : u≤1 := odd_carry_bound b t hb ht
  have hg := ((accept1 (a::b::c::d::e::F) (1::x::y::z::5::0::T)).mp h73).2.1
  rw [high_cons,high_cons,high_cons,high_cons,high_cons] at hg
  change (a+u)/10=1 at hg
  have hp := take_window_prefix f1 [a,b,c,d,e] F
  have hw := h73.2.2.1
  change frameWindow f1 ([a,b,c,d,e]++F)=
    f1.targetLeft++(1::x::y::z::5::0::T)++f1.targetRight at hw
  rw [hw] at hp
  have hp' : prefixFrame f1 [a,b,c,d,e] (exitCarry F.reverse 0)=[1,x,y,z,5] := by
    simpa [f1] using hp.symm
  rw [formula73_five] at hp'
  simp only [List.cons.injEq] at hp'
  have h0 : (a+1)%10+(a+u)%10=1 := hp'.1
  have h1 : (b+(a+1)/10)%10+(b+t)%10=x := hp'.2.1
  have h2 : (c+(b+(a+1)/10)/10)%10+(c+s)%10=y := hp'.2.2.1
  have h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(d+r)%10=z := hp'.2.2.2.1
  have h4 : (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(e+k)%10=5 :=
    hp'.2.2.2.2.1
  have cell0 : EarlierFinite.oddCell 1 1 a u 1 := ⟨hg,h0⟩
  obtain ⟨rfl,hu0⟩ := FourteenNineFinite.odd_head_one a u ha hu cell0
  have cell1 : EarlierFinite.oddCell 1 0 b t x := by
    refine ⟨hu0,?_⟩
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h1
  obtain ⟨B1,B2,B3,B4,B5,B6⟩ :=
    fourteen_nine_phase72_bounds U F b c d e h72
  rcases FourteenNineFinite.odd_second_one b t x hb ht hx cell1 with
    ⟨hb3,ht0⟩ | ⟨hb7,ht1⟩
  · subst b
    have cell2 : EarlierFinite.oddCell 0 t c s y := by
      refine ⟨rfl,?_⟩
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
    rcases FourteenNineFinite.odd_third_one t c s y ht hc hs hy cell2 with
      ⟨_,hc2,hs1⟩ | ⟨_,hc7,hs0⟩ | ⟨ht1,_,_⟩ | ⟨ht1,_,_⟩
    · subst c
      have cell3 : EarlierFinite.oddCell 0 1 d r z := by
        refine ⟨hs1,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
      rcases FourteenNineFinite.odd_fourth_after_two d r z hd hr hz cell3 with hd11|hd15
      · subst d
        exact (by decide : ¬(11≤10)) (B2 rfl rfl)
      · subst d
        exact (by decide : ¬(15≤10)) (B2 rfl rfl)
    · subst c
      have cell3 : EarlierFinite.oddCell 0 0 d r z := by
        refine ⟨hs0,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
      rcases FourteenNineFinite.odd_fourth_after_seven d r z hd hr hz cell3 with
        ⟨hd1,_⟩ | ⟨hd5,hr1⟩
      · subst d
        exact (by decide : ¬(4≤1)) (B3 rfl rfl)
      · subst d
        have cell4 : EarlierFinite.oddCell 0 1 e k 5 := by
          refine ⟨hr1,?_⟩
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using h4
        rcases FourteenNineFinite.odd_third_one 1 e k 5
            (by decide) he hk (Or.inl rfl) cell4 with
          ⟨h10,_,_⟩ | ⟨h10,_,_⟩ | ⟨_,he12,_⟩ | ⟨_,he17,_⟩
        · exact (by decide : (1:Nat)≠0) h10
        · exact (by decide : (1:Nat)≠0) h10
        · subst e
          exact (by decide : ¬(12≤10)) (B4 rfl rfl rfl)
        · subst e
          exact (by decide : ¬(17≤10)) (B4 rfl rfl rfl)
    · exact (by decide : (0:Nat)≠1) (ht0.symm.trans ht1)
    · exact (by decide : (0:Nat)≠1) (ht0.symm.trans ht1)
  · subst b
    have cell2 : EarlierFinite.oddCell 0 t c s y := by
      refine ⟨rfl,?_⟩
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using h2
    rcases FourteenNineFinite.odd_third_one t c s y ht hc hs hy cell2 with
      ⟨ht0,_,_⟩ | ⟨ht0,_,_⟩ | ⟨_,hc12,hs1⟩ | ⟨_,hc17,_⟩
    · exact (by decide : (1:Nat)≠0) (ht1.symm.trans ht0)
    · exact (by decide : (1:Nat)≠0) (ht1.symm.trans ht0)
    · subst c
      have cell3 : EarlierFinite.oddCell 1 1 d r z := by
        refine ⟨hs1,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
      rcases FourteenNineFinite.odd_fourth_after_twelve d r z hd hr hz cell3 with
        ⟨hd10,hr1⟩ | ⟨hd15,hr0⟩
      · subst d
        have cell4 : EarlierFinite.oddCell 1 1 e k 5 := by
          refine ⟨hr1,?_⟩
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using h4
        have hfive := fifth_five_high 1 e k (by decide) he hk cell4
        have he12 : e=12 := by
          simpa only [Nat.reduceMul,Nat.reduceAdd] using hfive.1
        have hk0 : k=0 := hfive.2
        subst e
        cases F with
        | nil =>
          have hn := accepted_length f1 [10,7,12,10,12]
            (1::x::y::z::5::0::T) (by decide) h73
          simp at hn
        | cons q G =>
          have hp6 := take_window_prefix f1 [10,7,12,10,12,q] G
          have hw6 := h73.2.2.1
          change frameWindow f1 ([10,7,12,10,12,q]++G)=
            f1.targetLeft++(1::x::y::z::5::0::T)++f1.targetRight at hw6
          rw [hw6] at hp6
          have hp6' : prefixFrame f1 [10,7,12,10,12,q]
              (exitCarry G.reverse 0)=[1,x,y,z,5,0] := by
            simpa [f1] using hp6.symm
          have hlast : [(q+1)%10+(q+exitCarry G.reverse 0)%10]=[0] := by
            simpa [prefixFrame,f1,digits,exitCarry] using
              congrArg (fun S : List Nat => S.drop 5) hp6'
          have hz := (List.cons.inj hlast).1
          have hhigh : (q+exitCarry G.reverse 0)/10=0 := by
            simpa only [k,high_cons] using hk0
          have hsmall : q+exitCarry G.reverse 0<10 := by omega
          rw [Nat.mod_eq_of_lt hsmall] at hz
          have hq0 : q=0 := by omega
          subst q
          simp only [Nat.zero_add,Nat.reduceAdd,Nat.reduceMod] at hz
          omega
      · subst d
        have cell4 : EarlierFinite.oddCell 1 0 e k 5 := by
          refine ⟨hr0,?_⟩
          simpa only [Nat.reduceAdd,Nat.reduceDiv] using h4
        have he2 : e=2 := by
          simpa only [Nat.reduceMul,Nat.reduceAdd] using
            (fifth_five_high 0 e k (by decide) he hk cell4).1
        subst e
        exact (by decide : ¬(8≤2)) (B6 rfl rfl rfl)
    · subst c
      exact (by decide : ¬(17≤16)) (B1 rfl)

#print axioms literal_72_73_no_fourteen_ten_source
end N228ClosingPrefix17415
