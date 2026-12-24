import P196.NeutralNineBoundaryClock.AbsorbedPreimage.Physical

/-! A whole actual predecessor block, for every absorbed length at least2.
The block is cut from the original even free word, and its complete emitted
word is the accepted odd Route suffix after removing only true9 holds. -/
namespace NeutralNineBoundaryClock.AbsorbedPreimage
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- No fixed odd carry sequence is assumed. The actual absorption length
determines the complete predecessor language, including every9 hold.
Both the source cut and its low inlet are physically attained. -/
theorem left20_absorbed_predecessor_word (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (ho : t%2=1)
    (hgain : tailNines (P t)+move t+2≤tailNines (P ((t+1)%228))) :
    let c := leftCarry (P t) t
    let g := tailNines (P ((t+1)%228))-(tailNines (P t)+move t)
    ∃ A U, P (t-1)=A++U++[4+10*(1-c)]++
        List.replicate (tailNines (P (t-1))) 9 ∧
      U.length+1=g ∧ Word false c U.reverse ∧
      exitCarry A (tableFrame ((t-1)%76)).lowIn≤1 ∧
      exitCarry (U++[4+10*(1-c)])
        (exitCarry A (tableFrame ((t-1)%76)).lowIn)=1-c := by
  dsimp only
  let i := t-1
  let j := (t+1)%228
  let c := leftCarry (P t) t
  let e := leftCarry (P i) i
  let r := tailNines (P t)
  let q := tailNines (P i)
  let s := tailNines (P j)
  let g := s-(r+move t)
  have ht0 : 0<t := by omega
  have hi : i<228 := by dsimp [i]; omega
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hi1 : i+1=t := by dsimp [i]; omega
  have him : (i+1)%228=t := by rw [hi1,Nat.mod_eq_of_lt ht]
  have heven : i%2=0 := by dsimp [i]; omega
  have hfirst : Accept (leftFrameAt i (leftCarry (P i) i))
      (P i++[9,9]) (P t++[9,9]) := by
    simpa only [him] using hL i hi
  have hsecond : Accept (leftFrameAt t (leftCarry (P t) t))
      (P t++[9,9]) (P j++[9,9]) := hL t ht
  have hc : c≤1 := exit_bound (P t++[9,9]) _ (low_in_bound t) hsecond.1
  have hec : e≤1 := exit_bound (P i++[9,9]) _ (low_in_bound i) hfirst.1
  have hs := NonSaturation.tail_at_most_nineteen P hw hL j hj
  change s≤19 at hs
  have hg : 2≤g := by
    change r+move t+2≤s at hgain
    change 2≤s-(r+move t)
    omega
  have hcount : g+r+move t=s := by
    change r+move t+2≤s at hgain
    change (s-(r+move t))+r+move t=s
    omega
  obtain ⟨E,x,hx,hp,hspecial,_⟩ :=
    GainTwo.left20_two_gain_previous_nine P hw hL t ht ho hgain
  change P i=E++[9,x]++List.replicate q 9 at hp
  change oppositeBand x=4+10*c at hspecial
  have hxn : x≠9 := by omega
  have hp0 : P i=(E++[9])++[x]++List.replicate q 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
  obtain ⟨T,hmid,hRun,hFlip⟩ :=
    even_defect_transport (P i) (P t) (E++[9]) x q i (hw i hi) (hw t ht)
      hp0 hxn heven hfirst hsecond.1
  change r+1=q+move i at hRun
  have hflip : c=1-e := by simpa only [hi1] using hFlip
  have heval : e=1-c := by omega
  have hxval : x=4+10*(1-c) := by
    rcases hx with rfl|rfl
    · change 14=4+10*c at hspecial
      omega
    · change 4=4+10*c at hspecial
      omega
  have hsize := congrArg List.length hp
  simp only [hw i hi,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate] at hsize
  have hm := move_bound i
  have hge : g-2≤E.length := by omega
  let k := E.length-(g-2)
  let A := E.take k
  let R := E.drop k
  let U := R++[9]
  let V := U++[x]
  have hE : E=A++R := (List.take_append_drop k E).symm
  have hR : R.length=g-2 := by
    dsimp [R,k]
    rw [List.length_drop]
    omega
  have hU : U.length+1=g := by
    dsimp [U]
    simp only [List.length_append,List.length_singleton,hR]
    omega
  have hVlen : V.length=g := by
    dsimp [V]
    simp only [List.length_append,List.length_singleton]
    exact hU
  have hVne : V≠[] := by intro hn; simp only [hn,List.length_nil] at hVlen; omega
  have hsource : P i=A++V++List.replicate q 9 := by
    rw [hp,hE]
    simp only [V,U,List.append_assoc,List.cons_append,List.nil_append]
  let F := T++[4+10*c]
  have hmid' : P t=F++List.replicate r 9 := by
    simpa only [F,hspecial] using hmid
  have hFsize := congrArg List.length hmid'
  simp only [hw t ht,List.length_append,List.length_replicate] at hFsize
  have hgF : g≤F.length := by omega
  let k' := F.length-g
  let D := F.take k'
  let Y := F.drop k'
  have hF : F=D++Y := (List.take_append_drop k' F).symm
  have hYlen : Y.length=g := by
    dsimp [Y,k']
    rw [List.length_drop]
    omega
  have htarget : P t=D++Y++List.replicate r 9 := by rw [hmid',hF]
  have hAb : bounded A := by
    intro u hu
    exact hfirst.1 u (by
      rw [hsource]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu)))
  have hVb : bounded V := by
    intro u hu
    exact hfirst.1 u (by
      rw [hsource]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu)))
  have hDb : bounded D := by
    intro u hu
    exact hsecond.1 u (by
      rw [htarget]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu)))
  have hYb : bounded Y := by
    intro u hu
    exact hsecond.1 u (by
      rw [htarget]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu)))
  let l := exitCarry A (tableFrame (i%76)).lowIn
  let a := exitCarry D (tableFrame (t%76)).lowIn
  have hl : l≤1 := exit_bound A _ (low_in_bound i) hAb
  have ha : a≤1 := exit_bound D _ (low_in_bound t) hDb
  have himage := even_block_image (P i) (P t) A V D Y q r i
    (hw i hi) (hw t ht) hVne hsource htarget (hVlen.trans hYlen.symm)
      hRun heven hfirst
  change exitCarry V l=e ∧ inner V l (1-e) (9*(1-e))=Y at himage
  have hinner : inner V l c (9*c)=Y := by
    simpa only [← hflip] using himage.2
  have hexit : exitCarry V l=1-c := himage.1.trans heval
  obtain ⟨D0,B0,hPB,hBlen,hroute⟩ :=
    NeutralNineOddAbsorption.odd_target_suffix_route (P t) (P j) t
      (hw t ht) (hw j hj) ho hsecond
  have hBlen' : B0.length=g+r := by
    change B0.length=s-move t at hBlen
    omega
  have hshape : D0++B0=D++(Y++List.replicate r 9) := by
    exact hPB.symm.trans (by simpa only [List.append_assoc] using htarget)
  have hDsize : D0.length=D.length := by
    have hz := congrArg List.length hshape
    simp only [List.length_append,List.length_replicate,hBlen',hYlen] at hz
    omega
  obtain ⟨hD0,hB0⟩ := append_split_eq D0 D B0 (Y++List.replicate r 9) hDsize hshape
  rw [hD0,hB0] at hroute
  have hstrip := route_strip_nines Y r a c ha hc hYb hroute
  have hVshape : V=U++[4+10*(1-c)] := by simp only [V,hxval]
  have hword : Word false c U.reverse := by
    apply inner_predecessor_word U c l a hc hl ha
    · rw [← hVshape]
      exact hVb
    · rw [← hVshape,hinner]
      exact hYb
    · rw [← hVshape]
      exact hexit
    · rw [← hVshape,hinner]
      exact hstrip.1
    · rw [← hVshape,hinner]
      simpa only [hYlen,hU] using hstrip.2
  refine ⟨A,U,?_,hU,hword,hl,?_⟩
  · simpa only [hVshape,List.append_assoc] using hsource
  · rw [← hVshape]
    exact hexit

#print axioms left20_absorbed_predecessor_word
end NeutralNineBoundaryClock.AbsorbedPreimage
