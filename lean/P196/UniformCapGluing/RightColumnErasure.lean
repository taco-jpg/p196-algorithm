import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED.
Exact deletion of a common spatial block in the original right-cap equations.
The two cut carries and the repeated preceding coefficient are actual data.
The theorem does not assert that two such cuts exist, or that an actual cap
exists, or that its complete forward history has period 114.
-/
namespace N76RightColumnErasure
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Remove exactly n entries after the first i entries. -/
def eraseBlock (i n : Nat) (Q : List Nat) : List Nat :=
  Q.take i ++ Q.drop (i+n)

private theorem take_join (A B : List Nat) :
    (A++B).take A.length=A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change a::(A++B).take A.length=a::A
    exact congrArg (List.cons a) ih

private theorem drop_join (A B : List Nat) :
    (A++B).drop A.length=B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (A++B).drop A.length=B
    exact ih

private theorem erase_join (A B C : List Nat) :
    eraseBlock A.length B.length (A++B++C)=A++C := by
  have ht : (A++B++C).take A.length=A := by
    rw [List.append_assoc]
    exact take_join A (B++C)
  have hd : (A++B++C).drop (A.length+B.length)=C := by
    simpa only [List.length_append] using drop_join (A++B) C
  simp only [eraseBlock,ht,hd]

private theorem zip_erase (LP LA LS HP HA HS : List Nat)
    (hp : LP.length=HP.length) (ha : LA.length=HA.length) :
    eraseBlock LP.length LA.length
      (List.zipWith (·+·) (LP++LA++LS) (HP++HA++HS)) =
      List.zipWith (·+·) (LP++LS) (HP++HS) := by
  have hz :
      List.zipWith (·+·) (LP++LA++LS) (HP++HA++HS) =
      List.zipWith (·+·) LP HP ++
        List.zipWith (·+·) LA HA ++ List.zipWith (·+·) LS HS := by
    simpa only [List.append_assoc] using
      (List.zipWith_append (f := fun a b : Nat => a+b)
        (l₁ := LP++LA) (l₂ := HP++HA) (l₁' := LS) (l₂' := HS)
        (by simp only [List.length_append,hp,ha])).trans
        (congrArg (fun X => X++List.zipWith (·+·) LS HS)
          (List.zipWith_append hp))
  have hpz : (List.zipWith (·+·) LP HP).length=LP.length := by
    simp only [List.length_zipWith,hp,Nat.min_self]
  have haz : (List.zipWith (·+·) LA HA).length=LA.length := by
    simp only [List.length_zipWith,ha,Nat.min_self]
  calc
    eraseBlock LP.length LA.length
        (List.zipWith (·+·) (LP++LA++LS) (HP++HA++HS)) =
        List.zipWith (·+·) LP HP ++ List.zipWith (·+·) LS HS := by
      rw [hz]
      simpa only [hpz,haz] using erase_join
        (List.zipWith (·+·) LP HP) (List.zipWith (·+·) LA HA)
        (List.zipWith (·+·) LS HS)
    _ = List.zipWith (·+·) (LP++LS) (HP++HS) :=
      (List.zipWith_append hp).symm

private theorem loop_exits (U V S : List Nat) (li hi : Nat)
    (hl : exitCarry V (exitCarry U li)=exitCarry U li)
    (hh : exitCarry V.reverse (exitCarry S.reverse hi)=exitCarry S.reverse hi) :
    exitCarry (U++V++S) li=exitCarry (U++S) li ∧
      exitCarry (U++V++S).reverse hi=exitCarry (U++S).reverse hi := by
  simp only [exit_append,List.reverse_append,hl,hh,and_self]

private theorem loop_digits (U V S : List Nat) (li hi : Nat)
    (hl : exitCarry V (exitCarry U li)=exitCarry U li)
    (hh : exitCarry V.reverse (exitCarry S.reverse hi)=exitCarry S.reverse hi) :
    digits (U++V++S) li =
        digits U li ++ digits V (exitCarry U li) ++ digits S (exitCarry U li) ∧
      (digits (U++V++S).reverse hi).reverse =
        (digits U.reverse (exitCarry S.reverse hi)).reverse ++
        (digits V.reverse (exitCarry S.reverse hi)).reverse ++
        (digits S.reverse hi).reverse ∧
      digits (U++S) li=digits U li++digits S (exitCarry U li) ∧
      (digits (U++S).reverse hi).reverse =
        (digits U.reverse (exitCarry S.reverse hi)).reverse ++
        (digits S.reverse hi).reverse := by
  simp only [digits_append,exit_append,List.reverse_append,hl,hh,List.append_assoc,
    and_self]

private theorem reverse_digits_last (P : List Nat) (a h : Nat) :
    (digits (P++[a]).reverse h).reverse =
      (digits P.reverse ((a+h)/10)).reverse ++ [(a+h)%10] := by
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,digits]

/-- Equal actual carry states allow removal of a block ending in the same
coefficient as the retained prefix. The repeated coefficient aligns a
one-cell high-side shift; the terminal pads remain present. -/
theorem window_erase_sandwich (P A S : List Nat) (a li hi : Nat)
    (L H R : List Nat) (hH : H.length≤1)
    (hl : exitCarry (A++[a]) (exitCarry (P++[a]) li)=exitCarry (P++[a]) li)
    (hh : exitCarry (A++[a]).reverse (exitCarry S.reverse hi)=exitCarry S.reverse hi) :
    eraseBlock (P.length+1) (A.length+1)
      (window ((P++[a])++(A++[a])++S) li hi L H R) =
      window ((P++[a])++S) li hi L H R := by
  obtain ⟨hDF,hHF,hDS,hHS⟩ := loop_digits (P++[a]) (A++[a]) S li hi hl hh
  let DP := digits (P++[a]) li
  let DA := digits (A++[a]) (exitCarry (P++[a]) li)
  let DS := digits S (exitCarry (P++[a]) li) ++ L
  let HP := (digits P.reverse ((a+exitCarry S.reverse hi)/10)).reverse
  let HA := (digits A.reverse ((a+exitCarry S.reverse hi)/10)).reverse
  let HS := (digits S.reverse hi).reverse ++ R
  let b := (a+exitCarry S.reverse hi)%10
  cases H with
  | nil =>
    have hp : DP.length=(HP++[b]).length := by
      simp only [DP,HP,digits_length,List.length_append,List.length_reverse,
        List.length_cons,List.length_nil,Nat.add_zero]
    have ha : DA.length=(HA++[b]).length := by
      simp only [DA,HA,digits_length,List.length_append,List.length_reverse,
        List.length_cons,List.length_nil,Nat.add_zero]
    have hz := zip_erase DP DA DS (HP++[b]) (HA++[b]) HS hp ha
    simp only [window,hDF,hHF,hDS,hHS,reverse_digits_last,List.nil_append]
    simpa only [DP,DA,DS,HP,HA,HS,b,digits_length,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero,List.append_assoc] using hz
  | cons h H =>
    have tailLength : H.length=0 := by
      simp only [List.length_cons] at hH
      omega
    have tailNil : H=[] := List.length_eq_zero_iff.mp tailLength
    subst H
    have hp : DP.length=(h::HP).length := by
      simp only [DP,HP,digits_length,List.length_append,List.length_reverse,
        List.length_cons,List.length_nil,Nat.add_zero]
    have ha : DA.length=(b::HA).length := by
      simp only [DA,HA,digits_length,List.length_append,List.length_reverse,
        List.length_cons,List.length_nil,Nat.add_zero]
    have hz := zip_erase DP DA DS (h::HP) (b::HA) (b::HS) hp ha
    simp only [window,hDF,hHF,hDS,hHS,reverse_digits_last]
    simpa only [DP,DA,DS,HP,HA,HS,b,digits_length,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero,List.cons_append,
      List.nil_append,List.append_assoc] using hz

private theorem target_erase (TL TR P A S : List Nat) (b : Nat)
    (ht : TL.length≤1) :
    eraseBlock (P.length+1) (A.length+1)
      (TL++((P++[b])++(A++[b])++S)++TR) =
      TL++((P++[b])++S)++TR := by
  cases TL with
  | nil =>
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,
      List.nil_append,List.append_assoc] using
      erase_join (P++[b]) (A++[b]) (S++TR)
  | cons t TL =>
    have tailLength : TL.length=0 := by
      simp only [List.length_cons] at ht
      omega
    have tailNil : TL=[] := List.length_eq_zero_iff.mp tailLength
    subst TL
    simpa only [List.length_cons,List.cons_append,List.nil_append,List.append_assoc] using
      erase_join (t::P) (b::A) (b::(S++TR))

private theorem bounded_erase (U V S : List Nat) (h : bounded (U++V++S)) :
    bounded (U++S) := by
  intro x hx
  rcases List.mem_append.mp hx with hu|hs
  · exact h x (List.mem_append_left S (List.mem_append_left V hu))
  · exact h x (List.mem_append_right (U++V) hs)

/-- Full acceptance survives the same block deletion on source and target.
Both possible target padding locations are covered. All selected pads and
both physical guards are preserved through the actual exit equalities. -/
theorem accept_erase_sandwich (f : CapFrame)
    (P A S P' A' S' : List Nat) (a b : Nat) (hf : Shape f)
    (hp : P.length=P'.length) (ha : A.length=A'.length)
    (hl : exitCarry (A++[a]) (exitCarry (P++[a]) f.lowIn)=
      exitCarry (P++[a]) f.lowIn)
    (hh : exitCarry (A++[a]).reverse (exitCarry S.reverse f.highIn)=
      exitCarry S.reverse f.highIn)
    (h : Accept f ((P++[a])++(A++[a])++S) ((P'++[b])++(A'++[b])++S')) :
    Accept f ((P++[a])++S) ((P'++[b])++S') := by
  obtain ⟨el,eh⟩ := loop_exits (P++[a]) (A++[a]) S f.lowIn f.highIn hl hh
  have hH : (hiPad f ((P++[a])++(A++[a])++S)).length≤1 := by
    rw [selected_hi_length _ _ hf]
    have hs := hf.highSum
    omega
  have ht : f.targetLeft.length≤1 := by
    have hs := hf.targetSum
    omega
  have hw := window_erase_sandwich P A S a f.lowIn f.highIn
    (loPad f ((P++[a])++(A++[a])++S))
    (hiPad f ((P++[a])++(A++[a])++S))
    (endPad f ((P++[a])++(A++[a])++S)) hH hl hh
  have frameEq :
      eraseBlock (P.length+1) (A.length+1)
        (frameWindow f ((P++[a])++(A++[a])++S)) =
        frameWindow f ((P++[a])++S) := by
    simpa only [frameWindow,loPad,hiPad,endPad,el,eh] using hw
  refine ⟨bounded_erase (P++[a]) (A++[a]) S h.1,?_,?_,?_⟩
  · simpa only [eh] using h.2.1
  · have he := congrArg (eraseBlock (P.length+1) (A.length+1)) h.2.2.1
    rw [frameEq] at he
    calc
      frameWindow f ((P++[a])++S) =
          eraseBlock (P.length+1) (A.length+1)
            (f.targetLeft++((P'++[b])++(A'++[b])++S')++f.targetRight) := he
      _ = f.targetLeft++((P'++[b])++S')++f.targetRight := by
        rw [hp,ha]
        exact target_erase f.targetLeft f.targetRight P' A' S' b ht
  · simpa only [el] using h.2.2.2

private theorem right_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (rightFrame f c d v) where
  lowIn := hc
  highIn := hf.highIn
  lowHead0 := hf.lowHead0
  lowHead1 := hf.lowHead1
  highLeft := rfl
  highRight := hf.highRight
  highSum := by
    simpa only [rightFrame,List.length_replicate] using hf.highSum
  targetSum := by
    simpa only [rightFrame,List.length_replicate] using hf.targetSum

/-- A simultaneous actual-cap erasure. At every original clock, the source
is factored around two equal preceding coefficients. The deleted block
returns both actual carry states to their respective cut states. Prefix
and block lengths agree across each edge, including 227 to 0. -/
theorem right228_erase_sandwich
    (P A S : Nat → List Nat) (a : Nat → Nat) (rotation : Nat)
    (hp : ∀ t,t<228→(P t).length=(P ((t+1)%228)).length)
    (ha : ∀ t,t<228→(A t).length=(A ((t+1)%228)).length)
    (hl : ∀ t,t<228→
      exitCarry (A t++[a t]) (exitCarry (P t++[a t]) (sixCarry rotation t)) =
        exitCarry (P t++[a t]) (sixCarry rotation t))
    (hh : ∀ t,t<228→
      exitCarry (A t++[a t]).reverse
        (exitCarry (S t).reverse (tableFrame (t%76)).highIn) =
        exitCarry (S t).reverse (tableFrame (t%76)).highIn)
    (h : Right228 (fun t => (P t++[a t])++(A t++[a t])++S t) rotation) :
    Right228 (fun t => (P t++[a t])++S t) rotation := by
  intro t ht
  let u := sixValue rotation t
  let c := sixCarry rotation t
  let d := sixDigit rotation t
  let next := (t+1)%228
  let v := sixValue rotation next
  let f := rightFrame (tableFrame (t%76)) c d v
  have hc : c≤1 := by
    have hu := six_bound rotation t
    dsimp only [c,sixCarry]
    omega
  have hreset : (u+c)/10=c := six_reset rotation t c hc
  have prefixCarry :
      exitCarry (([u,u]++P t)++[a t]) c =
        exitCarry (P t++[a t]) c := by
    simp only [exit_append,exitCarry,hreset]
  have hlow :
      exitCarry (A t++[a t]) (exitCarry (([u,u]++P t)++[a t]) c) =
        exitCarry (([u,u]++P t)++[a t]) c := by
    rw [prefixCarry]
    exact hl t ht
  have hshape : Shape f :=
    right_shape (tableFrame (t%76)) c d v
      (table_shape (t%76) (Nat.mod_lt _ (by decide))) hc
  have prefixLength : ([u,u]++P t).length=([v,v]++P next).length := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      congrArg (fun n : Nat => 2+n) (hp t ht)
  have original :
      Accept f ((([u,u]++P t)++[a t])++(A t++[a t])++S t)
        ((([v,v]++P next)++[a next])++(A next++[a next])++S next) := by
    simpa only [f,u,c,d,v,next,List.append_assoc] using h t ht
  have shorter := accept_erase_sandwich f ([u,u]++P t) (A t) (S t)
    ([v,v]++P next) (A next) (S next) (a t) (a next) hshape
    prefixLength (ha t ht) hlow (hh t ht) original
  simpa only [f,u,c,d,v,next,List.append_assoc] using shorter

private theorem take_cut (Q : List Nat) (p : Nat) (hp : p<Q.length) :
    Q.take (p+1)=Q.take p++[Q.getD p 0] := by
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,
    Option.getD_some] using (List.take_append_getElem hp).symm

private theorem getD_drop (Q : List Nat) (p n : Nat) :
    (Q.drop p).getD n 0=Q.getD (p+n) 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]

/-- The complete concrete factorization at two equal preceding cells.
The two tail formulas include an empty suffix at the right boundary. -/
private theorem equal_cut_factor (Q : List Nat) (p q : Nat)
    (hpq : p<q) (hq : q<Q.length) (he : Q.getD p 0=Q.getD q 0) :
    let P := Q.take p
    let A := (Q.drop (p+1)).take (q-(p+1))
    let S := Q.drop (q+1)
    let a := Q.getD p 0
    Q=(P++[a])++(A++[a])++S ∧
    P.length=p ∧ A.length=q-(p+1) ∧
    Q.take (p+1)=P++[a] ∧
    Q.take (q+1)=(P++[a])++(A++[a]) ∧
    Q.drop (p+1)=(A++[a])++S := by
  let n := q-(p+1)
  have hp : p<Q.length := Nat.lt_trans hpq hq
  have idx : p+1+n=q := by dsimp only [n]; omega
  have idxNext : p+1+(n+1)=q+1 := by omega
  have hn : n<(Q.drop (p+1)).length := by
    rw [List.length_drop]
    omega
  have cell : (Q.drop (p+1)).getD n 0=Q.getD p 0 := by
    rw [getD_drop,idx]
    exact he.symm
  have first := take_cut Q p hp
  have second :
      (Q.drop (p+1)).take (n+1)=
        (Q.drop (p+1)).take n++[Q.getD p 0] := by
    rw [take_cut (Q.drop (p+1)) n hn,cell]
  have tailDrop : (Q.drop (p+1)).drop (n+1)=Q.drop (q+1) := by
    rw [List.drop_drop,idxNext]
  have tailFactor :
      Q.drop (p+1)=((Q.drop (p+1)).take n++[Q.getD p 0])++Q.drop (q+1) := by
    have split := (List.take_append_drop (n+1) (Q.drop (p+1))).symm
    rw [second,tailDrop] at split
    exact split
  have whole :
      Q=(Q.take p++[Q.getD p 0])++
        ((Q.drop (p+1)).take n++[Q.getD p 0])++Q.drop (q+1) := by
    have split := (List.take_append_drop (p+1) Q).symm
    rw [first,tailFactor] at split
    simpa only [List.append_assoc] using split
  have secondPrefix :
      Q.take (q+1)=(Q.take p++[Q.getD p 0])++
        ((Q.drop (p+1)).take n++[Q.getD p 0]) := by
    rw [←idxNext,List.take_add,first,second]
  refine ⟨whole,?_,?_,first,secondPrefix,tailFactor⟩
  · exact List.length_take_of_le (by omega)
  · exact List.length_take_of_le (by omega)

/-- Delete a common interval from every row when its two complete cut
profiles agree. The cut profile contains the preceding source coefficient,
the actual forward-prefix exit and the actual reverse-suffix exit.
This is a full original Right228 cap, including the moving target padding
and the closing edge. Every row becomes strictly shorter. -/
theorem right228_erase_equal_cut_profiles
    (R : Nat → List Nat) (rotation p q : Nat) (h : Right228 R rotation)
    (hpq : p<q) (hw : ∀ t,t<228→q<(R t).length)
    (hc : ∀ t,t<228→(R t).getD p 0=(R t).getD q 0)
    (hl : ∀ t,t<228→
      exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
        exitCarry ((R t).take (q+1)) (sixCarry rotation t))
    (hh : ∀ t,t<228→
      exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
        exitCarry ((R t).drop (q+1)).reverse (tableFrame (t%76)).highIn) :
    Right228 (fun t => (R t).take (p+1)++(R t).drop (q+1)) rotation ∧
      ∀ t,t<228→
        ((R t).take (p+1)++(R t).drop (q+1)).length<(R t).length := by
  let P := fun t => (R t).take p
  let A := fun t => ((R t).drop (p+1)).take (q-(p+1))
  let S := fun t => (R t).drop (q+1)
  let a := fun t => (R t).getD p 0
  have factor := fun t (ht : t<228) => equal_cut_factor (R t) p q hpq (hw t ht) (hc t ht)
  have hp : ∀ t,t<228→(P t).length=p := fun t ht => (factor t ht).2.1
  have ha : ∀ t,t<228→(A t).length=q-(p+1) := fun t ht => (factor t ht).2.2.1
  have hlow : ∀ t,t<228→
      exitCarry (A t++[a t]) (exitCarry (P t++[a t]) (sixCarry rotation t))=
        exitCarry (P t++[a t]) (sixCarry rotation t) := by
    intro t ht
    have eq := (hl t ht).symm
    rw [(factor t ht).2.2.2.1,(factor t ht).2.2.2.2.1] at eq
    simpa only [exit_append] using eq
  have hhigh : ∀ t,t<228→
      exitCarry (A t++[a t]).reverse
        (exitCarry (S t).reverse (tableFrame (t%76)).highIn)=
        exitCarry (S t).reverse (tableFrame (t%76)).highIn := by
    intro t ht
    have eq := hh t ht
    rw [(factor t ht).2.2.2.2.2] at eq
    simpa only [List.reverse_append,exit_append] using eq
  have original :
      Right228 (fun t => (P t++[a t])++(A t++[a t])++S t) rotation := by
    intro t ht
    have he := h t ht
    rw [(factor t ht).1,(factor ((t+1)%228) (Nat.mod_lt _ (by decide))).1] at he
    exact he
  have erased := right228_erase_sandwich P A S a rotation
    (by
      intro t ht
      rw [hp t ht,hp ((t+1)%228) (Nat.mod_lt _ (by decide))])
    (by
      intro t ht
      rw [ha t ht,ha ((t+1)%228) (Nat.mod_lt _ (by decide))])
    hlow hhigh original
  constructor
  · intro t ht
    have he := erased t ht
    have here : (P t++[a t])++S t=(R t).take (p+1)++(R t).drop (q+1) := by
      rw [(factor t ht).2.2.2.1]
    have next :
        (P ((t+1)%228)++[a ((t+1)%228)])++S ((t+1)%228)=
          (R ((t+1)%228)).take (p+1)++(R ((t+1)%228)).drop (q+1) := by
      rw [(factor ((t+1)%228) (Nat.mod_lt _ (by decide))).2.2.2.1]
    change Accept
      (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
        (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
      ([sixValue rotation t,sixValue rotation t]++((P t++[a t])++S t))
      ([sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)]++
        ((P ((t+1)%228)++[a ((t+1)%228)])++S ((t+1)%228))) at he
    rw [here,next] at he
    exact he
  · intro t ht
    have hq := hw t ht
    rw [List.length_append,List.length_take_of_le (by omega),List.length_drop]
    omega

/-- A cap minimal by its phase-zero width has no repeated common cut
profile. Minimality is an explicit premise; no actual cap is asserted. -/
theorem right228_minimal_profiles_distinct
    (R : Nat → List Nat) (rotation p q : Nat) (h : Right228 R rotation)
    (hmin : ∀ S : Nat → List Nat,Right228 S rotation→(R 0).length≤(S 0).length)
    (hpq : p<q) (hw : ∀ t,t<228→q<(R t).length) :
    ¬ ((∀ t,t<228→(R t).getD p 0=(R t).getD q 0) ∧
      (∀ t,t<228→
        exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
          exitCarry ((R t).take (q+1)) (sixCarry rotation t)) ∧
      (∀ t,t<228→
        exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
          exitCarry ((R t).drop (q+1)).reverse (tableFrame (t%76)).highIn)) := by
  rintro ⟨hc,hl,hh⟩
  obtain ⟨shorter,strict⟩ := right228_erase_equal_cut_profiles R rotation p q h hpq hw hc hl hh
  have minimal := hmin (fun t => (R t).take (p+1)++(R t).drop (q+1)) shorter
  change (R 0).length≤((R 0).take (p+1)++(R 0).drop (q+1)).length at minimal
  have smaller := strict 0 (by decide)
  omega

end N76RightColumnErasure

#print axioms N76RightColumnErasure.window_erase_sandwich
#print axioms N76RightColumnErasure.accept_erase_sandwich
#print axioms N76RightColumnErasure.right228_erase_sandwich

#print axioms N76RightColumnErasure.right228_erase_equal_cut_profiles
#print axioms N76RightColumnErasure.right228_minimal_profiles_distinct
