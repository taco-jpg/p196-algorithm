import P196.NeutralNineBoundaryClock.AbsorbedPreimage.Pattern

/-! The actual even crop and the existing odd neutral Route share one
complete emitted block. Synthetic border coefficients are never identified
with free source coefficients. -/
namespace NeutralNineBoundaryClock.AbsorbedPreimage
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem window_nine_suffix (V : List Nat) (l c n b : Nat)
    (hl : l≤1) (hc : c≤1) (hV : bounded V) (he : exitCarry V l=c) :
    window (V++List.replicate n 9) l (1-c) [9*(1-c)] [b] [] =
      window V l (1-c) [9*(1-c)] [b] []++List.replicate n 9 := by
  induction V generalizing l b with
  | nil =>
    change l=c at he
    subst l
    simpa only [List.nil_append,window,digits,List.reverse_nil,
      List.append_nil,List.singleton_append,List.zipWith_cons_cons,
      List.zipWith_nil_left] using even_nines_window n c b hc
  | cons x V ih =>
    have hx : x≤18 := hV x (by simp)
    have hV' : bounded V := fun y hy => hV y (by simp [hy])
    have hl' : (x+l)/10≤1 := by omega
    have he' : exitCarry V ((x+l)/10)=c := he
    have hrev : exitCarry (V++List.replicate n 9).reverse (1-c)=
        exitCarry V.reverse (1-c) := by
      rw [List.reverse_append,List.reverse_replicate,exit_append,
        nine_exit n (1-c) (by omega)]
    rw [List.cons_append,NeutralEvenBarrier.window_cons,
      ih ((x+l)/10) _ hl' hV' he',NeutralEvenBarrier.window_cons,hrev]
    rfl

private theorem window_head (V : List Nat) (l h L b : Nat) (hne : V≠[]) :
    ∃ z, window V l h [L] [b] []=z::inner V l h L := by
  cases V with
  | nil => exact False.elim (hne rfl)
  | cons x V =>
    refine ⟨(x+l)%10+b,?_⟩
    simp only [inner,NeutralEvenBarrier.window_cons,List.tail_cons]

/-- The same whole inner block occurs inside the genuine even target.
Its left cut is justified by equal physical prefix lengths, after the
complete right border and synthetic99 collar have been retained. -/
theorem even_block_image (P P' A V D Y : List Nat) (r r' t : Nat)
    (hw : P.length=20) (hw' : P'.length=20) (hne : V≠[])
    (hp : P=A++V++List.replicate r 9)
    (hp' : P'=D++Y++List.replicate r' 9)
    (hlen : V.length=Y.length)
    (hrun : r'+1=r+move t) (heven : t%2=0)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9])) :
    let l := exitCarry A (tableFrame (t%76)).lowIn
    let c := leftCarry P t
    exitCarry V l=c ∧ inner V l (1-c) (9*(1-c))=Y := by
  dsimp only
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let l := exitCarry A f.lowIn
  let j := exitCarry (P++[9,9]).reverse (1-c)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hQ : P++[9,9]=A++(V++List.replicate (r+2) 9) := by
    rw [hp]
    have hn : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=_
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn]
  have hA : bounded A := fun x hx =>
    h.1 x (by rw [hQ]; exact List.mem_append_left _ hx)
  have hV : bounded V := fun x hx =>
    h.1 x (by rw [hQ]; exact List.mem_append_right _ (List.mem_append_left _ hx))
  have hl : l≤1 := exit_bound A f.lowIn hf.lowIn hA
  have hvc : exitCarry V l≤1 := exit_bound V l hl hV
  have hec : exitCarry V l=c := by
    change exitCarry V l=exitCarry (P++[9,9]) f.lowIn
    rw [hQ,exit_append,exit_append,nine_exit (r+2) (exitCarry V l) hvc]
  have hHlen : (highPrefix f j).length=1 := by
    simpa only [heven,if_pos rfl] using high_prefix_length t j
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hHlen
  have hb9 : b≤9 := Neighbor.high_prefix_digit t j b hb
  have hHL : f.highLeft0.length=1 := by
    simpa only [parity76,heven,if_pos rfl] using (table_facts t).2.1
  have hR : f.highRight0.length=0 := by
    have hs : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
    omega
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hb,hR,List.replicate_zero,hQ] at hwin
  obtain ⟨B,v,hB,hv,hsplit⟩ := Neighbor.even_prefix_split_digit A
    (V++List.replicate (r+2) 9) f.lowIn (1-c) (9*(1-c)) b hb9
  rw [window_nine_suffix V l c (r+2) v hl hc hV hec] at hsplit
  obtain ⟨z,hz⟩ := window_head V l (1-c) (9*(1-c)) v hne
  rw [hz] at hsplit
  have hfull : ((B++[z])++inner V l (1-c) (9*(1-c)))++
      List.replicate (r+2) 9=targetWord t P' := by
    calc
      _ = window (A++(V++List.replicate (r+2) 9)) f.lowIn (1-c)
          [9*(1-c)] [b] [] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hsplit.symm
      _ = _ := hwin
  have hm := move_bound t
  have hcount : r'+(3-move t)=r+2 := by omega
  have htarget : targetWord t P'=
      ((f.targetLeft++D)++Y)++List.replicate (r+2) 9 := by
    rw [target_as_nines,hp']
    simpa only [f,List.append_assoc,List.replicate_append_replicate,hcount]
  have heq := (List.append_left_inj (List.replicate (r+2) 9)).mp
    (hfull.trans htarget)
  have hsize := congrArg List.length hp
  have hsize' := congrArg List.length hp'
  simp only [hw,hw',List.length_append,List.length_replicate] at hsize hsize'
  have hmove : f.targetLeft.length=move t := (table_facts t).2.2.1
  have hpref : (B++[z]).length=(f.targetLeft++D).length := by
    simp only [List.length_append,List.length_singleton,hB]
    omega
  refine ⟨hec,?_⟩
  calc
    inner V l (1-c) (9*(1-c)) =
        (((B++[z])++inner V l (1-c) (9*(1-c))).drop (B++[z]).length) :=
      List.drop_left.symm
    _ = (((f.targetLeft++D)++Y).drop (f.targetLeft++D).length) := by rw [heq,hpref]
    _ = Y := List.drop_left

theorem append_split_eq (A B X Y : List Nat)
    (hlen : A.length=B.length) (h : A++X=B++Y) : A=B ∧ X=Y := by
  have ha : A=B := by
    have htake := congrArg (fun W : List Nat => W.take A.length) h
    change (A++X).take A.length=(B++Y).take A.length at htake
    rw [List.take_left] at htake
    rw [hlen,List.take_left] at htake
    exact htake
  refine ⟨ha,?_⟩
  rw [ha] at h
  exact List.append_cancel_left h

/-- Remove precisely an actual complementary-carry terminal9 suffix from
the accepted inverse Route, preserving the true low exit of the block. -/
theorem route_strip_nines (Y : List Nat) (r a c : Nat)
    (ha : a≤1) (hc : c≤1) (hY : bounded Y)
    (hr : Route
      (state a (exitCarry (Y++List.replicate r 9).reverse (1-c)))
      (Y++List.replicate r 9) (state c (1-c))) :
    exitCarry Y a=c ∧ NeutralRunInverse.aligned Y a (1-c)=
      List.replicate Y.length 9 := by
  have hB : bounded (Y++List.replicate r 9) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hY x hx
    · simp only [List.mem_replicate] at hx
      omega
  have hhe : exitCarry (Y++List.replicate r 9).reverse (1-c)≤1 :=
    exit_bound _ _ (by omega) (by
      intro x hx
      exact hB x (List.mem_reverse.mp hx))
  have hp := (neutral_ports_iff (Y++List.replicate r 9) a
    (exitCarry (Y++List.replicate r 9).reverse (1-c)) c (1-c)
      ha hhe hc (by omega) hB).mpr hr
  have hyc := exit_bound Y a ha hY
  have he := hp.1
  rw [exit_append,nine_exit r (exitCarry Y a) hyc] at he
  have hn := hp.2.2
  rw [aligned_append,List.reverse_replicate,nine_exit r (1-c) (by omega),
    he,nine_aligned r c hc] at hn
  simp only [List.length_append,List.length_replicate] at hn
  have hrep : List.replicate (Y.length+r) 9=
      List.replicate Y.length 9++List.replicate r 9 :=
    List.replicate_append_replicate.symm
  rw [hrep] at hn
  exact ⟨he,(List.append_left_inj (List.replicate r 9)).mp hn⟩

end NeutralNineBoundaryClock.AbsorbedPreimage
