import P196.W20ScalarT240.Terminal57EightFifthAlgebra
import P196.W20ScalarT240.Terminal56SixTwelveSixteenSourceActual
import P196.W20ScalarT240.Terminal65ThirteenNineExcluded

namespace W20ScalarT240.Terminal57EightFifth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem early_head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+58)=[16] ∧ headDomain (base+59)=[15] ∧
    headDomain (base+60)=[11] ∧ headDomain (base+61)=[7] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem early_actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+58) []).getD 0 0=16 ∧
    (rows.getD (base+59) []).getD 0 0=15 ∧
    (rows.getD (base+60) []).getD 0 0=11 ∧
    (rows.getD (base+61) []).getD 0 0=7 := by
  have domains := early_head_domains base hb
  have h58 := caps_head_domain width rows hc (base+58) (phase_lt base 58 hb (by decide))
  have h59 := caps_head_domain width rows hc (base+59) (phase_lt base 59 hb (by decide))
  have h60 := caps_head_domain width rows hc (base+60) (phase_lt base 60 hb (by decide))
  have h61 := caps_head_domain width rows hc (base+61) (phase_lt base 61 hb (by decide))
  rw [domains.1] at h58
  rw [domains.2.1] at h59
  rw [domains.2.2.1] at h60
  rw [domains.2.2.2] at h61
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h58,
    by simpa only [headDigit,List.mem_singleton] using h59,
    by simpa only [headDigit,List.mem_singleton] using h60,
    by simpa only [headDigit,List.mem_singleton] using h61⟩

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+61)=[7] ∧ headDomain (base+62)=[15] ∧
    headDomain (base+63)=[7] ∧ headDomain (base+64)=[15] ∧
    headDomain (base+65)=[5] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+61) []).getD 0 0=7 ∧
    (rows.getD (base+62) []).getD 0 0=15 ∧
    (rows.getD (base+63) []).getD 0 0=7 ∧
    (rows.getD (base+64) []).getD 0 0=15 ∧
    (rows.getD (base+65) []).getD 0 0=5 := by
  have domains := head_domains base hb
  have h61 := caps_head_domain width rows hc (base+61) (phase_lt base 61 hb (by decide))
  have h62 := caps_head_domain width rows hc (base+62) (phase_lt base 62 hb (by decide))
  have h63 := caps_head_domain width rows hc (base+63) (phase_lt base 63 hb (by decide))
  have h64 := caps_head_domain width rows hc (base+64) (phase_lt base 64 hb (by decide))
  have h65 := caps_head_domain width rows hc (base+65) (phase_lt base 65 hb (by decide))
  rw [domains.1] at h61
  rw [domains.2.1] at h62
  rw [domains.2.2.1] at h63
  rw [domains.2.2.2.1] at h64
  rw [domains.2.2.2.2] at h65
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h61,
    by simpa only [headDigit,List.mem_singleton] using h62,
    by simpa only [headDigit,List.mem_singleton] using h63,
    by simpa only [headDigit,List.mem_singleton] using h64,
    by simpa only [headDigit,List.mem_singleton] using h65⟩

private theorem selected_sixteen (w d a : Nat) (q : List Nat)
    (p : Terminal56SixProfile.FifthProfile w 16 d a q) :
    a=1 ∧ q=[8,9,7,8] := by
  have h : d=1 ∧ a=1 ∧ q=[8,9,7,8] := by simpa using p.2
  exact ⟨h.2.1,h.2.2⟩

/-- The original incoming52/source53/56 history and complete57/61/65 future
are retained. The nine new source-cut witnesses remain distinct. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u y : Fin 19) (t a b c d e f g h : Fin 2) : Prop where
  prior : ∃ i : Fin 3, ∃ k p : Fin 19, ∃ A B C : Fin 2,
    Terminal56SixTwelveSixteenSource.ActualProfile width rows base 1 i k p A B C
  future : Terminal57SixtyFive.Actual57Profile rows base 9
  width_seven : 7≤width
  uval : u.val=(rows.getD (base+56) []).getD 5 0
  yval : y.val=(rows.getD (base+57) []).getD 4 0
  tcut : t.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  ecut : e.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4
  fcut : f.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 4
  gcut : g.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4
  hcut : h.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 4
  q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,16,u.val]
  q57 : (rows.getD (base+57) []).take 5=[8,9,7,8,y.val]
  image56 : (step 56 [14,12,6,10,16,u.val] t.val).take 5=[8,9,7,8,y.val]
  q58 : (rows.getD (base+58) []).take 5=row58 y a
  q59 : (rows.getD (base+59) []).take 5=row59 y a b
  q60 : (rows.getD (base+60) []).take 5=row60 y a b c
  q61 : (rows.getD (base+61) []).take 4=row61 y a b c d
  q62 : (rows.getD (base+62) []).take 4=row62 y a b c d e
  q63 : (rows.getD (base+63) []).take 4=row63 y a b c d e f
  q64 : (rows.getD (base+64) []).take 4=row64 y a b c d e f g
  q65 : (rows.getD (base+65) []).take 3=row65 y a b c d e f g h
  link56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=
    (u.val+t.val)/10
  link57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=
    (y.val+a.val)/10
  link61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=
    ((row61 y a b c d).getD 3 0+e.val)/10
  link63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=
    ((row63 y a b c d e f).getD 3 0+g.val)/10
  link64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=
    ((row64 y a b c d e f g).getD 3 0+h.val)/10
  port : Port y.val a.val
    ((rows.getD (base+61) []).getD 2 0)
    ((rows.getD (base+61) []).getD 3 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
    ((rows.getD (base+65) []).getD 2 0)
  sixth_port : SixthPort u.val
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5)
    y.val a.val

theorem caps_phase56_six_sixteen_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    ∃ u y : Fin 19, ∃ t a b c d e f g h : Fin 2,
      ActualProfile width rows base u y t a b c d e f g h := by
  obtain ⟨i,k,p,A53,B53,C54,source⟩ :=
    Terminal56SixTwelveSixteenSource.caps_phase56_six_twelve_sixteen_source_profile
      width rows hc base hb h56 1 (by exact hvalue)
  obtain ⟨w,x,D56,E56,A57,B55,incoming,cover,xvalue⟩ := source.prior
  have xv : x.val=16 := incoming.original.xval.trans hvalue
  have oldSelection : Terminal56SixProfile.FifthProfile w.val 16 D56.val A57.val
      (Terminal56SixProfile.row57 w.val x E56) := by
    simpa only [xv] using incoming.original.selection
  obtain ⟨a57one,fixed57⟩ := selected_sixteen _ _ _ _ oldSelection
  have q57four : (rows.getD (base+57) []).take 4=[8,9,7,8] :=
    incoming.original.q57four.trans fixed57
  have cut57four : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=1 :=
    incoming.original.acut.symm.trans a57one
  have fourth57 : (rows.getD (base+57) []).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) q57four
  have second61 : (rows.getD (base+61) []).getD 1 0=6 :=
    (Terminal56SixProfile.future_values _ _ _ _ _ _ _
      incoming.original.future_selection).2.1
  have future0 := incoming.original.future_selection
  rw [fourth57,cut57four,second61] at future0
  have futureActual := future_projection _ _ _ _ future0
  obtain ⟨Y61,Z61,A61,B62,C63,D64,prior61⟩ :=
    incoming.original.future.later61.earlier61
  obtain ⟨Y65,Z65,A65,B66,C67,D68,prior65⟩ :=
    incoming.original.future.later61.later65
  have hw7 := source.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤7) hw7
  have q56five : (rows.getD (base+56) []).take 5=[14,12,6,10,16] := by
    simpa using source.q56
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  have len56 : (rows.getD (base+56) []).length=width := ports56.1
  let u0 := (rows.getD (base+56) []).getD 5 0
  have raw56 : (rows.getD (base+56) []).take 6=[14,12,6,10,16,u0] := by
    calc
      _ = (rows.getD (base+56) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by
          rw [len56]
          exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
      _ = [14,12,6,10,16,u0] := by rw [q56five]; rfl
  have ub : u0≤18 := ports56.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw56]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q56 : (rows.getD (base+56) []).take 6=[14,12,6,10,16,u.val] := raw56
  obtain ⟨t,tcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+57) []).take 5=
    (step 56 ((rows.getD (base+56) []).take 6) t.val).take 5 at out56
  rw [q56] at out56
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have len57 : (rows.getD (base+57) []).length=width := ports57.1
  let y0 := (rows.getD (base+57) []).getD 4 0
  have raw57 : (rows.getD (base+57) []).take 5=[8,9,7,8,y0] := by
    calc
      _ = (rows.getD (base+57) []).take 4 ++ [y0] :=
        take_succ_getD _ 4 (by
          rw [len57]
          exact Nat.lt_of_lt_of_le (by decide : 4<7) hw7)
      _ = [8,9,7,8,y0] := by rw [q57four]; rfl
  have yb : y0≤18 := ports57.2.2.1 y0
    (List.mem_of_mem_take (by rw [raw57]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,8,y.val] := raw57
  have image56 : (step 56 [14,12,6,10,16,u.val] t.val).take 5=[8,9,7,8,y.val] :=
    out56.symm.trans q57
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have q58 : (rows.getD (base+58) []).take 5=row58 y a := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
    rw [q57] at out57
    exact out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have q59 : (rows.getD (base+59) []).take 5=row59 y a b := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  have q60 : (rows.getD (base+60) []).take 5=row60 y a b c := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=row61 y a b c d := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
    rw [q60] at out60
    exact out60
  obtain ⟨e,ecut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 4 (by decide) hw4 4 (by decide)
  have q62 : (rows.getD (base+62) []).take 4=row62 y a b c d e := by
    change (rows.getD (base+62) []).take 4=
      (step 61 ((rows.getD (base+61) []).take 4) e.val).take 4 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨f,fcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 4 (by decide) hw4 4 (by decide)
  have q63 : (rows.getD (base+63) []).take 4=row63 y a b c d e f := by
    change (rows.getD (base+63) []).take 4=
      (step 62 ((rows.getD (base+62) []).take 4) f.val).take 4 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨g,gcut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 4 (by decide) hw4 4 (by decide)
  have q64 : (rows.getD (base+64) []).take 4=row64 y a b c d e f g := by
    change (rows.getD (base+64) []).take 4=
      (step 63 ((rows.getD (base+63) []).take 4) g.val).take 4 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨h,hcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 4 (by decide) hw4 3 (by decide)
  have q65 : (rows.getD (base+65) []).take 3=row65 y a b c d e f g h := by
    change (rows.getD (base+65) []).take 3=
      (step 64 ((rows.getD (base+64) []).take 4) h.val).take 3 at out64
    rw [q64] at out64
    exact out64
  have link56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=
      (u.val+t.val)/10 :=
    actual_cut width rows hc (base+56) (phase_lt base 56 hb (by decide))
      5 hw6 _ q56 t tcut
  have link57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=
      (y.val+a.val)/10 :=
    actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      4 hw5 _ q57 a acut
  have link61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 3 hw4 _ q61 e ecut
  have link63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 3 hw4 _ q63 g gcut
  have link64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 3 hw4 _ q64 h hcut
  have earlyHeads := early_actual_heads width rows hc base hb
  have lateHeads := actual_heads width rows hc base hb
  have gate57 : (y.val+a.val)/10=1 := link57.symm.trans cut57four
  have gate58 : (row58 y a).getD 0 0=16 :=
    (take_value _ _ 5 0 (by decide) q58).symm.trans earlyHeads.1
  have gate59 : (row59 y a b).getD 0 0=15 :=
    (take_value _ _ 5 0 (by decide) q59).symm.trans earlyHeads.2.1
  have gate60 : (row60 y a b c).getD 0 0=11 :=
    (take_value _ _ 5 0 (by decide) q60).symm.trans earlyHeads.2.2.1
  have gate61 : (row61 y a b c d).getD 0 0=7 :=
    (take_value _ _ 4 0 (by decide) q61).symm.trans earlyHeads.2.2.2
  have gate62 : (row62 y a b c d e).getD 0 0=15 :=
    (take_value _ _ 4 0 (by decide) q62).symm.trans lateHeads.2.1
  have gate63 : (row63 y a b c d e f).getD 0 0=7 :=
    (take_value _ _ 4 0 (by decide) q63).symm.trans lateHeads.2.2.1
  have gate64 : (row64 y a b c d e f g).getD 0 0=15 :=
    (take_value _ _ 4 0 (by decide) q64).symm.trans lateHeads.2.2.2.1
  have gate65 : (row65 y a b c d e f g h).getD 0 0=5 :=
    (take_value _ _ 3 0 (by decide) q65).symm.trans lateHeads.2.2.2.2
  have secondGate61 : (row61 y a b c d).getD 1 0=6 :=
    (take_value _ _ 4 1 (by decide) q61).symm.trans second61
  have value61third := take_value _ _ 4 2 (by decide) q61
  have value61fourth := take_value _ _ 4 3 (by decide) q61
  have value65second := take_value _ _ 3 1 (by decide) q65
  have value65third := take_value _ _ 3 2 (by decide) q65
  have futureGate : Future ((row61 y a b c d).getD 2 0)
      (((row61 y a b c d).getD 3 0+e.val)/10)
      ((row65 y a b c d e f g h).getD 1 0) := by
    simpa only [value61third,link61,value65second] using futureActual
  have oldCut63 : ((rows.getD (base+63) []).getD 2 0+
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3)/10=1 := by
    rw [take_value _ _ 3 2 (by decide) prior61.prefix63,←prior61.carry63_eq]
    exact prior61.cut63_link
  have oldCut64 : ((rows.getD (base+64) []).getD 2 0+
      highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3)/10=0 := by
    rw [take_value _ _ 3 2 (by decide) prior61.prefix64,←prior61.carry64_eq]
    exact prior61.cut64_link
  have gateCut63 :
      ((row63 y a b c d e f).getD 2 0+
        ((row63 y a b c d e f).getD 3 0+g.val)/10)/10=1 := by
    simpa only [take_value _ _ 4 2 (by decide) q63,link63] using oldCut63
  have gateCut64 :
      ((row64 y a b c d e f g).getD 2 0+
        ((row64 y a b c d e f g).getD 3 0+h.val)/10)/10=0 := by
    simpa only [take_value _ _ 4 2 (by decide) q64,link64] using oldCut64
  have thirdsActual : Terminal65Third.ThirdValues
      ((rows.getD (base+65) []).getD 1 0)
      ((rows.getD (base+65) []).getD 2 0) := by
    simpa only [prior65.second65_eq,prior65.third65_eq] using
      (Terminal65Third.selected_thirds _ _ _ _ _ _ prior65.selection)
  have thirdsGate : Terminal65Third.ThirdValues
      ((row65 y a b c d e f g h).getD 1 0)
      ((row65 y a b c d e f g h).getD 2 0) := by
    simpa only [value65second,value65third] using thirdsActual
  have noNineGate : (row65 y a b c d e f g h).getD 1 0=13 →
      (row65 y a b c d e f g h).getD 2 0≠9 := by
    intro hy hz
    exact Terminal65ThirteenNine.caps_phase65_thirteen_third_ne_nine
      width rows hc base hb (value65second.trans hy) (value65third.trans hz)
  have selected := certificate y a b c d e f g h
    gate57 gate58 gate59 gate60 gate61 secondGate61 gate62 gate63 gate64 gate65
    futureGate gateCut63 gateCut64 thirdsGate noNineGate
  have port : Port y.val a.val
      ((rows.getD (base+61) []).getD 2 0)
      ((rows.getD (base+61) []).getD 3 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      ((rows.getD (base+65) []).getD 1 0)
      ((rows.getD (base+65) []).getD 2 0) := by
    rw [value61third,value61fourth,link61,value65second,value65third]
    exact selected
  have yimage : (step 56 [14,12,6,10,16,u.val] t.val).getD 4 0=y.val :=
    take_value (step 56 [14,12,6,10,16,u.val] t.val) [8,9,7,8,y.val]
      5 4 (by decide) image56
  have inletPairs : Pairs
      ((step 56 [14,12,6,10,16,u.val] t.val).getD 4 0) a.val := by
    simpa only [yimage] using selected.1
  have inverse56 := source56_inverse u t a inletPairs
  have sixthPort : SixthPort u.val
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5)
      y.val a.val := by
    simpa only [yimage,link56] using inverse56
  exact ⟨u,y,t,a,b,c,d,e,f,g,h,{
    prior := ⟨i,k,p,A53,B53,C54,source⟩
    future := incoming.original.future
    width_seven := hw7
    uval := rfl
    yval := rfl
    tcut := tcut
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q56 := q56
    q57 := q57
    image56 := image56
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    link56 := link56
    link57 := link57
    link61 := link61
    link63 := link63
    link64 := link64
    port := port
    sixth_port := sixthPort }⟩

theorem caps_phase56_six_sixteen_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+56) []).getD 5 0∈[2,3,4,6,7,8,11,12,13,15,16,17] ∧
    (rows.getD (base+57) []).getD 4 0∈[9,10,11,13,14,15] := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_future_profile width rows hc base hb h56 hvalue
  have values := sixth_values _ _ _ _ p.sixth_port
  simpa only [p.uval,p.yval] using values

theorem caps_phase56_six_sixteen_correlated_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    Port ((rows.getD (base+57) []).getD 4 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)
      ((rows.getD (base+61) []).getD 2 0)
      ((rows.getD (base+61) []).getD 3 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      ((rows.getD (base+65) []).getD 1 0)
      ((rows.getD (base+65) []).getD 2 0) := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase56_six_sixteen_future_profile width rows hc base hb h56 hvalue
  simpa only [p.yval,p.acut] using p.port

#print axioms caps_phase56_six_sixteen_future_profile
#print axioms caps_phase56_six_sixteen_sixth_values
#print axioms caps_phase56_six_sixteen_correlated_future
end W20ScalarT240.Terminal57EightFifth
