import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra
import P196.W20ScalarT240.Terminal57FiveHighWidthSeven

namespace W20ScalarT240.Terminal55SevenSeventh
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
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
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem actual_cut5
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 6≤width)
    (p : List Nat) (hp : (rows.getD t []).take 6=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 6) :
    highCarryAt (rows.getD t []) (scalarCarry t) 5=(p.getD 5 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 5<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 5 =
        ((rows.getD t []).getD 5 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 6)/10 :=
      highCarryAt_eq _ _ 5 hi
    _ = (p.getD 5 0+e.val)/10 := by
      rw [take_value _ _ 6 5 (by decide) hp,←he]

private theorem actual_cut6
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 7≤width)
    (p : List Nat) (hp : (rows.getD t []).take 7=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 7) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=(p.getD 6 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 6<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 6 =
        ((rows.getD t []).getD 6 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 7)/10 :=
      highCarryAt_eq _ _ 6 hi
    _ = (p.getD 6 0+e.val)/10 := by
      rw [take_value _ _ 7 6 (by decide) hp,←he]

private theorem seed_values (m y v h : Nat)
    (p : Terminal55SevenSixth.SourceSeed m y v h) :
    (m=9 ∨ m=14) ∧ (y=11 ∨ y=13) ∧ (v=3 ∨ v=7) := by
  have hm : m=9 ∨ m=14 := by
    rcases p.1 with ⟨hm,_⟩ | ⟨hm,_⟩
    · exact Or.inl hm
    · exact Or.inr hm
  rcases p.2 with ⟨hy,hv⟩ | ⟨hy,hv⟩
  · exact ⟨hm,Or.inl hy,Or.inl hv⟩
  · exact ⟨hm,Or.inr hy,Or.inr hv⟩

/-- The actual55 and56 cut7 witnesses and actual57 cut6 witness are distinct.
The complete earlier incoming, width, and forward profiles remain intact. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e α β γ : Fin 2) : Prop where
  prior : Terminal57FiveHighWidthSeven.ActualProfile
    width rows base m y v z u A B a b e
  rval : r.val=(rows.getD (base+55) []).getD 6 0
  sval : s.val=(rows.getD (base+56) []).getD 6 0
  kval : k.val=(rows.getD (base+57) []).getD 5 0
  alpha_cut : α.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  beta_cut : β.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  gamma_cut : γ.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  q55 : (rows.getD (base+55) []).take 7=[7,6,7,m.val,y.val,z.val,r.val]
  q56 : (rows.getD (base+56) []).take 7=[14,12,15,9,v.val,u.val,s.val]
  q57 : (rows.getD (base+57) []).take 6=
    [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val]
  s_eq : s.val=seventh56 z.val r.val α.val
  k_eq : k.val=sixth57 u.val s.val β.val
  k_same_cut : k.val=(s.val+u.val/10)%10+(u.val+b.val)%10
  cut55_link : (r.val+α.val)/10=a.val
  cut56_link : (s.val+β.val)/10=b.val
  cut57_link : (k.val+γ.val)/10=e.val

theorem caps_phase57_five_incoming_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e α β γ : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e α β γ := by
  obtain ⟨m,y,v,z,u,A,B,a,b,e,widthp⟩ :=
    Terminal57FiveHighWidthSeven.caps_phase57_five_high_width_profile
      width rows hc base hb hfive hfourth
  let old := widthp.prior
  have hw7 : 7≤width := widthp.width_seven
  have choices := seed_values m.val y.val v.val A.val old.seed
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let r0 := (rows.getD (base+55) []).getD 6 0
  have q55raw : (rows.getD (base+55) []).take 7=[7,6,7,m.val,y.val,z.val,r0] := by
    calc
      _ = (rows.getD (base+55) []).take 6 ++ [r0] :=
        take_succ_getD _ 6 (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      _ = [7,6,7,m.val,y.val,z.val,r0] :=
        congrArg (fun q : List Nat => q ++ [r0]) old.q55
  have rb : r0≤18 := ports55.2.2.1 r0
    (List.mem_of_mem_take (by rw [q55raw]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q55 : (rows.getD (base+55) []).take 7=[7,6,7,m.val,y.val,z.val,r.val] := q55raw
  obtain ⟨α,alpha_cut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+56) []).take 7=
    (step 55 ((rows.getD (base+55) []).take 7) α.val).take 7 at out55
  rw [q55] at out55
  have last55 := (take_value _ _ 7 6 (by decide) out55).trans
    (source_seventh m.val y.val z.val r.val α.val choices.1 choices.2.1)
  let s : Fin 19 :=
    ⟨seventh56 z.val r.val α.val,Nat.lt_succ_of_le (seventh56_bound _ _ _)⟩
  have sval : s.val=(rows.getD (base+56) []).getD 6 0 := last55.symm
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  have q56 : (rows.getD (base+56) []).take 7=[14,12,15,9,v.val,u.val,s.val] := by
    calc
      _ = (rows.getD (base+56) []).take 6 ++ [(rows.getD (base+56) []).getD 6 0] :=
        take_succ_getD _ 6 (by rw [ports56.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      _ = (rows.getD (base+56) []).take 6 ++ [s.val] :=
        congrArg (fun t : Nat => (rows.getD (base+56) []).take 6 ++ [t]) sval.symm
      _ = [14,12,15,9,v.val,u.val,s.val] :=
        congrArg (fun q : List Nat => q ++ [s.val]) old.q56
  obtain ⟨β,beta_cut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+57) []).take 6=
    (step 56 ((rows.getD (base+56) []).take 7) β.val).take 6 at out56
  rw [q56] at out56
  have last56 := (take_value _ _ 6 5 (by decide) out56).trans
    (moving_seventh v.val u.val s.val β.val choices.2.2)
  let k : Fin 19 :=
    ⟨sixth57 u.val s.val β.val,Nat.lt_succ_of_le (sixth57_bound _ _ _)⟩
  have kval : k.val=(rows.getD (base+57) []).getD 5 0 := last56.symm
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have q57 : (rows.getD (base+57) []).take 6=
      [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [(rows.getD (base+57) []).getD 5 0] :=
        take_succ_getD _ 5 (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide) hw6)
      _ = (rows.getD (base+57) []).take 5 ++ [k.val] :=
        congrArg (fun t : Nat => (rows.getD (base+57) []).take 5 ++ [t]) kval.symm
      _ = [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val] :=
        congrArg (fun q : List Nat => q ++ [k.val]) old.q57
  have link55 := actual_cut6 width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) hw7 _ q55 α alpha_cut
  have first : (r.val+α.val)/10=a.val := link55.symm.trans old.acut.symm
  have link56 := actual_cut6 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw7 _ q56 β beta_cut
  have second : (s.val+β.val)/10=b.val := link56.symm.trans old.bcut.symm
  let γ : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6,
      Nat.lt_succ_of_le (ports57.2.2.2.2.1 6)⟩
  have gamma_cut : γ.val=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6 := rfl
  have link57 := actual_cut5 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw6 _ q57 γ gamma_cut
  have third : (k.val+γ.val)/10=e.val := link57.symm.trans old.ecut.symm
  have same_cut : k.val=(s.val+u.val/10)%10+(u.val+b.val)%10 := by
    change (s.val+u.val/10)%10+(u.val+(s.val+β.val)/10)%10=
      (s.val+u.val/10)%10+(u.val+b.val)%10
    rw [second]
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,{
    prior := widthp
    rval := rfl
    sval := sval
    kval := kval
    alpha_cut := alpha_cut
    beta_cut := beta_cut
    gamma_cut := gamma_cut
    q55 := q55
    q56 := q56
    q57 := q57
    s_eq := rfl
    k_eq := rfl
    k_same_cut := same_cut
    cut55_link := first
    cut56_link := second
    cut57_link := third }⟩

theorem caps_phase57_five_incoming_seventh_equations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    (rows.getD (base+56) []).getD 6 0=
      seventh56 ((rows.getD (base+55) []).getD 5 0)
        ((rows.getD (base+55) []).getD 6 0)
        (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7) ∧
    (rows.getD (base+57) []).getD 5 0=
      (((rows.getD (base+56) []).getD 6 0+
        (rows.getD (base+56) []).getD 5 0/10)%10+
      ((rows.getD (base+56) []).getD 5 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6)%10) ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=
      ((rows.getD (base+55) []).getD 6 0+
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7)/10 ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=
      ((rows.getD (base+56) []).getD 6 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)/10 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
      ((rows.getD (base+57) []).getD 5 0+
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)/10 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,α,β,γ,p⟩ :=
    caps_phase57_five_incoming_seventh_profile width rows hc base hb hfive hfourth
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [p.sval,p.prior.prior.zval,p.rval,p.alpha_cut] using p.s_eq
  · simpa only [p.kval,p.sval,p.prior.prior.uval,p.prior.prior.bcut] using p.k_same_cut
  · simpa only [p.prior.prior.acut,p.rval,p.alpha_cut] using p.cut55_link.symm
  · simpa only [p.prior.prior.bcut,p.sval,p.beta_cut] using p.cut56_link.symm
  · simpa only [p.prior.prior.ecut,p.kval,p.gamma_cut] using p.cut57_link.symm

#print axioms caps_phase57_five_incoming_seventh_profile
#print axioms caps_phase57_five_incoming_seventh_equations
end W20ScalarT240.Terminal55SevenSeventh
