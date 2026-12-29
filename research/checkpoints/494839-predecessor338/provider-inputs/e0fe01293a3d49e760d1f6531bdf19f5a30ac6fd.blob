import P196.W20ScalarT240.Terminal25TenElevenFourthAlgebra
import P196.W20ScalarT240.Terminal25TripleFutureActual
import P196.W20ScalarT240.Terminal29TripleFutureActual

namespace W20ScalarT240.Terminal25TenElevenFourth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤29) : base+t<240 := by omega

private theorem width_lt (width : Nat) (hw : 4≤width) : 3<width := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

structure ActualTransport (rows : List (List Nat)) (base v x : Nat)
    (a b c d h : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 4
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4
  hcut : h.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2
  q25 : (rows.getD (base+25) []).take 4=[8,12,v,x]
  q26 : (rows.getD (base+26) []).take 4=row26 v x a.val
  q27 : (rows.getD (base+27) []).take 4=row27 v x a.val b.val
  q28 : (rows.getD (base+28) []).take 4=row28 v x a.val b.val c.val
  q29 : (rows.getD (base+29) []).take 3=row29 v x a.val b.val c.val d.val
  inner25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 3=
    (x+a.val)/10
  entry : Terminal25TripleFuture.Entry v ((x+a.val)/10)
    ((row29 v x a.val b.val c.val d.val).getD 1 0) h.val
  relative : RelativeThird h.val ((row29 v x a.val b.val c.val d.val).getD 2 0)

theorem caps_phase25_fourth_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (v x : Nat) (hentry : (rows.getD (base+25) []).take 4=[8,12,v,x]) :
    ∃ a b c d h : Fin 2, ActualTransport rows base v x a b c d h := by
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) [])
      (scalarCarry (base+25)) 4 := aa
  have q26 : (rows.getD (base+26) []).take 4=row26 v x a.val := by
    change (rows.getD (base+26) []).take 4=
      (step 25 ((rows.getD (base+25) []).take 4) a.val).take 4 at e25
    simpa only [hentry,row26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) [])
      (scalarCarry (base+26)) 4 := ba
  have q27 : (rows.getD (base+27) []).take 4=row27 v x a.val b.val := by
    change (rows.getD (base+27) []).take 4=
      (step 26 ((rows.getD (base+26) []).take 4) b.val).take 4 at e26
    simpa only [q26,row27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) [])
      (scalarCarry (base+27)) 4 := ca
  have q28 : (rows.getD (base+28) []).take 4=row28 v x a.val b.val c.val := by
    change (rows.getD (base+28) []).take 4=
      (step 27 ((rows.getD (base+27) []).take 4) c.val).take 4 at e27
    simpa only [q27,row28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) [])
      (scalarCarry (base+28)) 4 := da
  have q29 : (rows.getD (base+29) []).take 3=row29 v x a.val b.val c.val d.val := by
    change (rows.getD (base+29) []).take 3=
      (step 28 ((rows.getD (base+28) []).take 4) d.val).take 3 at e28
    simpa only [q28,row29] using e28
  obtain ⟨h,hcut,relative29⟩ :=
    Terminal29TripleFuture.caps_phase29_third_relative_cover width rows hc base hb
  have value25third : (rows.getD (base+25) []).getD 2 0=v :=
    take_value _ _ 4 2 (by decide) hentry
  have value25fourth : (rows.getD (base+25) []).getD 3 0=x :=
    take_value _ _ 4 3 (by decide) hentry
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (phase_lt base 25 hb (by decide)))
  have inner25 := highCarryAt_eq (rows.getD (base+25) [])
    (scalarCarry (base+25)) 3 (by rw [ports25.1]; exact width_lt width hw)
  rw [value25fourth,←acut] at inner25
  have value29second : (rows.getD (base+29) []).getD 1 0=
      (row29 v x a.val b.val c.val d.val).getD 1 0 :=
    take_value _ _ 3 1 (by decide) q29
  have value29third : (rows.getD (base+29) []).getD 2 0=
      (row29 v x a.val b.val c.val d.val).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q29
  have entry := Terminal25TripleFuture.caps_phase25_third_cut29_profile
    width rows hc base hb
  rw [value25third,inner25,value29second,←hcut] at entry
  have relative : RelativeThird h.val
      ((row29 v x a.val b.val c.val d.val).getD 2 0) := by
    simpa only [RelativeThird,value29third] using relative29
  refine ⟨a,b,c,d,h,?_⟩
  exact {
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    hcut := hcut
    q25 := hentry
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    inner25 := inner25
    entry := entry
    relative := relative
  }

def ActualTenSmallProfile (rows : List (List Nat)) (base x : Nat) : Prop :=
  TenSmallProfile x
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4)
    (highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4)
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)
    ((rows.getD (base+26) []).take 4) ((rows.getD (base+27) []).take 4)
    ((rows.getD (base+28) []).take 4) ((rows.getD (base+29) []).take 3)

def ActualElevenProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ElevenProfile ((rows.getD (base+25) []).getD 3 0)
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4)
    (highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4)
    (highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4)
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)
    ((rows.getD (base+26) []).take 4) ((rows.getD (base+27) []).take 4)
    ((rows.getD (base+28) []).take 4) ((rows.getD (base+29) []).take 3)

theorem caps_phase25_ten_small_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (x : Fin 2) (hentry : (rows.getD (base+25) []).take 4=[8,12,10,x.val]) :
    ActualTenSmallProfile rows base x.val := by
  obtain ⟨a,b,c,d,h,p⟩ :=
    caps_phase25_fourth_transport width rows hc base hb hw 10 x.val hentry
  have result := ten_small_certificate x a b c d h p.entry p.relative
  unfold ActualTenSmallProfile
  simpa only [p.acut,p.ccut,p.hcut,p.q26,p.q27,p.q28,p.q29] using result

theorem caps_phase25_ten_zero_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 4=[8,12,10,0]) : False := by
  have p := caps_phase25_ten_small_fourth_profile width rows hc base hb hw 0 hentry
  have h01 : (0 : Nat)=1 := p.1
  cases h01

theorem caps_phase25_eleven_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,11]) :
    ActualElevenProfile rows base := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc _ (phase_lt base 25 hb (by decide)))
  let x := (rows.getD (base+25) []).getD 3 0
  have q25 : (rows.getD (base+25) []).take 4=[8,12,11,x] := by
    calc
      _ = (rows.getD (base+25) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [ports25.1]; exact width_lt width hw)
      _ = [8,12,11,x] := congrArg (fun q : List Nat => q ++ [x]) hentry
  have xb : x≤18 := ports25.2.2.1 x (List.mem_of_mem_take (by rw [q25]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have xval : X.val=(rows.getD (base+25) []).getD 3 0 := rfl
  obtain ⟨a,b,c,d,h,p⟩ :=
    caps_phase25_fourth_transport width rows hc base hb hw 11 X.val q25
  have result := eleven_certificate X a b c d h p.entry p.relative
  unfold ActualElevenProfile
  simpa only [xval,p.acut,p.ccut,p.dcut,p.hcut,p.q26,p.q27,p.q28,p.q29] using result

theorem caps_phase25_eleven_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,11]) :
    ((rows.getD (base+25) []).getD 3 0=2 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1) ∨
    ((rows.getD (base+25) []).getD 3 0=7 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=0) := by
  have p := caps_phase25_eleven_fourth_profile width rows hc base hb hw hentry
  rcases p.1 with p | p
  · exact Or.inl ⟨p.1,p.2.1⟩
  · exact Or.inr ⟨p.1,p.2.1⟩

theorem caps_phase25_eleven_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,11]) :
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=1 ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=0 ∧
    (rows.getD (base+27) []).take 4=[14,13,8,9] ∧
    (rows.getD (base+28) []).take 4=[9,7,18,9] ∧
    (rows.getD (base+29) []).take 3=[17,16,8] := by
  exact (caps_phase25_eleven_fourth_profile width rows hc base hb hw hentry).2

#print axioms caps_phase25_fourth_transport
#print axioms caps_phase25_ten_small_fourth_profile
#print axioms caps_phase25_ten_zero_fourth_excluded
#print axioms caps_phase25_eleven_fourth_profile
#print axioms caps_phase25_eleven_fourth_cover
#print axioms caps_phase25_eleven_future
end W20ScalarT240.Terminal25TenElevenFourth
