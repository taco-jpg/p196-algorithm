import P196.W20ScalarT240.Terminal55SevenSixthActual

namespace W20ScalarT240.Terminal57FiveHighWidthSeven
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

private theorem physical_sixth (rows : List (List Nat))
    (hc : capsB 6 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 5 0=scalar t := by
  simpa only [tailDigit] using caps_scalar_tail 6 rows hc t ht

private theorem physical_cut6 (rows : List (List Nat))
    (hc : capsB 6 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=scalarCarry t := by
  have ports := edge_ports 6 t _ _ (actual_edge 6 rows hc t ht)
  simpa only [ports.1] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_cut5 (rows : List (List Nat))
    (hc : capsB 6 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 5=
      (scalar t+scalarCarry t)/10 := by
  have ports := edge_ports 6 t _ _ (actual_edge 6 rows hc t ht)
  have hi : 5<(rows.getD t []).length := by
    rw [ports.1]
    decide
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 5 =
        ((rows.getD t []).getD 5 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 6)/10 :=
      highCarryAt_eq _ _ 5 hi
    _ = (scalar t+scalarCarry t)/10 := by
      rw [physical_sixth rows hc t ht,physical_cut6 rows hc t ht]

/-- At width6 the actual phase59 suffix inlet is its physical cut6 exit.
Only this genuine depth6 row is forwarded to the actual phase60 tail. -/
private theorem physical_last59
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : List Nat) (hp : (rows.getD (base+59) []).take 5=p) :
    ((step 59 (p ++ [scalar (base+59)]) (scalarCarry (base+59))).take 6).getD 5 0=
      scalar (base+60) := by
  have ht59 := phase_lt base 59 hb (by decide)
  have ht60 := phase_lt base 60 hb (by decide)
  have ports := edge_ports 6 (base+59) _ _ (actual_edge 6 rows hc _ ht59)
  have q59 : (rows.getD (base+59) []).take 6=p ++ [scalar (base+59)] := by
    calc
      _ = (rows.getD (base+59) []).take 5 ++
          [(rows.getD (base+59) []).getD 5 0] :=
        take_succ_getD _ 5 (by rw [ports.1]; decide)
      _ = p ++ [scalar (base+59)] := by
        rw [hp,physical_sixth rows hc _ ht59]
  obtain ⟨d,dcut,out59⟩ := actual_forward 6 rows hc base hb
    59 (by decide) 6 (by decide) (by decide) 6 (by decide)
  have terminal : d.val=scalarCarry (base+59) :=
    dcut.trans (physical_cut6 rows hc _ ht59)
  change (rows.getD (base+60) []).take 6=
    (step 59 ((rows.getD (base+59) []).take 6) d.val).take 6 at out59
  rw [q59,terminal] at out59
  exact (take_value _ _ 6 5 (by decide) out59).symm.trans
    (physical_sixth rows hc _ ht60)

/-- These new phase59 literals are selected by physical width6 data. -/
private theorem zero_thirteen_row59 (w x : Fin 19) (e f : Fin 2)
    (hw : w.val=13) (hx : x.val=8) (he : e.val=1) (hf : f.val=0) :
    Terminal57FiveHighFifth.row59 w.val x e f=[15,16,11,8,15] := by
  simpa only [Terminal57FiveHighFifth.row59,Terminal57FiveHighFifth.row58,
    hw,hx,he,hf] using
    (show (step 58 ((step 57 [8,9,5,13,8] 1).take 5) 0).take 5=
      [15,16,11,8,15] from rfl)

private theorem zero_seventeen_row59 (w x : Fin 19) (e f : Fin 2)
    (hw : w.val=17) (hx : x.val=12) (he : e.val=1) (hf : f.val=0) :
    Terminal57FiveHighFifth.row59 w.val x e f=[15,16,11,8,12] := by
  simpa only [Terminal57FiveHighFifth.row59,Terminal57FiveHighFifth.row58,
    hw,hx,he,hf] using
    (show (step 58 ((step 57 [8,9,5,17,12] 1).take 5) 0).take 5=
      [15,16,11,8,12] from rfl)

private theorem eighty_thirteen_row59 (w x : Fin 19) (e f : Fin 2)
    (hw : w.val=13) (hx : x.val=5) (he : e.val=0) (hf : f.val=0) :
    Terminal57FiveHighFifth.row59 w.val x e f=[15,16,11,8,8] := by
  simpa only [Terminal57FiveHighFifth.row59,Terminal57FiveHighFifth.row58,
    hw,hx,he,hf] using
    (show (step 58 ((step 57 [8,9,5,13,5] 0).take 5) 0).take 5=
      [15,16,11,8,8] from rfl)

private theorem seventeen_low_exit (v u e : Nat)
    (p : Terminal55SevenSixth.IncomingBounds v u e)
    (hv : v=7) (hu : u=2) (he : e=0) : False := by
  rcases p with ⟨h3,_⟩ | ⟨_h7,bounds⟩
  · omega
  · have forced := bounds.2 (Or.inl hu)
    omega

private theorem profile_zero
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (m y v z u : Fin 19) (A B a b e : Fin 2)
    (p : Terminal55SevenSixth.ActualProfile rows 0 m y v z u A B a b e) :
    False := by
  have u14 : u.val=14 := p.uval.trans (physical_sixth rows hc 56 (by decide))
  have b1 : b.val=1 := p.bcut.trans (physical_cut6 rows hc 56 (by decide))
  have e1 : e.val=1 := p.ecut.trans (physical_cut5 rows hc 57 (by decide))
  obtain ⟨w,x,r,f,g,h,future⟩ := p.forward
  have f0 : f.val=0 := future.bcut.trans (physical_cut5 rows hc 58 (by decide))
  rcases p.seed.2 with ⟨_hy,hv⟩ | ⟨_hy,hv⟩
  · have w13 : w.val=13 := by
      simpa only [hv] using future.wval.trans p.fourth_val
    have x8 : x.val=8 := by
      simpa only [Terminal55SevenSixth.fifth57,hv,u14,b1] using
        future.xval.trans p.fifth_val
    have q59 := future.q59raw.trans (zero_thirteen_row59 w x e f w13 x8 e1 f0)
    have boundary := physical_last59 rows hc 0 (Or.inl rfl) _ q59
    change (9 : Nat)=8 at boundary
    exact (by decide : (9 : Nat)≠8) boundary
  · have w17 : w.val=17 := by
      simpa only [hv] using future.wval.trans p.fourth_val
    have x12 : x.val=12 := by
      simpa only [Terminal55SevenSixth.fifth57,hv,u14,b1] using
        future.xval.trans p.fifth_val
    have q59 := future.q59raw.trans (zero_seventeen_row59 w x e f w17 x12 e1 f0)
    have boundary := physical_last59 rows hc 0 (Or.inl rfl) _ q59
    change (9 : Nat)=8 at boundary
    exact (by decide : (9 : Nat)≠8) boundary

private theorem profile_eighty
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (m y v z u : Fin 19) (A B a b e : Fin 2)
    (p : Terminal55SevenSixth.ActualProfile rows 80 m y v z u A B a b e) :
    False := by
  have u2 : u.val=2 := p.uval.trans (physical_sixth rows hc 136 (by decide))
  have b0 : b.val=0 := p.bcut.trans (physical_cut6 rows hc 136 (by decide))
  have e0 : e.val=0 := p.ecut.trans (physical_cut5 rows hc 137 (by decide))
  rcases p.seed.2 with ⟨_hy,hv⟩ | ⟨_hy,hv⟩
  · obtain ⟨w,x,r,f,g,h,future⟩ := p.forward
    have f0 : f.val=0 := future.bcut.trans (physical_cut5 rows hc 138 (by decide))
    have w13 : w.val=13 := by
      simpa only [hv] using future.wval.trans p.fourth_val
    have x5 : x.val=5 := by
      simpa only [Terminal55SevenSixth.fifth57,hv,u2,b0] using
        future.xval.trans p.fifth_val
    have q59 := future.q59raw.trans (eighty_thirteen_row59 w x e f w13 x5 e0 f0)
    have boundary := physical_last59 rows hc 80 (Or.inr (Or.inl rfl)) _ q59
    change (13 : Nat)=14 at boundary
    exact (by decide : (13 : Nat)≠14) boundary
  · exact seventeen_low_exit v.val u.val e.val p.bounds hv u2 e0

private theorem profile_one_sixty
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (m y v z u : Fin 19) (A B a b e : Fin 2)
    (p : Terminal55SevenSixth.ActualProfile rows 160 m y v z u A B a b e) :
    False := by
  have z4 : z.val=4 := p.zval.trans (physical_sixth rows hc 215 (by decide))
  have a0 : a.val=0 := p.acut.trans (physical_cut6 rows hc 215 (by decide))
  have u8 : u.val=8 := p.uval.trans (physical_sixth rows hc 216 (by decide))
  have u9 : u.val=9 := by
    simpa only [Terminal55SevenSixth.sixth56,z4,a0] using p.u_eq
  exact (by decide : (8 : Nat)≠9) (u8.symm.trans u9)

/-- All six physical base/source alternatives are excluded at width6.
The source57 fourth is thirteen or seventeen and every used suffix inlet is
the one attached to the same actual row. -/
theorem caps_phase57_five_high_width_six_excluded
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) : False := by
  obtain ⟨m,y,v,z,u,A,B,a,b,e,p⟩ :=
    Terminal55SevenSixth.caps_phase57_five_incoming_sixth_profile
      6 rows hc base hb hfive hfourth
  rcases hb with rfl | rfl | rfl
  · exact profile_zero rows hc m y v z u A B a b e p
  · exact profile_eighty rows hc m y v z u A B a b e p
  · exact profile_one_sixty rows hc m y v z u A B a b e p

theorem caps_phase57_five_high_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) : 7≤width := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  by_cases h6 : width=6
  · subst width
    exact False.elim
      (caps_phase57_five_high_width_six_excluded rows hc base hb hfive hfourth)
  · omega

/-- The complete incoming and accepted forward witnesses are retained,
together with the physical width conclusion needed for a deeper column. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u : Fin 19) (A B a b e : Fin 2) : Prop where
  prior : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e
  width_seven : 7≤width

theorem caps_phase57_five_high_width_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u : Fin 19, ∃ A B a b e : Fin 2,
      ActualProfile width rows base m y v z u A B a b e := by
  obtain ⟨m,y,v,z,u,A,B,a,b,e,p⟩ :=
    Terminal55SevenSixth.caps_phase57_five_incoming_sixth_profile
      width rows hc base hb hfive hfourth
  exact ⟨m,y,v,z,u,A,B,a,b,e,{
    prior := p
    width_seven := caps_phase57_five_high_width_seven width rows hc base hb hfive hfourth }⟩

#print axioms caps_phase57_five_high_width_six_excluded
#print axioms caps_phase57_five_high_width_seven
#print axioms caps_phase57_five_high_width_profile
end W20ScalarT240.Terminal57FiveHighWidthSeven
