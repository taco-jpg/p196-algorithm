import P196.W20ScalarT240.Terminal57SixteenFutureFifthAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightNineFifthActual

namespace W20ScalarT240.Terminal57SixteenFutureFifth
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d e f g : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  bcut : b.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  ccut : c.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  dcut : d.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  ecut : e.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  fcut : f.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  gcut : g.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  q58 : (rows.getD (base+58) []).take 7=row58 4
  q59 : (rows.getD (base+59) []).take 7=row59 4 a
  q60 : (rows.getD (base+60) []).take 7=row60 4 a b
  q61 : (rows.getD (base+61) []).take 6=row61 4 a b c
  q62 : (rows.getD (base+62) []).take 6=row62 4 a b c d
  q63 : (rows.getD (base+63) []).take 6=row63 4 a b c d e
  q64 : (rows.getD (base+64) []).take 6=row64 4 a b c d e f
  q65 : (rows.getD (base+65) []).take 5=row65 4 a b c d e f g
  selected : Gate 4 a b c d e f g

theorem caps_seed_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hsource : (rows.getD (base+57) []).take 7=seed 4)
    (hport : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1) :
    ∃ a b c d e f g : Fin 2, ActualProfile rows base a b c d e f g := by
  have ep := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have hlen : ((rows.getD (base+57) []).take 7).length=7 :=
    (congrArg List.length hsource).trans (by decide : (seed 4).length=7)
  have hw : 7≤width := by
    rw [List.length_take,ep.1] at hlen
    omega
  have hw6 : 6≤width := Nat.le_trans (by decide) hw
  obtain ⟨a0,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw 7 (by decide)
  have ha0 : a0.val=(inlet 4).val := acut.trans hport
  have q58 : (rows.getD (base+58) []).take 7=row58 4 := by
    change (rows.getD (base+58) []).take 7=(step 57 ((rows.getD (base+57) []).take 7) a0.val).take 7 at out57
    rw [hsource,ha0] at out57
    exact out57
  obtain ⟨a,acut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw 7 (by decide)
  have q59 : (rows.getD (base+59) []).take 7=row59 4 a := by
    change (rows.getD (base+59) []).take 7=(step 58 ((rows.getD (base+58) []).take 7) a.val).take 7 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨b,bcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw 7 (by decide)
  have q60 : (rows.getD (base+60) []).take 7=row60 4 a b := by
    change (rows.getD (base+60) []).take 7=(step 59 ((rows.getD (base+59) []).take 7) b.val).take 7 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨c,ccut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw 6 (by decide)
  have q61 : (rows.getD (base+61) []).take 6=row61 4 a b c := by
    change (rows.getD (base+61) []).take 6=(step 60 ((rows.getD (base+60) []).take 7) c.val).take 6 at out60
    rw [q60] at out60
    exact out60
  obtain ⟨d,dcut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  have q62 : (rows.getD (base+62) []).take 6=row62 4 a b c d := by
    change (rows.getD (base+62) []).take 6=(step 61 ((rows.getD (base+61) []).take 6) d.val).take 6 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨e,ecut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  have q63 : (rows.getD (base+63) []).take 6=row63 4 a b c d e := by
    change (rows.getD (base+63) []).take 6=(step 62 ((rows.getD (base+62) []).take 6) e.val).take 6 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨f,fcut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have q64 : (rows.getD (base+64) []).take 6=row64 4 a b c d e f := by
    change (rows.getD (base+64) []).take 6=(step 63 ((rows.getD (base+63) []).take 6) f.val).take 6 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨g,gcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  have q65 : (rows.getD (base+65) []).take 5=row65 4 a b c d e f g := by
    change (rows.getD (base+65) []).take 5=(step 64 ((rows.getD (base+64) []).take 6) g.val).take 5 at out64
    rw [q64] at out64
    exact out64
  exact ⟨a,b,c,d,e,f,g,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    selected := certificate a b c d e f g }⟩

theorem caps_seed_fourth_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hsource : (rows.getD (base+57) []).take 7=seed 4)
    (hport : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1)
    (hnine : (rows.getD (base+65) []).getD 3 0=9) : False := by
  obtain ⟨a,b,c,d,e,f,g,p⟩ := caps_seed_trace width rows hc base hb hsource hport
  have same : (row65 4 a b c d e f g).getD 3 0=9 :=
    (take_value _ _ 5 3 (by decide) p.q65).symm.trans hnine
  have nine := p.selected.2.2 same
  have cropped : (rows.getD (base+65) []).take 4=(row65 4 a b c d e f g).take 4 := by
    have q := congrArg (List.take 4) p.q65
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)] using q
  have hentry : (rows.getD (base+65) []).take 4=[5,13,8,9] := cropped.trans nine.1
  have lower := Terminal65ThirteenEightNineFifth.caps_phase65_thirteen_eight_nine_fifth_ge_sixteen
    width rows hc base hb hentry
  have upper : (rows.getD (base+65) []).getD 4 0∈[12,13,14] := by
    rw [take_value _ _ 5 4 (by decide) p.q65]
    exact nine.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at upper
  omega

theorem caps_seed_fourth_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hsource : (rows.getD (base+57) []).take 7=seed 4)
    (hport : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1) :
    (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
  obtain ⟨a,b,c,d,e,f,g,p⟩ := caps_seed_trace width rows hc base hb hsource hport
  have cropped : (rows.getD (base+65) []).take 3=(row65 4 a b c d e f g).take 3 := by
    have q := congrArg (List.take 3) p.q65
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)] using q
  have hentry : (rows.getD (base+65) []).take 3=[5,13,8] := cropped.trans p.selected.1
  have values : (rows.getD (base+65) []).getD 3 0∈[8,9,10] := by
    rw [take_value _ _ 5 3 (by decide) p.q65]
    exact p.selected.2.1
  have ports := Terminal65ThirteenNext.caps_phase65_thirteen_eight_ports
    width rows hc base hb hentry
  have hnine : (rows.getD (base+65) []).getD 3 0≠9 :=
    caps_seed_fourth_nine_excluded width rows hc base hb hsource hport
  have chosen : (rows.getD (base+65) []).getD 3 0=10 ∧
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
    rcases ports.1 with other | ten
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at values
      rcases other.1 with nine | fourteen
      · exact False.elim (hnine nine)
      · omega
    · exact ten
  have hw : 5≤width := caps_width_five width rows hc
  have eports := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have hi : 3<(rows.getD (base+65) []).length := by rw [eports.1]; omega
  constructor
  · rw [take_succ_getD _ 3 hi,hentry,chosen.1]
    rfl
  · exact chosen.2

#print axioms caps_seed_trace
#print axioms caps_seed_fourth_nine_excluded
#print axioms caps_seed_fourth_ten
end W20ScalarT240.Terminal57SixteenFutureFifth
