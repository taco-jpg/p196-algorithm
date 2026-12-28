import P196.W20ScalarT240.Terminal17ElevenEightSelectedActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal17ElevenWidthNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal17ElevenEightSelected
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤20) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem terminal_ports (rows : List (List Nat))
    (hc : capsB 8 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 7 0=scalar t ∧
    highCarryAt (rows.getD t []) (scalarCarry t) 8=scalarCarry t ∧
    highCarryAt (rows.getD t []) (scalarCarry t) 7=(scalar t+scalarCarry t)/10 := by
  have ports := edge_ports 8 t _ _ (actual_edge 8 rows hc t ht)
  have value := caps_scalar_tail 8 rows hc t ht
  change (rows.getD t []).getD 7 0=scalar t at value
  have last := highCarryAt_length (rows.getD t []) (scalarCarry t)
  rw [ports.1] at last
  have prior := highCarryAt_eq (rows.getD t []) (scalarCarry t) 7
    (by rw [ports.1]; decide)
  rw [value,last] at prior
  exact ⟨value,last,prior⟩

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

private theorem selected_not_seven (z a u : Nat) (p : EightSevenths z a u)
    (hz : z=7) : False := by
  unfold EightSevenths at p
  omega

private theorem selected_thirteen (z a u : Nat) (p : EightSevenths z a u)
    (hz : z=13) : a=0 := by
  unfold EightSevenths at p
  omega

private theorem selected_ten (z a u : Nat) (p : EightSevenths z a u)
    (hz : z=10) : a=1 ∧ u=10 := by
  unfold EightSevenths at p
  omega

private theorem last19 :
    (step 19 [6,7,14,11,6,12,10,4] 0).getD 7 0=9 := by
  decide

private theorem eight_of_not_nine (width : Nat)
    (lower : 8≤width) (upper : ¬9≤width) : width=8 := by omega

theorem caps_low11_high13_eleven_width_eight_excluded
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : False := by
  obtain ⟨z,u,v,a,b,c,d,x,e,p⟩ :=
    caps_low11_high13_eleven_eight_selected_profile
      8 rows hc base hb k11 hentry h13one hv
  have end16 := terminal_ports rows hc (base+16) (phase_lt base 16 hb (by decide))
  have xv : x.val=scalar (base+16) := p.from16.xval.trans end16.1
  have ev : e.val=scalarCarry (base+16) := p.from16.ecut.trans end16.2.1
  have image : z.val=(x.val+1)%10+4+(x.val+e.val)/10 :=
    p.late.zval.trans p.from16.image
  rcases hb with rfl | rfl | rfl
  · change x.val=2 at xv
    change e.val=0 at ev
    rw [xv,ev] at image
    have z7 : z.val=7 := image
    exact selected_not_seven z.val a.val u.val p.selected z7
  · change x.val=8 at xv
    change e.val=0 at ev
    rw [xv,ev] at image
    have z13 : z.val=13 := image
    have azero := selected_thirteen z.val a.val u.val p.selected z13
    have end17 := terminal_ports rows hc 97 (by decide)
    have aone : a.val=1 := p.late.acut.trans end17.2.2
    exact (by decide : (0 : Nat)≠1) (azero.symm.trans aone)
  · change x.val=14 at xv
    change e.val=1 at ev
    rw [xv,ev] at image
    have z10 : z.val=10 := image
    have u10 := (selected_ten z.val a.val u.val p.selected z10).2
    have q19seven := p.late.q19fixed
    rw [u10] at q19seven
    change (rows.getD 179 []).take 7=[6,7,14,11,6,12,10] at q19seven
    have end19 := terminal_ports rows hc 179 (by decide)
    have ports19 := edge_ports 8 179 _ _ (actual_edge 8 rows hc 179 (by decide))
    have q19eight : (rows.getD 179 []).take 8=[6,7,14,11,6,12,10,4] := by
      have q := take_succ_getD (rows.getD 179 []) 7 (by rw [ports19.1]; decide)
      rw [q19seven,end19.1] at q
      exact q
    obtain ⟨s,sraw,t19⟩ := caps_forward_prefix 8 rows hc 160 (Or.inr (Or.inr rfl))
      19 (by decide) 8 (by decide) (by decide) 8 (by decide)
    have scut : s.val=highCarryAt (rows.getD 179 []) (scalarCarry 179) 8 := sraw
    have szero : s.val=0 := scut.trans end19.2.1
    change (rows.getD 180 []).take 8=
      (step 19 ((rows.getD 179 []).take 8) s.val).take 8 at t19
    rw [q19eight,szero] at t19
    have value20 : (rows.getD 180 []).getD 7 0=
        (step 19 [6,7,14,11,6,12,10,4] 0).getD 7 0 := by
      have q := congrArg (fun q : List Nat => q.getD 7 0) t19
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show 7<8 from by decide,↓reduceIte] using q
    have end20 := terminal_ports rows hc 180 (by decide)
    have bad : (8 : Nat)=9 := end20.1.symm.trans (value20.trans last19)
    exact (by decide : (8 : Nat)≠9) bad

theorem caps_low11_high13_eleven_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : 9≤width := by
  have hw8 := Terminal17ElevenWidth.caps_low11_high13_eleven_width_eight
    width rows hc base hb k11 hentry h13one hv
  by_cases hw9 : 9≤width
  · exact hw9
  · have eq8 := eight_of_not_nine width hw8 hw9
    subst width
    exact False.elim (caps_low11_high13_eleven_width_eight_excluded
      rows hc base hb k11 hentry h13one hv)

#print axioms caps_low11_high13_eleven_width_eight_excluded
#print axioms caps_low11_high13_eleven_width_nine
end W20ScalarT240.Terminal17ElevenWidthNine
