import P196.W20ScalarT240.Terminal61FourteenEightSixtyFiveAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoFutureActual
import P196.W20ScalarT240.Terminal65ThirteenEightNineFifthActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual

namespace W20ScalarT240.Terminal61FourteenEightSixtyFive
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

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2) : Prop where
  prior : Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k
  source_fourteen : w.val=14
  source_eight : x.val=8
  a_zero : a.val=0
  c_one : c.val=1
  k_zero : k.val=0
  uval : u.val=(rows.getD (base+64) []).getD 5 0
  Dcut : D.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  cut64 : d.val=(u.val+D.val)/10
  q64 : (rows.getD (base+64) []).take 6=[15,9,3,14,14,u.val]
  q65 : (rows.getD (base+65) []).take 5=row65wide c u D
  q65four : (rows.getD (base+65) []).take 4=[5,13,8,10]
  fifth65 : (rows.getD (base+65) []).getD 4 0=
    (u.val+1)%10+4+d.val
  selected64 : SixthPorts u.val D.val
  later : ∃ v : Fin 19, ∃ A B C E : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base v A B C E

theorem profile_fourteen_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2)
    (prior : Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k)
    (hw : w.val=14) (hx : x.val=8) :
    ∃ u : Fin 19, ∃ D : Fin 2, ActualProfile width rows base w x a b c d k u D := by
  have ew : w=(14 : Fin 19) := Fin.ext hw
  have ex : x=(8 : Fin 19) := Fin.ext hx
  have literal := Terminal56SixSixteenSixteenTwoFuture.eight_rows a b c d
  have q65initial : (rows.getD (base+65) []).take 4=[5,13,8,9+2*a.val+c.val] := by
    simpa only [ew,ex,literal.2.2.2] using prior.q65
  have third65 : (rows.getD (base+65) []).getD 2 0=8 :=
    take_value _ _ 4 2 (by decide) q65initial
  have fourth65 : (rows.getD (base+65) []).getD 3 0=9+2*a.val+c.val :=
    take_value _ _ 4 3 (by decide) q65initial
  have port65 : Terminal65ThirteenFourthPorts.Port 8 (9+2*a.val+c.val) k.val := by
    simpa only [third65,fourth65,←prior.kcut] using prior.later65.port
  obtain ⟨azero,ports65⟩ := Terminal56SixSixteenSixteenTwoFuture.eight_ports
    a.val c.val k.val (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt) port65
  have q64five : (rows.getD (base+64) []).take 5=[15,9,3,14,13+c.val] := by
    simpa only [ew,ex,literal.2.2.1,azero,Nat.mul_zero,Nat.add_zero] using prior.q64
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) prior.width_seven
  have edge64 := actual_edge width rows hc (base+64) (phase_lt base 64 hb (by decide))
  have boundary64 := edge_ports width (base+64) _ _ edge64
  let u0 := (rows.getD (base+64) []).getD 5 0
  have raw64 : (rows.getD (base+64) []).take 6=[15,9,3,14,13+c.val,u0] := by
    calc
      _ = (rows.getD (base+64) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by
          rw [boundary64.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = [15,9,3,14,13+c.val,u0] := by rw [q64five]; rfl
  have ub : u0≤18 := boundary64.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw64]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q64wide : (rows.getD (base+64) []).take 6=[15,9,3,14,13+c.val,u.val] := raw64
  obtain ⟨D,Dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  have q65wide : (rows.getD (base+65) []).take 5=row65wide c u D := by
    change (rows.getD (base+65) []).take 5=
      (step 64 ((rows.getD (base+64) []).take 6) D.val).take 5 at out64
    simpa only [q64wide,row65wide] using out64
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64wide D Dcut
  have cut64 : d.val=(u.val+D.val)/10 := prior.dcut.trans rec64
  have value65 : (rows.getD (base+65) []).getD 4 0=(row65wide c u D).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q65wide
  have upper65 : (rows.getD (base+65) []).getD 4 0≤14 := by
    rw [value65]
    exact fifth_upper c u D
  have cnonzero : c.val≠0 := by
    intro czero
    have q65nine : (rows.getD (base+65) []).take 4=[5,13,8,9] := by
      simpa only [azero,czero,Nat.mul_zero,Nat.add_zero] using q65initial
    have lower := Terminal65ThirteenEightNineFifth.caps_phase65_thirteen_eight_nine_fifth_ge_sixteen
      width rows hc base hb q65nine
    omega
  have cone : c.val=1 := by
    have bound : c.val≤1 := Nat.le_of_lt_succ c.isLt
    omega
  have kzero : k.val=0 := by
    rcases ports65 with zero | one
    · exact False.elim (cnonzero zero.1)
    · exact one.2
  have q64 : (rows.getD (base+64) []).take 6=[15,9,3,14,14,u.val] := by
    simpa only [cone] using q64wide
  have q65four : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    simpa only [azero,cone,Nat.mul_zero,Nat.add_zero] using q65initial
  have image := value65.trans (fifth_image c u D)
  have fifthValue : (rows.getD (base+65) []).getD 4 0=
      (u.val+1)%10+4+d.val := by omega
  have fifthQuotient : (rows.getD (base+65) []).getD 4 0=
      (u.val+1)%10+4+(u.val+D.val)/10 := by omega
  obtain ⟨v,A,B,C,E,later⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb q65four
  have selected65 : (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8,9] := by
    simpa only [later.wval] using later.selected
  have bounds65 : (rows.getD (base+65) []).getD 4 0≤9 ∧
      (rows.getD (base+65) []).getD 4 0≠5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected65
    omega
  have selected64 : SixthPorts u.val D.val :=
    sixth_ports u.val D.val (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ D.isLt)
      (by simpa only [fifthQuotient] using bounds65.1)
      (by simpa only [fifthQuotient] using bounds65.2)
  exact ⟨u,D,{
    prior := prior
    source_fourteen := hw
    source_eight := hx
    a_zero := azero
    c_one := cone
    k_zero := kzero
    uval := rfl
    Dcut := Dcut
    cut64 := cut64
    q64 := q64
    q65 := q65wide
    q65four := q65four
    fifth65 := fifthValue
    selected64 := selected64
    later := ⟨v,A,B,C,E,later⟩ }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k : Fin 19)
    (a b c A B C D E F G H : Fin 2),
    Terminal56SixSixteenSixteenTwoFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H
  future : ∃ w z : Fin 19, ∃ a b c d k : Fin 2, ∃ u : Fin 19, ∃ D : Fin 2,
    ActualProfile width rows base w z a b c d k u D

theorem caps_phase56_six_sixteen_sixteen_two_sixty_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    OriginalProfile width rows base := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,prior⟩ :=
    Terminal56SixSixteenSixteenTwoFuture.caps_phase56_six_sixteen_sixteen_two_future_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,z,a61,b62,c63,d64,k65,high,hw,hz,_,_⟩ := prior.high_history
  obtain ⟨v,K,future⟩ := profile_fourteen_eight width rows hc base hb
    w z a61 b62 c63 d64 k65 high hw hz
  exact {
    prior := ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,prior⟩
    future := ⟨w,z,a61,b62,c63,d64,k65,v,K,future⟩ }

theorem caps_phase56_six_sixteen_sixteen_two_sixty_five_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=1 ∧
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 ∧
      (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8,9] ∧
      SixthPorts ((rows.getD (base+64) []).getD 5 0)
        (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6) := by
  have original := caps_phase56_six_sixteen_sixteen_two_sixty_five_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,z,a,b,c,d,k,u,D,p⟩ := original.future
  obtain ⟨v,A,B,C,E,later⟩ := p.later
  have selected65 : (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8,9] := by
    simpa only [later.wval] using later.selected
  have selected64 : SixthPorts ((rows.getD (base+64) []).getD 5 0)
      (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6) := by
    simpa only [p.uval,p.Dcut] using p.selected64
  exact ⟨p.q65four,p.prior.ccut.symm.trans p.c_one,
    p.prior.kcut.symm.trans p.k_zero,selected65,selected64⟩

#print axioms profile_fourteen_eight
#print axioms caps_phase56_six_sixteen_sixteen_two_sixty_five_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_sixty_five_values
end W20ScalarT240.Terminal61FourteenEightSixtyFive
