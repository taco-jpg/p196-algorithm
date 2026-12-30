import P196.W20ScalarT240.Terminal25TenFullAlgebra
import P196.W20ScalarT240.Terminal25TwoValues

namespace W20ScalarT240.Terminal25TenFull
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal25TenElevenFourth Terminal25WidthBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Profile ((rows.getD (base+25) []).getD 3 0)
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4)
    (highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4)
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)
    ((rows.getD (base+26) []).take 4) ((rows.getD (base+27) []).take 4)
    ((rows.getD (base+28) []).take 4) ((rows.getD (base+29) []).take 3)

theorem caps_phase25_ten_full_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hv : (rows.getD (base+25) []).getD 2 0=10) :
    ActualProfile rows base := by
  have hw := caps_width_four width rows hc
  have hentry := caps_phase25_third_prefix width rows hc base hb
  rw [hv] at hentry
  have ports := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (by omega))
  let x := (rows.getD (base+25) []).getD 3 0
  have q25 : (rows.getD (base+25) []).take 4=[8,12,10,x] := by
    calc
      _ = (rows.getD (base+25) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [ports.1]; omega)
      _ = [8,12,10,x] := congrArg (fun q : List Nat => q ++ [x]) hentry
  have xb : x≤18 := ports.2.2.1 x (List.mem_of_mem_take (by rw [q25]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have xval : X.val=(rows.getD (base+25) []).getD 3 0 := rfl
  obtain ⟨a,b,c,d,h,p⟩ :=
    caps_phase25_fourth_transport width rows hc base hb hw 10 X.val q25
  have result := certificate X a b c d h p.entry p.relative
  unfold ActualProfile
  simpa only [xval,p.acut,p.ccut,p.hcut,p.q26,p.q27,p.q28,p.q29] using result

theorem profile_fourteen_return (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 x a c d h q26 q27 q28 q29) :
    q29=[17,11,12] ∨ q29=[17,11,13] := by
  rcases p with p | p
  · rcases p.2.2 with p | p | p | p | p | p
    · exact Or.inl p.2.2.2.2.2.2
    · exact Or.inl p.2.2.2.2.2.2
    · exact Or.inr p.2.2.2.2.2.2
    · exact Or.inl p.2.2.2.2.2.2
    · exact Or.inl p.2.2.2.2.2.2
    · exact Or.inr p.2.2.2.2.2.2
  · have impossible : (14 : Nat)=15 := p.1
    omega

theorem caps_phase29_two_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).take 3=[17,11,12] ∨
    (rows.getD (base+29) []).take 3=[17,11,13] := by
  rcases Terminal25TwoValues.caps_phase25_two_values width rows hc base hb with h | h
  · have p := caps_phase25_ten_full_profile width rows hc base hb h
    exact profile_return _ _ _ _ _ _ _ _ p
  · have q25 := caps_phase25_third_prefix width rows hc base hb
    rw [h] at q25
    have p := Terminal25OtherFourth.caps_phase25_fourteen_profile
      width rows hc base hb (caps_width_four width rows hc) q25
    exact profile_fourteen_return _ _ _ _ _ _ _ _ _ p

theorem caps_phase29_third_two_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).getD 2 0=12 ∨
    (rows.getD (base+29) []).getD 2 0=13 := by
  rcases caps_phase29_two_prefixes width rows hc base hb with h | h
  · exact Or.inl (take_value _ _ 3 2 (by decide) h)
  · exact Or.inr (take_value _ _ 3 2 (by decide) h)

#print axioms caps_phase25_ten_full_profile
#print axioms profile_fourteen_return
#print axioms caps_phase29_two_prefixes
#print axioms caps_phase29_third_two_values
end W20ScalarT240.Terminal25TenFull
