import P196.N228ClosingPrefix86.Phase69TwelveExclusion
import P196.N228ClosingPrefix85.Phase67Source

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem earlier86_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem earlier86_formula70_four_seven (c k : Nat)
    (hc : c≤18) (hk : k≤1) :
    prefixFrame closing70 [4,7,c] k=[10,11,c%10+(7+(c+k)/10)] := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hq with hq | hq <;>
    simp [prefixFrame,closing70,digits,exitCarry,hq]

private theorem earlier86_scalar70 (c k z : Nat)
    (hc : c≤18) (hk : k≤1) (hz : z=16 ∨ z=17)
    (he : c%10+(7+(c+k)/10)=z) :
    (z=17 ∧ c=9 ∧ k=1) ∨ (z=16 ∧ c=9 ∧ k=0) ∨ (z=16 ∧ c=18) := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hr : c/10=0 ∨ c/10=1 := by omega
  have hd := Nat.mod_add_div c 10
  rcases hq with hq | hq
  all_goals rcases hr with hr | hr
  all_goals rw [hr] at hd
  all_goals rw [hq] at he
  all_goals rcases hz with hz | hz
  all_goals omega

private theorem earlier86_formula69 (d k : Nat) (hd : d≤18) (hk : k≤1) :
    prefixFrame f3 [11,13,d] k =
      [4,7+(d+k)/10,(d+1)%10+(d+k)%10] := by
  have hq : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  rcases hq with hq | hq <;> simp [prefixFrame,f3,digits,exitCarry,hq]

private theorem earlier86_scalar69 (d k c : Nat)
    (hd : d≤18) (hk : k≤1) (hl : 8≤d)
    (hq : (d+k)/10=0)
    (he : (d+1)%10+(d+k)%10=c) (hc : c=9 ∨ c=18) :
    (c=9 ∧ d=9 ∧ k=0) ∨ (c=18 ∧ d=8 ∧ k=1) := by
  have hlt : d+k<10 := by omega
  have hd' : d=8 ∨ d=9 := by omega
  have hk' : k=0 ∨ k=1 := by omega
  rcases hd' with rfl | rfl
  all_goals rcases hk' with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at he
  all_goals omega

/-- The five actual incoming edges refine the two remaining phase71 triples.
The existing generic66/67 exclusion removes source7,4; the accepted generic
phase67 inverse supplies13,6,9. Each carry belongs to its actual remainder. -/
theorem phases66_67_68_69_70_sixteen_seventeen_sources
    (A B P R S T : List Nat) (z : Nat) (hz : z=16 ∨ z=17)
    (h66 : Accept f8 A B) (h67 : Accept f1 B P)
    (h68 : Accept closing68 P R) (h69 : Accept f3 R S)
    (h70 : Accept closing70 S (10::11::z::T)) :
    ∃ c d E F G H,
      bounded E ∧ bounded F ∧ bounded G ∧ bounded H ∧
      B=13::6::9::H ∧ exitCarry H.reverse 0=0 ∧
      P=7::13::18::G ∧ R=11::13::d::F ∧ S=4::7::c::E ∧
      Accept f1 (13::6::9::H) (7::13::18::G) ∧
      Accept closing68 (7::13::18::G) (11::13::d::F) ∧
      Accept f3 (11::13::d::F) (4::7::c::E) ∧
      Accept closing70 (4::7::c::E) (10::11::z::T) ∧
      ((z=17 ∧ c=9 ∧ exitCarry E.reverse 0=1 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=9 ∧ exitCarry E.reverse 0=0 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=18 ∧ d=8 ∧ exitCarry F.reverse 0=1)) := by
  obtain ⟨D,hD⟩ := phases68_69_70_ten_pair_sources P R S T 11 z
    (Or.inr rfl) h68 h69 h70
  rcases hD with ⟨hbad,_⟩ | ⟨_,hS⟩
  · omega
  · subst S
    have hn := accepted_length closing70 (4::7::D) (10::11::z::T) (by decide) h70
    obtain ⟨c,E,rfl⟩ : ∃ c E, D=c::E := by
      cases D with
      | nil => simp at hn
      | cons c E => exact ⟨c,E,rfl⟩
    have bc : c≤18 := h70.1 c (by simp)
    have bE : bounded E := fun q hq => h70.1 q (by simp [hq])
    have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
      (fun q hq => bE q (List.mem_reverse.mp hq))
    have hp70 := earlier86_prefix_three closing70 4 7 c 10 11 z E T rfl h70
    change prefixFrame closing70 [4,7,c] (exitCarry E.reverse 0)=[10,11,z] at hp70
    rw [earlier86_formula70_four_seven c _ bc he] at hp70
    have eq70 := (List.cons.inj (List.cons.inj (List.cons.inj hp70).2).2).1
    have cs := earlier86_scalar70 c _ z bc he hz eq70
    have hc : c=9 ∨ c=18 := by
      rcases cs with hc | hc | hc <;> omega
    obtain ⟨D69,rfl⟩ := phase69_prefix47_preimage R (c::E) h69
    have hn69 := accepted_length f3 (11::13::D69) (4::7::c::E) (by decide) h69
    obtain ⟨d,F,rfl⟩ : ∃ d F, D69=d::F := by
      cases D69 with
      | nil => simp at hn69
      | cons d F => exact ⟨d,F,rfl⟩
    have bd : d≤18 := h69.1 d (by simp)
    have bF : bounded F := fun q hq => h69.1 q (by simp [hq])
    have hf : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
      (fun q hq => bF q (List.mem_reverse.mp hq))
    have hp69 := earlier86_prefix_three f3 11 13 d 4 7 c F E rfl h69
    change prefixFrame f3 [11,13,d] (exitCarry F.reverse 0)=[4,7,c] at hp69
    rw [earlier86_formula69 d _ bd hf] at hp69
    simp only [List.cons.injEq] at hp69
    have hq0 : (d+exitCarry F.reverse 0)/10=0 := by omega
    have hlo := phase68_prefix1113_third_lower P F d h68
    have ds := earlier86_scalar69 d _ c bd hf hlo hq0 hp69.2.2.1 hc
    have hn68 := accepted_length closing68 P (11::13::d::F) (by decide) h68
    have hw : 3≤P.length := by simp only [List.length_cons] at hn68; omega
    rcases phase68_prefix1113_preimage P (d::F) hw h68 with ⟨G,hP⟩ | ⟨G,hP⟩
    · have h67' : Accept f1 B (7::4::G) := by simpa only [hP] using h67
      exact False.elim (literal_66_67_no_prefix74 A B G h66 h67')
    · have bG : bounded G := by
        intro q hq
        apply h68.1 q
        rw [hP]
        simp [hq]
      have h67' : Accept f1 B (7::13::18::G) := by simpa only [hP] using h67
      obtain ⟨H,bH,hB,hH⟩ :=
        N228ClosingPrefix85.phase67_prefix71318_preimage B G h67'
      have e67 : Accept f1 (13::6::9::H) (7::13::18::G) := by
        simpa only [hB] using h67'
      have e68 : Accept closing68 (7::13::18::G) (11::13::d::F) := by
        simpa only [hP] using h68
      refine ⟨c,d,E,F,G,H,bE,bF,bG,bH,hB,hH,hP,rfl,rfl,e67,e68,h69,h70,?_⟩
      rcases cs with ⟨hz17,hc9,hE1⟩ | ⟨hz16,hc9,hE0⟩ | ⟨hz16,hc18⟩
      · have hd9 : d=9 := by omega
        have hF0 : exitCarry F.reverse 0=0 := by omega
        exact Or.inl ⟨hz17,hc9,hE1,hd9,hF0⟩
      · have hd9 : d=9 := by omega
        have hF0 : exitCarry F.reverse 0=0 := by omega
        exact Or.inr (Or.inl ⟨hz16,hc9,hE0,hd9,hF0⟩)
      · have hd8 : d=8 := by omega
        have hF1 : exitCarry F.reverse 0=1 := by omega
        exact Or.inr (Or.inr ⟨hz16,hc18,hd8,hF1⟩)

/-- Each original lap supplies the same five consecutive actual windows.
The complete phase67..70 edges remain attached to the correlated words. -/
theorem first228_phase223_sixteen_seventeen_earlier_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (z : Nat) (hz : z=16 ∨ z=17)
    (ht : Q ((76*k.val+223)%228)=10::11::z::T) :
    ∃ c d E F G H,
      bounded E ∧ bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+219)%228)=13::6::9::H ∧ exitCarry H.reverse 0=0 ∧
      Q ((76*k.val+220)%228)=7::13::18::G ∧
      Q ((76*k.val+221)%228)=11::13::d::F ∧
      Q ((76*k.val+222)%228)=4::7::c::E ∧
      Accept f1 (13::6::9::H) (7::13::18::G) ∧
      Accept closing68 (7::13::18::G) (11::13::d::F) ∧
      Accept f3 (11::13::d::F) (4::7::c::E) ∧
      Accept closing70 (4::7::c::E) (10::11::z::T) ∧
      ((z=17 ∧ c=9 ∧ exitCarry E.reverse 0=1 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=9 ∧ exitCarry E.reverse 0=0 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=18 ∧ d=8 ∧ exitCarry F.reverse 0=1)) := by
  let s := (76*k.val+218)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hs5 : s+5<228 := by dsimp [s]; omega
  have hm0 : s%76=66 := by dsimp [s]; omega
  have hm1 : (s+1)%76=67 := by dsimp [s]; omega
  have hm2 : (s+2)%76=68 := by dsimp [s]; omega
  have hm3 : (s+3)%76=69 := by dsimp [s]; omega
  have hm4 : (s+4)%76=70 := by dsimp [s]; omega
  have hr1 : s+1=(76*k.val+219)%228 := by dsimp [s]; omega
  have hr2 : s+2=(76*k.val+220)%228 := by dsimp [s]; omega
  have hr3 : s+3=(76*k.val+221)%228 := by dsimp [s]; omega
  have hr4 : s+4=(76*k.val+222)%228 := by dsimp [s]; omega
  have hr5 : s+5=(76*k.val+223)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h66 : Accept f8 (Q s) (Q (s+1)) := by
    simpa only [hm0,table66,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h67 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    have hn : s+1+1=s+2 := by omega
    simpa only [hm1,table67,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have h68 : Accept closing68 (Q (s+2)) (Q (s+3)) := by
    have hn : s+2+1=s+3 := by omega
    simpa only [hm2,table68,hn,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have h69 : Accept f3 (Q (s+3)) (Q (s+4)) := by
    have hn : s+3+1=s+4 := by omega
    simpa only [hm3,table69,hn,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4] using hl (s+3) hs3
  have h70 : Accept closing70 (Q (s+4)) (Q (s+5)) := by
    have hn : s+4+1=s+5 := by omega
    simpa only [hm4,table70,hn,Nat.mod_eq_of_lt hs4,Nat.mod_eq_of_lt hs5] using hl (s+4) hs4
  have ht' : Q (s+5)=10::11::z::T := by rw [hr5]; exact ht
  rw [ht'] at h70
  obtain ⟨c,d,E,F,G,H,bE,bF,bG,bH,hB,hH,hP,hR,hS,e67,e68,e69,e70,hcases⟩ :=
    phases66_67_68_69_70_sixteen_seventeen_sources
      (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) T z hz
      h66 h67 h68 h69 h70
  exact ⟨c,d,E,F,G,H,bE,bF,bG,bH,by simpa only [hr1] using hB,hH,
    by simpa only [hr2] using hP,by simpa only [hr3] using hR,
    by simpa only [hr4] using hS,e67,e68,e69,e70,hcases⟩

/-- The two later families retain their original four tails and carries.
The new earlier-source classification is joined on the same Q, lap and
phase71 tail C; it asserts necessary cases only. -/
theorem first228_prefix86_phase67_earlier_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (hroot : Q (76*k.val)=8::6::T) :
    ∃ z A B C D,
      (((z=17 ∧ Q ((76*k.val+225)%228)=10::5::10::B ∧
          exitCarry B.reverse 0=0 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
          Q ((76*k.val+224)%228)=1::4::15::A ∧
          Q ((76*k.val+223)%228)=10::11::17::C ∧ exitCarry C.reverse 0=0) ∨
        (z=16 ∧ Q ((76*k.val+225)%228)=10::5::9::B ∧
          exitCarry B.reverse 0=1 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
          Q ((76*k.val+224)%228)=1::4::14::A ∧
          Q ((76*k.val+223)%228)=10::11::16::C ∧ exitCarry C.reverse 0=1)) ∧
      (∃ c d E F G H,
      bounded E ∧ bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+219)%228)=13::6::9::H ∧ exitCarry H.reverse 0=0 ∧
      Q ((76*k.val+220)%228)=7::13::18::G ∧
      Q ((76*k.val+221)%228)=11::13::d::F ∧
      Q ((76*k.val+222)%228)=4::7::c::E ∧
      Accept f1 (13::6::9::H) (7::13::18::G) ∧
      Accept closing68 (7::13::18::G) (11::13::d::F) ∧
      Accept f3 (11::13::d::F) (4::7::c::E) ∧
      Accept closing70 (4::7::c::E) (10::11::z::C) ∧
      ((z=17 ∧ c=9 ∧ exitCarry E.reverse 0=1 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=9 ∧ exitCarry E.reverse 0=0 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=18 ∧ d=8 ∧ exitCarry F.reverse 0=1)))) := by
  obtain ⟨A,B,C,D,hcases⟩ := first228_prefix86_phase70_two_cases Q h k T hroot
  rcases hcases with ⟨h73,hB,h70,h72,h71,hC⟩ | ⟨h73,hB,h70,h72,h71,hC⟩
  · exact ⟨17,A,B,C,D,Or.inl ⟨rfl,h73,hB,h70,h72,h71,hC⟩,
      first228_phase223_sixteen_seventeen_earlier_sources Q h k C 17 (Or.inr rfl) h71⟩
  · exact ⟨16,A,B,C,D,Or.inr ⟨rfl,h73,hB,h70,h72,h71,hC⟩,
      first228_phase223_sixteen_seventeen_earlier_sources Q h k C 16 (Or.inl rfl) h71⟩

#print axioms phases66_67_68_69_70_sixteen_seventeen_sources
#print axioms first228_phase223_sixteen_seventeen_earlier_sources
#print axioms first228_prefix86_phase67_earlier_sources
end N228ClosingPrefix86
