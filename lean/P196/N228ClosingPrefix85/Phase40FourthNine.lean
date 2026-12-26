import P196.N228ClosingPrefix85.Phase41FourSources

/-! Necessary fourth-cell propagation on the surviving phase40 prefix15,13,9.
The source uses only the accepted Phase41FourSources dependency closure.
It retains actual complete edges and arbitrary finite tails. -/
namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem fourth_prefix (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A B : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::B)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem fourth40_formula (a e : Nat) (he : (a+e)/10=1) :
    prefixFrame closing40 [15,13,9,a] e=[14,10,4,(a+1)%10] := by
  simp [prefixFrame,closing40,digits,exitCarry,he]

private theorem fourth41_formula (a e : Nat) (he : (a+e)/10=0) :
    prefixFrame closing41 [14,10,4,a] e=[10,1,9,a%10+(a+e)%10] := by
  simp [prefixFrame,closing41,digits,exitCarry,he]

private theorem fourth42_formula (a e : Nat) (he : (a+e)/10=0) :
    prefixFrame closing42 [10,1,9,a] e=[6,2,10,a%10+9] := by
  simp [prefixFrame,closing42,digits,exitCarry,he]

private theorem forty15139_target (L K : List Nat) (d e : Nat)
    (h40 : Accept closing40 (15::13::9::L) (14::d::e::K)) :
    d=10 ∧ e=3+exitCarry L.reverse 1 := by
  have bL : bounded L := fun z hz => h40.1 z (by simp [hz])
  have hk : exitCarry L.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bL z (List.mem_reverse.mp hz))
  have hp := take_window_prefix closing40 [15,13,9] L
  have hw := h40.2.2.1
  change frameWindow closing40 ([15,13,9]++L)=[]++(14::d::e::K)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing40 [15,13,9] (exitCarry L.reverse 1)=[14,d,e] := by
    simpa [closing40] using hp.symm
  have hformula : prefixFrame closing40 [15,13,9] (exitCarry L.reverse 1)=
      [14,10,3+exitCarry L.reverse 1] := by
    have hh : exitCarry L.reverse 1=0 ∨ exitCarry L.reverse 1=1 := by omega
    rcases hh with hh|hh <;> simp [prefixFrame,closing40,digits,exitCarry,hh]
  rw [hformula] at hp0
  simp only [List.cons.injEq] at hp0
  exact ⟨hp0.2.1.symm,hp0.2.2.1.symm⟩

/-- The three shared complete frames force the fourth cell9; all suffix
normalizer carries are the exits of the actual intermediate words. -/
theorem phases40_41_42_prefix15139_fourth_nine
    (L K I H : List Nat)
    (h40 : Accept closing40 (15::13::9::L) (14::10::4::K))
    (h41 : Accept closing41 (14::10::4::K) (10::1::9::I))
    (h42 : Accept closing42 (10::1::9::I) (6::2::10::H))
    (hL : exitCarry L.reverse 1=1)
    (hK : exitCarry K.reverse 0=0)
    (hI : exitCarry I.reverse 0=0)
    (hH : exitCarry H.reverse 0=0) :
    ∃ A B C D, L=9::A ∧ K=0::B ∧ I=0::C ∧ H=9::D ∧
      bounded A ∧ bounded B ∧ bounded C ∧
      exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=0 ∧ exitCarry D.reverse 0=0 := by
  have hIH : H.length=I.length := by
    have hn := accepted_length closing42 (10::1::9::I) (6::2::10::H)
      (by decide) h42
    simp only [List.length_cons] at hn
    omega
  have hKI : I.length=K.length := by
    have hn := accepted_length closing41 (14::10::4::K) (10::1::9::I)
      (by decide) h41
    simp only [List.length_cons] at hn
    omega
  have hLK : K.length=L.length := by
    have hn := accepted_length closing40 (15::13::9::L) (14::10::4::K)
      (by decide) h40
    simp only [List.length_cons] at hn
    omega
  have hInil : I≠[] := by
    intro hi
    have hh : H=[] := List.length_eq_zero.mp (by simpa [hi] using hIH)
    have hw := h42.2.2.1
    rw [hi,hh] at hw
    have bad : frameWindow closing42 [10,1,9]≠[6,2,10]++[5] := by decide
    exact bad hw
  obtain ⟨w,C,rfl⟩ : ∃ w C, I=w::C := by
    cases I with
    | nil => exact False.elim (hInil rfl)
    | cons w C => exact ⟨w,C,rfl⟩
  obtain ⟨v,B,rfl⟩ : ∃ v B, K=v::B := by
    cases K with
    | nil => simp at hKI
    | cons v B => exact ⟨v,B,rfl⟩
  obtain ⟨u,A,rfl⟩ : ∃ u A, L=u::A := by
    cases L with
    | nil => simp at hLK
    | cons u A => exact ⟨u,A,rfl⟩
  obtain ⟨z,D,rfl⟩ : ∃ z D, H=z::D := by
    cases H with
    | nil => simp at hIH
    | cons z D => exact ⟨z,D,rfl⟩
  have bu : u≤18 := h40.1 u (by simp)
  have bv : v≤18 := h41.1 v (by simp)
  have bw : w≤18 := h42.1 w (by simp)
  have bA : bounded A := fun a ha => h40.1 a (by simp [ha])
  have bB : bounded B := fun a ha => h41.1 a (by simp [ha])
  have bC : bounded C := fun a ha => h42.1 a (by simp [ha])
  have ea : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun a ha => bA a (List.mem_reverse.mp ha))
  have eb : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => bB a (List.mem_reverse.mp ha))
  have ec : exitCarry C.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => bC a (List.mem_reverse.mp ha))
  rw [high_cons] at hL hK hI hH
  have p40 := fourth_prefix closing40 15 13 9 u 14 10 4 v A B rfl h40
  have p41 := fourth_prefix closing41 14 10 4 v 10 1 9 w B C rfl h41
  have p42 := fourth_prefix closing42 10 1 9 w 6 2 10 z C D rfl h42
  change prefixFrame closing40 [15,13,9,u] (exitCarry A.reverse 1)=[14,10,4,v] at p40
  rw [fourth40_formula u (exitCarry A.reverse 1) hL] at p40
  change prefixFrame closing41 [14,10,4,v] (exitCarry B.reverse 0)=[10,1,9,w] at p41
  rw [fourth41_formula v (exitCarry B.reverse 0) hK] at p41
  change prefixFrame closing42 [10,1,9,w] (exitCarry C.reverse 0)=[6,2,10,z] at p42
  rw [fourth42_formula w (exitCarry C.reverse 0) hI] at p42
  simp only [List.cons.injEq] at p40 p41 p42
  have f40 : (u+1)%10=v := p40.2.2.2.1
  have f41 : v%10+(v+exitCarry B.reverse 0)%10=w := p41.2.2.2.1
  have f42 : w%10+9=z := p42.2.2.2.1
  have wlt : w<10 := by omega
  have vlt : v<10 := by omega
  have velt : v+exitCarry B.reverse 0<10 := by omega
  rw [Nat.mod_eq_of_lt wlt] at f42
  have wz : w=0 ∧ z=9 ∧ exitCarry D.reverse 0=0 := by omega
  obtain ⟨rfl,rfl,hD⟩ := wz
  rw [Nat.mod_eq_of_lt vlt,Nat.mod_eq_of_lt velt] at f41
  have vb : v=0 ∧ exitCarry B.reverse 0=0 := by omega
  obtain ⟨rfl,hB⟩ := vb
  have small : ∀ u : Fin 19, (u.val+1)%10=0 → u.val=9 := by decide
  have hu : u = 9 := small ⟨u,by omega⟩ f40
  subst u
  have hA : exitCarry A.reverse 1=1 := by omega
  exact ⟨A,B,C,D,rfl,rfl,rfl,rfl,bA,bB,bC,hA,hB,hD⟩

/-- On every independent original lap, phase50 prefix6,9 together with the
surviving phase40 prefix15,13,9 forces its actual fourth digit9. -/
theorem first228_phase50_prefix69_phase40_prefix151399
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T L : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T)
    (h40 : Q ((76*k.val+192)%228)=15::13::9::L) :
    ∃ A B C D,
      bounded A ∧ bounded B ∧ bounded C ∧ bounded D ∧
      Q ((76*k.val+192)%228)=15::13::9::9::A ∧
      Q ((76*k.val+193)%228)=14::10::4::0::B ∧
      Q ((76*k.val+194)%228)=10::1::9::0::C ∧
      Q ((76*k.val+195)%228)=6::2::10::9::D ∧
      exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=0 ∧ exitCarry D.reverse 0=0 ∧
      Accept closing40 (15::13::9::9::A) (14::10::4::0::B) ∧
      Accept closing41 (14::10::4::0::B) (10::1::9::0::C) ∧
      Accept closing42 (10::1::9::0::C) (6::2::10::9::D) := by
  obtain ⟨X,Y,F,G,H,I,U,J,V,W,b,c,d,e,K,bX,bY,bF,bG,bH,bI,bU,bJ,bV,bW,
      hX,hY,hI,hH,hG,hF,hU,hJ,hV,hW,hFcarry,hHcarry,hJcarry,hWcarry,
      hbc,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,bK,hYp,hKcarry,e41p,hcases⟩ :=
    first228_phase50_prefix69_phase41_four_sources Q h k T h50
  have hXP : X=15::13::9::L := hX.symm.trans h40
  have e40p : Accept closing40 (15::13::9::L) (14::d::e::K) := by
    simpa only [hXP,hYp] using e40
  have bL : bounded L := fun a ha => e40p.1 a (by simp [ha])
  have hcL : exitCarry L.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun a ha => bL a (List.mem_reverse.mp ha))
  obtain ⟨hd10,he⟩ := forty15139_target L K d e e40p
  have hbranch : b=1 ∧ c=9 ∧ d=10 ∧ e=4 ∧
      exitCarry L.reverse 1=1 ∧
      exitCarry K.reverse 0=0 ∧ exitCarry I.reverse 0=0 := by
    rcases hcases with ⟨hb,hc,hd,hee,hIc,hKc⟩|
      ⟨hb,hc,hd,hee,hIc,hKc⟩|⟨hb,hc,hd,hee,hKc⟩|
      ⟨hb,hc,hd,hee,hKc⟩
    · exact ⟨hb,hc,hd,hee,by omega,hKc,hIc⟩
    · omega
    · omega
    · omega
  obtain ⟨rfl,rfl,rfl,rfl,hLc,hKc,hIc⟩ := hbranch
  obtain ⟨A,B,C,D,hLA,hKB,hIC,hHD,bA,bB,bC,hAc,hBc,hDc⟩ :=
    phases40_41_42_prefix15139_fourth_nine L K I H
      e40p e41p e42 hLc hKc hIc hHcarry
  have bD : bounded D := fun a ha => bH a (by rw [hHD]; simp [ha])
  refine ⟨A,B,C,D,bA,bB,bC,bD,?_,?_,?_,?_,hAc,hBc,hDc,?_,?_,?_⟩
  · simpa only [hLA] using h40
  · simpa only [hKB] using hY.trans hYp
  · simpa only [hIC] using hI
  · simpa only [hHD] using hH
  · simpa only [hLA,hKB] using e40p
  · simpa only [hKB,hIC] using e41p
  · simpa only [hIC,hHD] using e42

#print axioms phases40_41_42_prefix15139_fourth_nine
#print axioms first228_phase50_prefix69_phase40_prefix151399
end N228ClosingPrefix85
