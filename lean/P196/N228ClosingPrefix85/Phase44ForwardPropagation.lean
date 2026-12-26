import P196.N228ClosingPrefix85.Phase40FourthNine

/-! Continue the actual fourth-column chain through original phases43--46.
The preceding source and this source require canonical Lean compilation.
All remaining words are arbitrary finite lists; no lap is identified with another. -/
namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem later_prefix4 (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A B : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::B)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem later_shift_prefix4
    (a b c d x y z : Nat) (A B : List Nat)
    (h : Accept closing45 (a::b::c::d::A) (x::y::z::B)) :
    prefixFrame closing45 [a,b,c,d] (exitCarry A.reverse 0)=[16,x,y,z] := by
  have hp := take_window_prefix closing45 [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow closing45 ([a,b,c,d]++A)=[16]++(x::y::z::B)++[] at hw
  rw [hw] at hp
  simpa [closing45] using hp.symm

private theorem later_prefix3 (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem later44_formula (e : Nat) (he : e≤1) :
    prefixFrame closing44 [12,5,0,9] e=[8,8,5,9+e] := by
  have hh : e=0 ∨ e=1 := by omega
  rcases hh with rfl|rfl <;>
    simp [prefixFrame,closing44,digits,exitCarry]

private theorem later46_formula (e : Nat) (he : e≤1) :
    prefixFrame closing46 [16,10,18] e=[14,8,10] := by
  have hh : e=0 ∨ e=1 := by omega
  rcases hh with rfl|rfl <;>
    simp [prefixFrame,closing46,digits,exitCarry]

/-- Four consecutive complete edges propagate the previously forced fourth9.
The zero reverse carry of the actual phase45 remainder removes the other
phase44 fourth-cell output. The phase45 target border16 is retained. -/
theorem phases43_to46_prefix62109_propagation
    (D G F U J : List Nat)
    (h43 : Accept closing43 (6::2::10::9::D) (12::5::0::G))
    (h44 : Accept closing44 (12::5::0::G) (8::8::5::F))
    (h45 : Accept closing45 (8::8::5::F) (16::10::U))
    (h46 : Accept closing46 (16::10::U) (14::8::J))
    (hD : exitCarry D.reverse 0=0)
    (hF : exitCarry F.reverse 0=0) :
    ∃ E L R S,
      G=9::E ∧ F=9::L ∧ U=18::R ∧ J=10::S ∧
      bounded E ∧ bounded L ∧ bounded R ∧
      exitCarry E.reverse 1=0 ∧ exitCarry L.reverse 0=0 := by
  have hn43 := accepted_length closing43 (6::2::10::9::D) (12::5::0::G)
    (by decide) h43
  obtain ⟨v,E,rfl⟩ : ∃ v E, G=v::E := by
    cases G with
    | nil => simp only [List.length_cons,List.length_nil] at hn43; omega
    | cons v E => exact ⟨v,E,rfl⟩
  have p43 := later_prefix4 closing43 6 2 10 9 12 5 0 v D E rfl h43
  have hv : 9=v := by
    simpa [prefixFrame,closing43,digits,exitCarry,hD] using p43
  subst v
  have hn44 := accepted_length closing44 (12::5::0::9::E) (8::8::5::F)
    (by decide) h44
  obtain ⟨w,L,rfl⟩ : ∃ w L, F=w::L := by
    cases F with
    | nil => simp only [List.length_cons,List.length_nil] at hn44; omega
    | cons w L => exact ⟨w,L,rfl⟩
  have bE : bounded E := fun a ha => h44.1 a (by simp [ha])
  have bL : bounded L := fun a ha => h45.1 a (by simp [ha])
  have he : exitCarry E.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun a ha => bE a (List.mem_reverse.mp ha))
  have p44 := later_prefix4 closing44 12 5 0 9 8 8 5 w E L rfl h44
  change prefixFrame closing44 [12,5,0,9] (exitCarry E.reverse 1)=[8,8,5,w] at p44
  rw [later44_formula _ he] at p44
  have hw : 9+exitCarry E.reverse 1=w := by simpa using p44
  rw [high_cons] at hF
  have hc : exitCarry E.reverse 1=0 ∧ w=9 ∧ exitCarry L.reverse 0=0 := by omega
  obtain ⟨hEc,rfl,hLc⟩ := hc
  have hn45 := accepted_length closing45 (8::8::5::9::L) (16::10::U)
    (by decide) h45
  obtain ⟨u,R,rfl⟩ : ∃ u R, U=u::R := by
    cases U with
    | nil => simp only [List.length_cons,List.length_nil] at hn45; omega
    | cons u R => exact ⟨u,R,rfl⟩
  have p45 := later_shift_prefix4 8 8 5 9 16 10 u L R h45
  have hu : 18=u := by
    simpa [prefixFrame,closing45,digits,exitCarry,hLc] using p45
  subst u
  have hn46 := accepted_length closing46 (16::10::18::R) (14::8::J)
    (by decide) h46
  obtain ⟨j,S,rfl⟩ : ∃ j S, J=j::S := by
    cases J with
    | nil => simp only [List.length_cons,List.length_nil] at hn46; omega
    | cons j S => exact ⟨j,S,rfl⟩
  have bR : bounded R := fun a ha => h46.1 a (by simp [ha])
  have hr : exitCarry R.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun a ha => bR a (List.mem_reverse.mp ha))
  have p46 := later_prefix3 closing46 16 10 18 14 8 j R S rfl h46
  change prefixFrame closing46 [16,10,18] (exitCarry R.reverse 0)=[14,8,j] at p46
  rw [later46_formula _ hr] at p46
  have hj : 10=j := by simpa using p46
  subst j
  exact ⟨E,L,R,S,rfl,rfl,rfl,rfl,bE,bL,bR,hEc,hLc⟩

/-- On each independent original lap, the conditional surviving prefix15139
continues as phase44 prefix12,5,0,9, phase45 prefix8,8,5,9,
phase46 prefix16,10,18 and phase47 prefix14,8,10.
These are the actual intermediate words of the same First228 cycle. -/
theorem first228_phase50_prefix69_phase44_to47
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T A0 : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T)
    (h40 : Q ((76*k.val+192)%228)=15::13::9::A0) :
    ∃ D E L R S,
      bounded D ∧ bounded E ∧ bounded L ∧ bounded R ∧ bounded S ∧
      Q ((76*k.val+195)%228)=6::2::10::9::D ∧
      Q ((76*k.val+196)%228)=12::5::0::9::E ∧
      Q ((76*k.val+197)%228)=8::8::5::9::L ∧
      Q ((76*k.val+198)%228)=16::10::18::R ∧
      Q ((76*k.val+199)%228)=14::8::10::S ∧
      exitCarry D.reverse 0=0 ∧ exitCarry E.reverse 1=0 ∧ exitCarry L.reverse 0=0 ∧
      Accept closing43 (6::2::10::9::D) (12::5::0::9::E) ∧
      Accept closing44 (12::5::0::9::E) (8::8::5::9::L) ∧
      Accept closing45 (8::8::5::9::L) (16::10::18::R) ∧
      Accept closing46 (16::10::18::R) (14::8::10::S) := by
  obtain ⟨A,B,C,D,bA,bB,bC,bD,h40p,h41p,h42p,h43p,hAc,hBc,hDc,e40p,e41p,e42p⟩ :=
    first228_phase50_prefix69_phase40_prefix151399 Q h k T A0 h50 h40
  obtain ⟨F,G,H,I,U,J,V,W,a,b,c,bF,bG,bH,bI,bU,bJ,bV,bW,
      hI,hH,hG,hF,hU,hJ,hV,hW,hFc,hHc,hJc,hWc,hac,hbc,
      e42,e43,e44,e45,e46,e47,e48,e49⟩ :=
    first228_phase50_prefix69_phase43_prefix6210 Q h k T h50
  have hHD : H=9::D := by
    have he := hH.symm.trans h43p
    have h1 := List.cons.inj he
    have h2 := List.cons.inj h1.2
    exact (List.cons.inj h2.2).2
  rw [hHD] at e43
  obtain ⟨E,L,R,S,hGE,hFL,hUR,hJS,bE,bL,bR,hEc,hLc⟩ :=
    phases43_to46_prefix62109_propagation D G F U J e43 e44 e45 e46 hDc hFc
  have bS : bounded S := fun a ha => bJ a (by rw [hJS]; simp [ha])
  refine ⟨D,E,L,R,S,bD,bE,bL,bR,bS,h43p,?_,?_,?_,?_,hDc,hEc,hLc,?_,?_,?_,?_⟩
  · simpa only [hGE] using hG
  · simpa only [hFL] using hF
  · simpa only [hUR] using hU
  · simpa only [hJS] using hJ
  · simpa only [hGE] using e43
  · simpa only [hGE,hFL] using e44
  · simpa only [hFL,hUR] using e45
  · simpa only [hUR,hJS] using e46

private theorem later_prefix5 (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d e x y z w v : Nat) (A B : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::d::e::A) (x::y::z::w::v::B)) :
    prefixFrame f [a,b,c,d,e] (exitCarry A.reverse f.highIn)=[x,y,z,w,v] := by
  have hp := take_window_prefix f [a,b,c,d,e] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e]++A)=
    f.targetLeft++(x::y::z::w::v::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem later43_fifth_formula (d e : Nat) (he : (d+e)/10=0) :
    prefixFrame closing43 [6,2,10,9,d] e=
      [12,5,0,9,(d+1)%10+(d+e)%10] := by
  simp [prefixFrame,closing43,digits,exitCarry,he]

private theorem later44_fifth_formula (e t : Nat) (he : (e+t)/10=0) :
    prefixFrame closing44 [12,5,0,9,e] t=[8,8,5,9,e%10+9] := by
  simp [prefixFrame,closing44,digits,exitCarry,he]

/-- Two actual consecutive edges with the forced fourth9 cannot realize
all three actual reverse-carry requirements. Empty tails fail the full
phase43 terminal10 condition; nonempty tails fail at the fifth column. -/
theorem phases43_44_no_double_nine (D E L : List Nat)
    (h43 : Accept closing43 (6::2::10::9::D) (12::5::0::9::E))
    (h44 : Accept closing44 (12::5::0::9::E) (8::8::5::9::L))
    (hD : exitCarry D.reverse 0=0)
    (hE : exitCarry E.reverse 1=0)
    (hL : exitCarry L.reverse 0=0) : False := by
  have hn43 := accepted_length closing43 (6::2::10::9::D) (12::5::0::9::E)
    (by decide) h43
  cases D with
  | nil =>
    have hEn : E.length=0 := by
      simp only [List.length_cons,List.length_nil] at hn43
      omega
    have hEnil : E=[] := List.length_eq_zero.mp hEn
    rw [hEnil] at h43
    have hw := h43.2.2.1
    change frameWindow closing43 [6,2,10,9]=[]++[12,5,0,9]++[10] at hw
    have bad : frameWindow closing43 [6,2,10,9]≠[]++[12,5,0,9]++[10] := by decide
    exact bad hw
  | cons d A =>
    obtain ⟨e,B,rfl⟩ : ∃ e B, E=e::B := by
      cases E with
      | nil => simp only [List.length_cons,List.length_nil] at hn43; omega
      | cons e B => exact ⟨e,B,rfl⟩
    have hn44 := accepted_length closing44 (12::5::0::9::e::B) (8::8::5::9::L)
      (by decide) h44
    obtain ⟨l,C,rfl⟩ : ∃ l C, L=l::C := by
      cases L with
      | nil => simp only [List.length_cons,List.length_nil] at hn44; omega
      | cons l C => exact ⟨l,C,rfl⟩
    rw [high_cons] at hD hE hL
    have p43 := later_prefix5 closing43 6 2 10 9 d 12 5 0 9 e A B rfl h43
    change prefixFrame closing43 [6,2,10,9,d] (exitCarry A.reverse 0)=[12,5,0,9,e] at p43
    rw [later43_fifth_formula d (exitCarry A.reverse 0) hD] at p43
    have heq : (d+1)%10+(d+exitCarry A.reverse 0)%10=e := by simpa using p43
    have p44 := later_prefix5 closing44 12 5 0 9 e 8 8 5 9 l B C rfl h44
    change prefixFrame closing44 [12,5,0,9,e] (exitCarry B.reverse 1)=[8,8,5,9,l] at p44
    rw [later44_fifth_formula e (exitCarry B.reverse 1) hE] at p44
    have hlq : e%10+9=l := by simpa using p44
    have helt : e<10 := by omega
    rw [Nat.mod_eq_of_lt helt] at hlq
    have he0 : e=0 := by omega
    rw [he0] at heq
    have hdlt : d+exitCarry A.reverse 0<10 := by omega
    rw [Nat.mod_eq_of_lt hdlt] at heq
    have hd0 : d=0 := by omega
    subst d
    omega

/-- The actual phase50 prefix6,9 cannot have phase40 prefix15,13,9
on any independent original lap. No finite-tail length bound is used. -/
theorem first228_phase50_prefix69_no_phase40_prefix15139
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T A0 : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T)
    (h40 : Q ((76*k.val+192)%228)=15::13::9::A0) : False := by
  obtain ⟨D,E,L,R,S,bD,bE,bL,bR,bS,h43p,h44p,h45p,h46p,h47p,
      hDc,hEc,hLc,e43,e44,e45,e46⟩ :=
    first228_phase50_prefix69_phase44_to47 Q h k T A0 h50 h40
  exact phases43_44_no_double_nine D E L e43 e44 hDc hEc hLc

#print axioms phases43_to46_prefix62109_propagation
#print axioms first228_phase50_prefix69_phase44_to47
#print axioms phases43_44_no_double_nine
#print axioms first228_phase50_prefix69_no_phase40_prefix15139
end N228ClosingPrefix85
