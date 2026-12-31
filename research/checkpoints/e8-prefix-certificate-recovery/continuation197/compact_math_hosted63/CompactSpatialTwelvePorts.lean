import CompactSpatialTwelveInner

/-! Every original port realizing the SAME terminal coefficient trace.
Even-phase low carries are independent; the chosen ring cut is not required.
The Time240 statement retains the actual239-to-zero successor. -/
namespace Rec0Rotation.CompactSpatialTwelvePorts
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def portFamily (t : Nat) (e : Fin 2) : Port :=
  match t%12 with
  | 0 => ⟨e.val,0,4+e.val⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨e.val,1,6-e.val⟩
  | 3 => ⟨0,1,0⟩
  | 4 => ⟨e.val,0,5+e.val⟩
  | 5 => ⟨1,1,0⟩
  | 6 => ⟨e.val,0,8-e.val⟩
  | 7 => ⟨1,1,0⟩
  | 8 => ⟨e.val,0,2+e.val⟩
  | 9 => ⟨1,0,0⟩
  | 10 => ⟨e.val,1,2-e.val⟩
  | _ => ⟨0,0,0⟩

private theorem finite_port_iff :
    ∀ i : Phase12, ∀ l h : Fin 2, ∀ b : Fin 10,
      (Valid i.val (⟨l.val,h.val,b.val⟩ : Port) ∧
        compactOK i.val ⟨l.val,h.val,b.val⟩ (terminalRow i.val)=true ∧
        compactStep i.val ⟨l.val,h.val,b.val⟩ (terminalRow i.val)=
          terminalRow (i.val+1)) ↔
      ∃ e : Fin 2, (⟨l.val,h.val,b.val⟩ : Port)=portFamily i.val e := by

  have hf :
      ∀ i : Phase12, ∀ l h : Fin 2, ∀ b : Fin 10,
        (Valid i.val (⟨l.val,h.val,b.val⟩ : Port) ∧
          compactOK i.val ⟨l.val,h.val,b.val⟩ (terminalRow i.val)=true ∧
          compactStep i.val ⟨l.val,h.val,b.val⟩ (terminalRow i.val)=
            terminalRow (i.val+1)) ↔
        (⟨l.val,h.val,b.val⟩ : Port)=portFamily i.val 0 ∨
        (⟨l.val,h.val,b.val⟩ : Port)=portFamily i.val 1 := by
    unfold Valid Legal
    decide +kernel
  intro i l h b
  constructor
  · intro hp
    rcases (hf i l h b).mp hp with h0 | h1
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
  · rintro ⟨e,he⟩
    have hlt : e.val<2 := e.isLt
    have hval : e.val=0 ∨ e.val=1 := by omega
    have he01 : e=0 ∨ e=1 := by
      rcases hval with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases he01 with rfl | rfl
    · exact (hf i l h b).mpr (Or.inl he)
    · exact (hf i l h b).mpr (Or.inr he)

private theorem finite_family :
    ∀ i : Phase12, ∀ e : Fin 2,
      Valid i.val (portFamily i.val e) ∧
      compactOK i.val (portFamily i.val e) (terminalRow i.val)=true ∧
      compactStep i.val (portFamily i.val e) (terminalRow i.val)=
        terminalRow (i.val+1) := by
  unfold Valid Legal
  decide +kernel

private theorem bounded_port_iff (t : Nat) (l h : Fin 2) (b : Fin 10) :
    (Valid t (⟨l.val,h.val,b.val⟩ : Port) ∧
      compactOK t ⟨l.val,h.val,b.val⟩ (terminalRow t)=true ∧
      compactStep t ⟨l.val,h.val,b.val⟩ (terminalRow t)=terminalRow (t+1)) ↔
    ∃ e : Fin 2, (⟨l.val,h.val,b.val⟩ : Port)=portFamily t e := by
  have hf := finite_port_iff ⟨t%12,by omega⟩ l h b
  have hfour : (t%12)%4=t%4 := by omega
  have htwo : (t%12)%2=t%2 := by omega
  have hnext : (t%12+1)%12=(t+1)%12 := by omega
  have hnext4 : (t%12+1)%4=(t+1)%4 := by omega
  simpa only [Valid,Legal,W20ScalarT240.clock,compactOK,compactStep,
    terminalRow,terminalWidth,phase12,portFamily,
    Nat.mod_mod,hfour,htwo,hnext,hnext4] using hf

private theorem family_physical (t : Nat) (e : Fin 2) :
    Valid t (portFamily t e) ∧
    compactOK t (portFamily t e) (terminalRow t)=true ∧
    compactStep t (portFamily t e) (terminalRow t)=terminalRow (t+1) := by
  have hf := finite_family ⟨t%12,by omega⟩ e
  have hfour : (t%12)%4=t%4 := by omega
  have htwo : (t%12)%2=t%2 := by omega
  have hnext : (t%12+1)%12=(t+1)%12 := by omega
  have hnext4 : (t%12+1)%4=(t+1)%4 := by omega
  simpa only [Valid,Legal,W20ScalarT240.clock,compactOK,compactStep,
    terminalRow,terminalWidth,phase12,portFamily,
    Nat.mod_mod,hfour,htwo,hnext,hnext4] using hf

/-- Complete local iff for every port, with the actual original carry/flag checks. -/
theorem terminal_port_iff (t : Nat) (p : Port) :
    (Valid t p ∧ compactOK t p (terminalRow t)=true ∧
      compactStep t p (terminalRow t)=terminalRow (t+1)) ↔
    ∃ e : Fin 2, p=portFamily t e := by
  constructor
  · intro h
    rcases p with ⟨lo,hi,delay⟩
    have hlo : lo<2 := by have hh : lo≤1 := h.1.1; omega
    have hhi : hi<2 := by have hh : hi≤1 := h.1.2.1; omega
    have hb : delay<10 := by have hh : delay≤9 := h.1.2.2.1; omega
    exact (bounded_port_iff t ⟨lo,hlo⟩ ⟨hi,hhi⟩ ⟨delay,hb⟩).mp h
  · rintro ⟨e,rfl⟩
    exact family_physical t e

private theorem terminal_next_wrap (i : Time) :
    terminalRow (i.val+1)=terminalRow (tick i).val := by
  have hfour : ((i.val+1)%240)%4=(i.val+1)%4 := by omega
  have htwelve : ((i.val+1)%240)%12=(i.val+1)%12 := by omega
  simp only [terminalRow,terminalWidth,phase12,W20Spatial.tick,hfour,htwelve]

/-- All240 actual ports are classified; even bits need not repeat every12 or80. -/
theorem terminal_profile_iff (p : Profile) :
    (∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i) (terminalRow i.val)=true ∧
      compactStep i.val (p i) (terminalRow i.val)=terminalRow (tick i).val) ↔
    ∃ e : Time → Fin 2, ∀ i, p i=portFamily i.val (e i) := by
  constructor
  · intro h
    have hc (i : Time) : ∃ e : Fin 2, p i=portFamily i.val e := by
      apply (terminal_port_iff i.val (p i)).mp
      exact ⟨(h i).1,(h i).2.1,
        (h i).2.2.trans (terminal_next_wrap i).symm⟩
    refine ⟨fun i => Classical.choose (hc i),?_⟩
    intro i
    exact Classical.choose_spec (hc i)
  · rintro ⟨e,he⟩ i
    have h := (terminal_port_iff i.val (p i)).mpr ⟨e i,he i⟩
    exact ⟨h.1,h.2.1,h.2.2.trans (terminal_next_wrap i)⟩

/-- A concrete alternative center boundary; no exterior cap is supplied. -/
theorem zero_bits_alternative :
    (∀ i : Time,
      Valid i.val (portFamily i.val 0) ∧
      compactOK i.val (portFamily i.val 0) (terminalRow i.val)=true ∧
      compactStep i.val (portFamily i.val 0) (terminalRow i.val)=
        terminalRow (tick i).val) ∧
    (fun i : Time => portFamily i.val 0)≠ringProfile 0 := by
  constructor
  · exact (terminal_profile_iff (fun i => portFamily i.val 0)).mpr
      ⟨fun _ => 0,fun _ => rfl⟩
  · intro h
    have hl := congrArg (fun p : Profile => (p (0 : Time)).lo) h
    change (0 : Nat)=1 at hl
    omega

#print axioms terminal_port_iff
#print axioms terminal_profile_iff
#print axioms zero_bits_alternative
end Rec0Rotation.CompactSpatialTwelvePorts
