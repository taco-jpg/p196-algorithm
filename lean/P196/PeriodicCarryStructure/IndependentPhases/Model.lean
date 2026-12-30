import P196.InterfaceDynamics.MultibandSafety.Palindrome

/-! REPORT_208 section7: the exact two-band specialization with independent
legal phases. The original normalization, raw blocks, clock and ordinary
decimal step are retained. -/

namespace PaperIndependentPhases

open Agent109 PaperMultiBand PaperMultiBandSafety

structure State where
  a : Nat
  b : Nat
  B : Word
  A : Word
  C : Word
  deriving DecidableEq, Repr, Inhabited

def State.Valid (S : State) : Prop :=
  Phase S.a ∧ Phase S.b ∧ Bounded S.B ∧ Bounded S.A ∧ Bounded S.C

def State.word (S : State) (G H : Nat) : Word :=
  wrap S.B S.a G (wrap S.A S.b H S.C)

def State.config (S : State) (G H : Nat) : Config :=
  ⟨⟨S.B,S.a,G-2⟩,[⟨S.A,S.b,H-2⟩],S.C⟩

def State.gamma (S : State) : Nat := Agent2Exterior.overflow S.a S.B

def State.raw (S : State) : State :=
  ⟨phase S.a,phase S.b,rawExterior S.a S.B S.gamma,
    rawInterior S.a S.b S.A S.gamma,rawCenter S.b S.C S.gamma⟩

def State.StepPal (S : State) : Prop :=
  (outerRight S.a S.B S.gamma).reverse=outerLeft S.a S.B ∧
  (innerRight S.a S.b S.A S.gamma).reverse=innerLeft S.a S.b S.A S.gamma ∧
  (coreDigits S.b S.C S.gamma).reverse=coreDigits S.b S.C S.gamma

instance (S : State) : Decidable S.Valid := by unfold State.Valid Phase Bounded; infer_instance
instance (S : State) : Decidable S.StepPal := by unfold State.StepPal; infer_instance

theorem State.valid_config (S : State) (hv : S.Valid) (G H : Nat) :
    (S.config G H).Valid := by
  refine ⟨?_,hv.2.2.2.2⟩
  intro l hl
  change l∈[⟨S.B,S.a,G-2⟩,⟨S.A,S.b,H-2⟩] at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact ⟨hv.2.2.1,Nat.le_trans hv.1.2.1 (by decide),hv.1.2.2⟩
  · exact ⟨hv.2.2.2.1,Nat.le_trans hv.2.1.2.1 (by decide),hv.2.1.2.2⟩

theorem State.config_word (S : State) (G H : Nat) (hG : 2≤G) (hH : 2≤H) :
    (S.config G H).word=S.word G H := by
  dsimp only [State.config,Config.word,source]
  rw [Nat.sub_add_cancel hG,Nat.sub_add_cancel hH]
  rfl

theorem State.actual_clock (S : State) (hv : S.Valid) (G H : Nat)
    (hG : 2≤G) (hH : 2≤H) : (norm (S.word G H) 0).2=S.gamma := by
  rw [←S.config_word G H hG hH]
  exact actual_overflow _ _ _ (S.valid_config hv G H).1 (S.valid_config hv G H).2

theorem State.next_phases (S : State) (hv : S.Valid) :
    Phase S.raw.a ∧ Phase S.raw.b :=
  ⟨next_phase S.a hv.1,next_phase S.b hv.2.1⟩

theorem State.raw_step (S : State) (hv : S.Valid) (G H : Nat)
    (hG : 2≤G) (hH : 2≤H) :
    stepWord (S.word G H)=S.raw.word (G+S.gamma-2) (H+S.gamma-2) := by
  have hh:=stepWord_source (S.config G H).first (S.config G H).rest S.C
    (S.valid_config hv G H).1 hv.2.2.2.2
  change stepWord (S.config G H).word=_ at hh
  rw [S.config_word G H hG hH] at hh
  have hg : G-2+Agent2Exterior.overflow S.a S.B=G+Agent2Exterior.overflow S.a S.B-2 := by omega
  have hk : H-2+Agent2Exterior.overflow S.a S.B=H+Agent2Exterior.overflow S.a S.B-2 := by omega
  simpa only [State.config,rawWord,rawCore,State.raw,State.word,State.gamma,hg,hk] using hh

theorem State.ordinary_raw_step (S : State) (hv : S.Valid) (G H n : Nat)
    (hG : 2≤G) (hH : 2≤H) (hn : pairWord n=S.word G H) :
    pairWord (Lychrel196.step n)=S.raw.word (G+S.gamma-2) (H+S.gamma-2) := by
  rw [Agent109.Compat.step_eq,pairWord_step,hn,S.raw_step hv G H hG hH]

theorem State.normalized_palindrome (S : State) (hv : S.Valid) (G H : Nat)
    (hG : 2≤G) (hH : 2≤H) :
    (normalize (S.word G H) 0).reverse=normalize (S.word G H) 0 ↔ S.StepPal := by
  rw [←S.config_word G H hG hH,normalized_palindrome_iff _ (S.valid_config hv G H)]
  rfl

theorem State.ordinary_palindrome (S : State) (hv : S.Valid) (G H n : Nat)
    (hG : 2≤G) (hH : 2≤H) (hn : pairWord n=S.word G H) :
    Lychrel196.Palindrome (Lychrel196.step n) ↔ S.StepPal := by
  rw [Agent109.Compat.palindrome_eq,Agent109.Compat.step_eq,step_palindrome_iff,hn]
  exact S.normalized_palindrome hv G H hG hH

end PaperIndependentPhases

#print axioms PaperIndependentPhases.State.actual_clock
#print axioms PaperIndependentPhases.State.next_phases
#print axioms PaperIndependentPhases.State.raw_step
#print axioms PaperIndependentPhases.State.ordinary_raw_step
#print axioms PaperIndependentPhases.State.normalized_palindrome
#print axioms PaperIndependentPhases.State.ordinary_palindrome
