import P196.PeriodicCarryStructure.IndependentPhases.Model

/-! Literal trims for the independent-phase checker. All four strip lengths
are allowed, including nonmaximal choices. -/

namespace PaperIndependentPhases

open Agent109 PaperMultiBand

structure Trim where
  j : Nat
  left : Nat
  right : Nat
  center : Nat
  deriving DecidableEq, Repr, Inhabited

def Link (S T : State) (u : Trim) : Prop :=
  T.a=phase S.a ∧ T.b=phase S.b ∧
  rawExterior S.a S.B S.gamma=T.B++List.replicate u.j (phase S.a) ∧
  rawInterior S.a S.b S.A S.gamma=
    List.replicate u.left (phase S.a)++T.A++List.replicate u.right (phase S.b) ∧
  rawCenter S.b S.C S.gamma=
    List.replicate u.center (phase S.b)++T.C++List.replicate u.center (phase S.b)

instance (S T : State) (u : Trim) : Decidable (Link S T u) := by unfold Link; infer_instance

def nextG (S : State) (u : Trim) (G : Nat) : Nat := G+S.gamma+u.j+u.left-2
def nextH (S : State) (u : Trim) (H : Nat) : Nat := H+S.gamma+u.right+u.center-2

theorem Link.config_step (S T : State) (u : Trim) (h : Link S T u)
    (G H G' H' : Nat) (hG : 2≤G) (hH : 2≤H) (hG' : 2≤G') (hH' : 2≤H')
    (hg : G'=nextG S u G) (hh : H'=nextH S u H) :
    (S.config G H).Step (T.config G' H') := by
  obtain ⟨ha,hb,hB,hA,hC⟩:=h
  have hinner : CoreTrim S.gamma S.C T.C S.a
      [⟨S.A,S.b,H-2⟩] [⟨T.A,T.b,H'-2⟩] u.left := by
    apply CoreTrim.layer S.a u.left u.right u.center
      ⟨S.A,S.b,H-2⟩ ⟨T.A,T.b,H'-2⟩ [] [] hA hb
    · dsimp only
      dsimp only [nextH] at hh
      omega
    · exact CoreTrim.center S.b u.center hC
  refine ⟨u.j,u.left,hB,ha,?_,hinner⟩
  change G'-2+2=G-2+S.gamma+u.j+u.left
  dsimp only [nextG] at hg
  omega

theorem Link.ordinary_step (S T : State) (u : Trim) (h : Link S T u) (hv : S.Valid)
    (G H G' H' n : Nat) (hG : 2≤G) (hH : 2≤H) (hG' : 2≤G') (hH' : 2≤H')
    (hg : G'=nextG S u G) (hh : H'=nextH S u H)
    (hn : pairWord n=S.word G H) :
    pairWord (Lychrel196.step n)=T.word G' H' := by
  have hs:=Link.config_step S T u h G H G' H' hG hH hG' hH' hg hh
  have he:=ordinary_legal_step n (S.config G H).first (S.config G H).rest S.C
    (T.config G' H').first (T.config G' H').rest T.C
    (S.valid_config hv G H).1 hv.2.2.2.2 hs
    (by rw [←S.config_word G H hG hH] at hn; exact hn)
  change pairWord (Lychrel196.step n)=(T.config G' H').word at he
  rwa [T.config_word G' H' hG' hH'] at he

def LocalOK (S T : State) (u : Trim) (ell eta ell' eta' : Nat) : Prop :=
  S.Valid ∧ Link S T u ∧ ¬S.StepPal ∧ 2≤ell ∧ 2≤eta ∧
  ell'+2≤ell+S.gamma+u.j+u.left ∧ eta'+2≤eta+S.gamma+u.right+u.center

instance (S T : State) (u : Trim) (ell eta ell' eta' : Nat) :
    Decidable (LocalOK S T u ell eta ell' eta') := by unfold LocalOK; infer_instance

theorem local_guard_propagation (S T : State) (u : Trim) (ell eta ell' eta' G H : Nat)
    (h : LocalOK S T u ell eta ell' eta') (hG : ell≤G) (hH : eta≤H) :
    ell'≤nextG S u G ∧ eta'≤nextH S u H := by
  obtain ⟨_,_,_,_,_,hg,hh⟩:=h
  dsimp only [nextG,nextH]
  constructor <;> omega

end PaperIndependentPhases

#print axioms PaperIndependentPhases.Link.config_step
#print axioms PaperIndependentPhases.Link.ordinary_step
#print axioms PaperIndependentPhases.local_guard_propagation
