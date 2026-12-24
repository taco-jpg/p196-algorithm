import P196.Certificates.Returns.SignedPadding.Links
import P196.Certificates.ReturnTemplates.TemplateReframe

/-! The finite signed-padding checker of REPORT_218 section 4. Its guards
are the displayed natural inequalities, on the original state representatives. -/

namespace PaperSignedCycleSoundness

open Agent109 Agent109.Cert PaperSignedPadding

structure GuardedLink where
  left : Vector
  right : Vector
  lo : Nat
  lo' : Nat
  deriving DecidableEq, Repr

instance : Inhabited GuardedLink := ⟨⟨zero,zero,0,0⟩⟩

structure GuardedCertificate where
  states : List State
  links : List GuardedLink
  deriving Repr

def GuardedCertificate.P (cert : GuardedCertificate) : Nat := cert.states.length
def GuardedCertificate.st (cert : GuardedCertificate) (i : Nat) : State :=
  cert.states.getD i default
def GuardedCertificate.lk (cert : GuardedCertificate) (i : Nat) : GuardedLink :=
  cert.links.getD i default

/-- Precisely (R), including its phase update. The four padding counts on
the raw side and the four counts on the target side are independent. -/
theorem signed_link_iff (s t : State) (p q : Vector) :
    SignedLink s t p q ↔
      tOf s.c+tOf s.c=t.c ∧
      Br s.c s.B s.A s.C++List.replicate p.b t.c=t.B++List.replicate q.b t.c ∧
      List.replicate p.a t.c++Ar s.c s.B s.A s.C++List.replicate p.r (18-t.c)=
        List.replicate q.a t.c++t.A++List.replicate q.r (18-t.c) ∧
      List.replicate p.k (18-t.c)++Cr s.c s.B s.A s.C++List.replicate p.k (18-t.c)=
        List.replicate q.k (18-t.c)++t.C++List.replicate q.k (18-t.c) := by
  constructor
  · intro he
    have hc:=congrArg State.c he
    change tOf s.c+tOf s.c=t.c at hc
    refine ⟨hc,?_,?_,?_⟩
    · simpa only [pad,raw,hc] using congrArg State.B he
    · simpa only [pad,raw,hc] using congrArg State.A he
    · simpa only [pad,raw,hc] using congrArg State.C he
  · rintro ⟨hc,hB,hA,hC⟩
    apply state_ext
    · exact hc
    · simpa only [pad,raw,hc] using hB
    · simpa only [pad,raw,hc] using hA
    · simpa only [pad,raw,hc] using hC

/-- The source's two nonnegative-remainder guards and two next-bound guards
are retained separately; natural subtraction is not used as a substitute. -/
def GuardedLocal (s t : State) (L L' : GuardedLink) : Prop :=
  Legal s ∧ SignedLink s t L.left L.right ∧ ¬ StepPal s.c s.B s.A s.C ∧
  2≤L.lo ∧ 2≤L.lo' ∧
  2+L.left.b+L.left.a≤L.lo+gam s ∧
  2+L.left.r+L.left.k≤L.lo'+gam s ∧
  L'.lo+2+L.left.b+L.left.a≤L.lo+gam s+L.right.b+L.right.a ∧
  L'.lo'+2+L.left.r+L.left.k≤L.lo'+gam s+L.right.r+L.right.k

instance (s t : State) (L L' : GuardedLink) : Decidable (GuardedLocal s t L L') := by
  unfold GuardedLocal Legal SignedLink
  exact inferInstance

def Valid (cert : GuardedCertificate) : Prop :=
  0<cert.P ∧ ∀ i,i<cert.P →
    GuardedLocal (cert.st i) (cert.st ((i+1)%cert.P))
      (cert.lk i) (cert.lk ((i+1)%cert.P))

def check (cert : GuardedCertificate) : Bool :=
  decide (0<cert.P) && (List.range cert.P).all (fun i=>
    decide (GuardedLocal (cert.st i) (cert.st ((i+1)%cert.P))
      (cert.lk i) (cert.lk ((i+1)%cert.P))))

theorem check_iff (cert : GuardedCertificate) : check cert=true ↔ Valid cert := by
  simp only [check,Valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem check_sound (cert : GuardedCertificate) (hc : check cert=true) : Valid cert :=
  (check_iff cert).mp hc

/-- Only the original state's fields are used by `Agent109.Cert.Admissible0`.
No new center or exterior admissibility predicate is introduced. -/
def stateCertificate (cert : GuardedCertificate) : Agent109.Cert.Certificate :=
  ⟨cert.states,[]⟩

theorem stateCertificate_st (cert : GuardedCertificate) (i : Nat) :
    (stateCertificate cert).st i=cert.st i := rfl

end PaperSignedCycleSoundness

#print axioms PaperSignedCycleSoundness.signed_link_iff
#print axioms PaperSignedCycleSoundness.check_iff
#print axioms PaperSignedCycleSoundness.check_sound
