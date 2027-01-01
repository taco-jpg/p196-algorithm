import StrictGFMaskCertificate
namespace Fusion196.StrictGFMaskPortAgreement
open Agent107.FoldedTransducer Fusion196.StrictGFMaskCertificate Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true

def Agree (s t:Port):Prop :=
  s.g.low=t.g.low ∧ s.g.overflow=t.g.overflow ∧
  (s.g.high=t.g.high→s.g.delay=t.g.delay∧s.f.low=t.f.low)

theorem edge_agree {a b s t:Port}{x y z:Nat}
    (h:Agree a b)(ha:Edge a s x y)(hb:Edge b t x z):Agree s t:=by
  obtain ⟨hl,ho,hh⟩:=h
  have hsg:=ha.1.2.2.2.2
  have htg:=hb.1.2.2.2.2
  have hsf:=ha.2.1.2.2.2.2
  have htf:=hb.2.1.2.2.2.2
  have hsl:=congrArg State.low hsg
  have htl:=congrArg State.low htg
  have hso:=congrArg State.overflow hsg
  have hto:=congrArg State.overflow htg
  have hsd:=congrArg State.delay hsg
  have htd:=congrArg State.delay htg
  have hsfl:=congrArg State.low hsf
  have htfl:=congrArg State.low htf
  simp only [nextState] at hsl htl hso hto hsd htd hsfl htfl
  refine ⟨by rw [hsl,htl,hl],by rw [hso,hto,ho],?_⟩
  intro hs
  have hab:a.g.high=b.g.high:=by rw [←ha.1.2.2.2.1,←hb.1.2.2.2.1,hs]
  obtain ⟨hd,hf⟩:=hh hab
  have he:emit a.g x s.g.high=emit b.g x t.g.high:=by
    simp only [emit,ho,hl,hs,hd]
  exact ⟨by rw [hsd,htd,ho,hs],by rw [hsfl,htfl,he,hf]⟩

theorem trace_agree {a b s t:Port}{xs ys zs:List Nat}
    (h:Agree a b)(ha:Trace a s xs ys)(hb:Trace b t xs zs):Agree s t:=by
  induction ha generalizing b t zs with
  |nil s=>cases hb;exact h
  |cons he ht ih=>
    cases hb with
    |cons he' ht'=>exact ih (edge_agree h he he') ht'

theorem port_eq {l h d L H l' h' d' L' H':Nat}
    (ha:Agree (port l h d L H) (port l' h' d' L' H'))
    (hh:h=h')(hH:H=H'):
    port l h d L H=port l' h' d' L' H':=by
  have h1:l=l':=ha.1
  have h2:=ha.2.2 hh
  have h3:d=d':=by
    have h5:(Int.ofNat d)=(Int.ofNat d'):=h2.1
    exact Int.ofNat.inj h5
  have h4:L=L':=h2.2
  simp [h1,hh,h3,h4,hH]


theorem walks_trace {a b c d:State}{xs ys zs:List Nat}
    (hg:Walk a b xs ys)(hf:Walk c d ys zs):
    Trace ⟨a,c⟩ ⟨b,d⟩ xs zs:=by
  induction hg generalizing c d zs with
  | nil s=>cases hf;exact Trace.nil _
  | cons he ht ih=>
    cases hf with
    | cons he' ht'=>exact Trace.cons ⟨he,he',rfl⟩ (ih ht')

theorem cap_agree (p:Fin 4)(s t:Port)(hs:Cap p s)(ht:Cap p t):Agree s t:=by
  have h1:Trace ⟨initial 1,initial 0⟩ s (gHead p) (gHead (next p)) :=
    walks_trace hs.1 hs.2
  have h2:Trace ⟨initial 1,initial 0⟩ t (gHead p) (gHead (next p)) :=
    walks_trace ht.1 ht.2
  exact trace_agree ⟨rfl,rfl,fun _=>⟨rfl,rfl⟩⟩ h1 h2

theorem actual_prefix_agree (p:Fin 4){a b s t:Port}{xs ys zs:List Nat}
    (ha:Cap p a)(hb:Cap p b)(h1:Trace a s xs ys)(h2:Trace b t xs zs):Agree s t:=
  trace_agree (cap_agree p a b ha hb) h1 h2

#print axioms actual_prefix_agree

#print axioms edge_agree
#print axioms trace_agree
#print axioms port_eq
end Fusion196.StrictGFMaskPortAgreement
