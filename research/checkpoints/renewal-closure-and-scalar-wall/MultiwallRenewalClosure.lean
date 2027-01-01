import MultiwallVariableRecharge
import RunCoverCertificate

namespace Fusion196.MultiwallRenewalClosure
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallVariableRecharge
open Fusion196.RunCoverCertificate (Good complete_language_exists)
set_option autoImplicit false
set_option warningAsError true

theorem good_of_safe {w:Word} (h:SafeWord w):Good w:=by
  obtain ⟨x,hx,h9,h11⟩:=h
  exact ⟨⟨x,hx,h9⟩,⟨x,hx,by omega,h11⟩⟩

theorem take_first {a c:Word} {m:Nat} (h:SafePath (m+1) a c):
    ∃b,CompleteStep a b ∧ SafePath m b c:=by
  induction m generalizing c with
  |zero=>
    cases h with
    |snoc h0 hs hGood=>
      cases h0 with
      |nil _ hSafe=>exact ⟨_,hs,SafePath.nil _ hGood⟩
  |succ m ih=>
    cases h with
    |snoc h0 hs hGood=>
      obtain ⟨b,hStep,hTail⟩:=ih h0
      exact ⟨b,hStep,SafePath.snoc hTail hs hGood⟩

theorem variable_path_exists {S:Type} (s0:S) (W:S→Word) (next:S→S)
    (len:S→Nat) (hp:∀s,0<len s)
    (h:∀s,SafePath (len s) (W s) (W (next s))):
    Lychrel196.DecimalLychrelExistence:=by
  let A:Word→Prop:=fun w=>∃s m,SafePath m w (W s)
  apply complete_language_exists A
  · exact ⟨W s0,s0,0,SafePath.nil _ (source_safe (h s0))⟩
  · intro w hw
    obtain ⟨s,m,hm⟩:=hw
    cases m with
    |zero=>
      cases hm with
      |nil _ hs=>
        have he:len s=(len s-1)+1:=by have:=hp s;omega
        have hx:=h s
        rw [he] at hx
        obtain ⟨v,hv,hT⟩:=take_first hx
        exact ⟨v,⟨next s,len s-1,hT⟩,hv⟩
    |succ m=>
      obtain ⟨v,hv,hT⟩:=take_first hm
      exact ⟨v,⟨s,m,hT⟩,hv⟩
  · intro w hw
    obtain ⟨s,m,hm⟩:=hw
    exact good_of_safe (source_safe hm)

def source (k u v:Nat):Word:=
  Fusion196.MultiwallTimerData.seed (15+u) (6*k+13) (15+v) (3*k+7)
def target (k u v:Nat):Word:=
  ⟨Fusion196.MultiwallRecharge.A139++List.replicate (u+6*k+48) 18++
    Fusion196.MultiwallRecharge.M139++List.replicate (v+6*k+50) 0++
    Fusion196.MultiwallRecharge.S139,some 2⟩

/-- The exact remaining cap-reset obligation, arbitrary variable duration
and arbitrary parameter map. A single valid parameter triple and a closed
family of such resets would finish decimal existence. -/
theorem reset_implies_existence
    (next:Nat×Nat×Nat→Nat×Nat×Nat) (len:Nat×Nat×Nat→Nat)
    (hReset:∀k u v,SafePath (len (k,u,v)) (target k u v)
      (source (next (k,u,v)).1 (next (k,u,v)).2.1 (next (k,u,v)).2.2)):
    Lychrel196.DecimalLychrelExistence:=by
  let W:Nat×Nat×Nat→Word:=fun s=>source s.1 s.2.1 s.2.2
  let duration:Nat×Nat×Nat→Nat:=fun s=>24*s.1+187+len s
  apply variable_path_exists (0,0,0) W next duration (by intro s;dsimp [duration];omega)
  intro s
  rcases s with ⟨k,u,v⟩
  exact append (variable_recharge k u v) (hReset k u v)

#print axioms variable_path_exists
#print axioms reset_implies_existence
end Fusion196.MultiwallRenewalClosure
