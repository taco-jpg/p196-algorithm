import StrictGFMaskLanguage
namespace Fusion196.StrictGFMaskLanguage
open Agent107.FoldedTransducer Fusion196.StrictGFMaskCertificate
set_option autoImplicit false
set_option warningAsError true

/-- Subset simulation permits a smaller target-state set than the complete
image. This is the direct finite Boolean synthesis criterion. -/
def Simulation (M N:Mask) (R:Nat→List Nat→Prop):Prop:=
  (∀s,s∈M.starts→∃U,R s U∧∀j,j∈U→j∈N.starts) ∧
  (∀e U,e∈M.arcs→R e.src U→∃V,R e.dst V∧
    ∀j,j∈V→j∈advance N U e.output) ∧
  (∀e U,e∈M.ends→R e.src U→∃s,s∈U∧∃v,Read N s ⟨e.extra,e.output⟩ v)

theorem simulation_aux (M N:Mask) (R:Nat→List Nat→Prop)
    (h:Simulation M N R) {s:Nat}{u v:Word} (hr:Read M s u v):
    ∀U,R s U→∃j,j∈U∧∃w,Read N j v w:=by
  induction hr with
  |stop e he=>exact fun U hR=>h.2.2 e U he hR
  |cons e he ht ih=>
    intro U hR
    obtain ⟨V,hV,hsub⟩:=h.2.1 e U he hR
    obtain ⟨j,hj,w,hw⟩:=ih V hV
    obtain ⟨f,hf,hfU,hfd,hfi⟩:=advance_sound N U e.output j (hsub j hj)
    rw [←hfd] at hw
    have hn:=Read.cons f hf hw
    rw [hfi] at hn
    exact ⟨f.src,hfU,_,hn⟩

theorem simulation (M N:Mask) (R:Nat→List Nat→Prop)
    (h:Simulation M N R) {s:Nat}{u v:Word}(hs:s∈M.starts)(hr:Read M s u v):
    Accept N v:=by
  obtain ⟨U,hU,hsub⟩:=h.1 s hs
  obtain ⟨j,hj,w,hw⟩:=simulation_aux M N R h hr U hU
  exact ⟨j,hsub j hj,w,hw⟩

theorem mask_simulation_exists (M:Fin 4→Mask)(R:Fin 4→Nat→List Nat→Prop)
    (hSound:∀p,Sound p (M p))
    (hSim:∀p,Simulation (M p) (M (next p)) (R p))
    (hNon:∃p u,Accept (M p) u):
    Lychrel196.DecimalLychrelExistence :=by
  apply StrictGFMaskCertificate.existence (fun p u=>Accept (M p) u) hNon
  intro p u hu
  obtain ⟨s,hs,v,hr⟩:=hu
  exact ⟨v,simulation (M p) (M (next p)) (R p) (hSim p) hs hr,
    read_macro p (M p) (hSound p) hs hr⟩

#print axioms simulation
#print axioms mask_simulation_exists
end Fusion196.StrictGFMaskLanguage
