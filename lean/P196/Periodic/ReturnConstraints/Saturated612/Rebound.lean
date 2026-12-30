import P196.Certificates.Returns.ThresholdSynthesis.BoundSynthesis
import P196.Bands.MultiBand.MultiBand.WordBridge

/-! A common physical cut is obtained from the unchanged accepted checker
by adding one uniform outer reserve. Every ordinary iterate is represented
at its exact cyclic phase, including zero-growth returns. -/

namespace PaperSaturated612

open Agent109 Agent109.Cert Agent208.CertificateBounds PaperMultiBand

def exteriorMaximum : List State → Nat
  | [] => 0
  | s::ss => max s.B.length (exteriorMaximum ss)

theorem exterior_le_maximum (ss : List State) (s : State) (hs : s∈ss) :
    s.B.length≤exteriorMaximum ss := by
  induction ss with
  | nil => simp at hs
  | cons t ss ih =>
      rcases List.mem_cons.mp hs with rfl|hs
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hs) (Nat.le_max_right _ _)

def fixedCut (cert : Certificate) : Nat := exteriorMaximum cert.states+2

theorem exterior_before_cut (cert : Certificate) (i : Nat) (hi : i<cert.P) :
    (cert.st i).B.length+2≤fixedCut cert := by
  have hm : cert.st i∈cert.states := by
    simp only [Certificate.st,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact List.getElem_mem hi
  have h:=exterior_le_maximum cert.states (cert.st i) hm
  unfold fixedCut
  omega

def rebound (cert : Certificate) : Certificate :=
  withBounds cert (fun i=>(cert.lk i).lo+fixedCut cert+1) (fun i=>(cert.lk i).lo')

theorem rebound_valid (cert : Certificate) (hv : Valid cert) : Valid (rebound cert) := by
  refine ⟨hv.1,?_⟩
  intro i hi
  have hn : (i+1)%cert.P<cert.P := Nat.mod_lt _ hv.1
  simp only [rebound,withBounds_P,withBounds_st] at hi ⊢
  rw [withBounds_lk cert _ _ i hi,withBounds_lk cert _ _ _ hn]
  obtain ⟨hc,hB,hA,hC,hphase,hBr,hAr,hCr,hpal,hg,hh,hge,hhe⟩:=hv.2 i hi
  refine ⟨hc,hB,hA,hC,hphase,hBr,hAr,hCr,hpal,?_,hh,?_,hhe⟩ <;> dsimp only <;> omega

theorem rebound_accepted (cert : Certificate) (hc : check cert=true) :
    check (rebound cert)=true := check_of_valid _ (rebound_valid cert (check_sound cert hc))

def TemplateAt (cert : Certificate) (i n : Nat) : Prop :=
  ∃ G H,pairWord n=template (cert.st i).c (cert.st i).B (cert.st i).A (cert.st i).C G H ∧
    (cert.lk i).lo≤G ∧ (cert.lk i).lo'≤H

theorem template_at_step (cert : Certificate) (hv : Valid cert) (i n : Nat)
    (hi : i<cert.P) (hr : TemplateAt cert i n) :
    TemplateAt cert ((i+1)%cert.P) (step n) := by
  obtain ⟨G,H,hn,hG,hH⟩:=hr
  obtain ⟨hc,hB,hA,hC,hphase,hBr,hAr,hCr,_,hg,hh,hge,hhe⟩:=hv.2 i hi
  obtain ⟨g,rfl⟩ : ∃ g,G=g+2 := ⟨G-2,by omega⟩
  obtain ⟨h,rfl⟩ : ∃ h,H=h+2 := ⟨H-2,by omega⟩
  have hs:=actual_template_step n _ _ _ _ g h hc hB hA hC hn
  rw [hphase,hBr,hAr,hCr,template_trim] at hs
  refine ⟨_,_,hs,?_,?_⟩ <;> unfold gam at hge hhe <;> omega

theorem template_at_orbit (cert : Certificate) (hv : Valid cert) (n : Nat)
    (h0 : TemplateAt cert 0 n) (t : Nat) : TemplateAt cert (t%cert.P) (orbit n t) := by
  induction t with
  | zero => simpa only [orbit,Nat.zero_mod] using h0
  | succ t ih =>
      have hs:=template_at_step cert hv (t%cert.P) (orbit n t) (Nat.mod_lt _ hv.1) ih
      have he : ((t%cert.P)+1)%cert.P=(t+1)%cert.P := by simp [Nat.add_mod]
      simpa only [he,orbit] using hs

theorem realized_start (cert : Certificate) (hc : check cert=true) :
    ∃ n,TemplateAt cert 0 n := by
  have hv:=check_sound cert hc
  obtain ⟨K,M,hC,hM,he,hB⟩:=P196.Certificates.Returns.CertificateToLychrel.Admissibility.automatic_admissibility cert hc
  have hs:=hv.2 0 hv.1
  have hg : 2≤(cert.lk 0).lo := hs.2.2.2.2.2.2.2.2.2.1
  have hCm : Mirr (cert.st 0).C := by rw [hC]; exact mirr_of_split K M hM he
  obtain ⟨n,hn⟩:=template_realized (cert.st 0).c (cert.st 0).B (cert.st 0).A
    (cert.st 0).C (cert.lk 0).lo (cert.lk 0).lo' hs.1 (by omega) hs.2.1
      hs.2.2.1 hs.2.2.2.1 hCm hB
  exact ⟨n,_,_,hn,Nat.le_refl _,Nat.le_refl _⟩

theorem template_outer_column (c G H i : Nat) (B A C : Word)
    (hl : B.length≤i) (hu : i<B.length+G) :
    column (template c B A C G H) i=c := by
  unfold column template
  simp only [List.append_assoc]
  rw [List.getElem?_append_right hl]
  rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
  simp [List.getElem?_replicate,show i-B.length<G by omega]

theorem represented_cut (cert : Certificate) (hv : Valid cert) (i n : Nat)
    (hi : i<cert.P) (hr : TemplateAt (rebound cert) i n) :
    fixedCut cert<(pairWord n).length ∧
      column (pairWord n) (fixedCut cert-1)=(cert.st i).c ∧
      column (pairWord n) (fixedCut cert)=(cert.st i).c := by
  obtain ⟨G,H,hn,hG,hH⟩:=hr
  have hb:=exterior_before_cut cert i hi
  have hg : fixedCut cert<G := by
    unfold rebound at hG
    rw [withBounds_lk cert _ _ i hi] at hG
    dsimp only at hG
    omega
  change pairWord n=template (cert.st i).c (cert.st i).B (cert.st i).A (cert.st i).C G H at hn
  refine ⟨?_,?_,?_⟩
  · have hh:=congrArg List.length hn
    simp only [template,List.length_append,List.length_replicate,List.length_reverse] at hh
    omega
  · rw [hn]
    exact template_outer_column _ _ _ _ _ _ _ (by omega) (by omega)
  · rw [hn]
    exact template_outer_column _ _ _ _ _ _ _ (by omega) (by omega)

theorem common_fixed_cut (cert : Certificate) (hc : check cert=true) :
    ∃ n,∀ t,fixedCut cert<(pairWord (orbit n t)).length ∧
      column (pairWord (orbit n t)) (fixedCut cert-1)=(cert.st (t%cert.P)).c ∧
      column (pairWord (orbit n t)) (fixedCut cert)=(cert.st (t%cert.P)).c ∧
      TemplateAt (rebound cert) (t%cert.P) (orbit n t) := by
  have hv:=check_sound cert hc
  have hr:=rebound_valid cert hv
  obtain ⟨n,hn⟩:=realized_start (rebound cert) (rebound_accepted cert hc)
  refine ⟨n,?_⟩
  intro t
  have ht:=template_at_orbit (rebound cert) hr n hn t
  have hh:=represented_cut cert hv _ _ (Nat.mod_lt _ hv.1) ht
  exact ⟨hh.1,hh.2.1,hh.2.2,ht⟩

end PaperSaturated612

#print axioms PaperSaturated612.rebound_accepted
#print axioms PaperSaturated612.template_at_orbit
#print axioms PaperSaturated612.realized_start
#print axioms PaperSaturated612.common_fixed_cut
