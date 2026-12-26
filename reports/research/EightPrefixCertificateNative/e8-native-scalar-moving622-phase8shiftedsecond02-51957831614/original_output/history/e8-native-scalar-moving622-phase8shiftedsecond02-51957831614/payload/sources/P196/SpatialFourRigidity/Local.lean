import P196.SpatialFourRigidity.Certificate0
import P196.SpatialFourRigidity.Certificate1
import P196.SpatialFourRigidity.Certificate2
import P196.SpatialFourRigidity.Certificate3
import P196.SpatialFourRigidity.Certificate4
import P196.SpatialFourRigidity.Certificate5
import P196.SpatialFourRigidity.Certificate6
import P196.SpatialFourRigidity.Certificate7

namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_bad : ∀ p : Phase, ∀ z x : Fin 19, ∀ a : Fin 2,
    Valid p ⟨z.val,x.val,a.val⟩ →
    x.val≠wave (p.val+6) →
    0<rank p ⟨z.val,x.val,a.val⟩ ∧ rank p ⟨z.val,x.val,a.val⟩≤3 := by
  decide +kernel

private theorem checked_edges : ∀ p : Phase, ∀ z x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid p s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ p s d.val,nextX p s,b.val⟩
    Valid (next p) u → RankEdge p s u := by
  intro p
  have hp := p.isLt
  have hc : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 ∨ p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 := by omega
  rcases hc with hc|hc|hc|hc|hc|hc|hc|hc
  · have he : p=(0 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_0
  · have he : p=(1 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_1
  · have he : p=(2 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_2
  · have he : p=(3 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_3
  · have he : p=(4 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_4
  · have he : p=(5 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_5
  · have he : p=(6 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_6
  · have he : p=(7 : Phase) := Fin.ext hc
    rw [he]
    exact checked_edges_7

theorem bad_rank (p : Phase) (s : State) (hv : Valid p s)
    (hb : s.x≠wave (p.val+6)) : 0<rank p s ∧ rank p s≤3 := by
  exact checked_bad p ⟨s.z,by have h:=hv.1; omega⟩
    ⟨s.x,by have h:=hv.2.1; omega⟩ ⟨s.a,by have h:=hv.2.2.1; omega⟩ hv hb

theorem edge_rank (p : Phase) (s u : State) (h : Edge p s u) :
    RankEdge p s u := by
  obtain ⟨hs,hu,d,hd,hx,hz⟩ := h
  have he := checked_edges p ⟨s.z,by have h:=hs.1; omega⟩
    ⟨s.x,by have h:=hs.2.1; omega⟩ ⟨s.a,by have h:=hs.2.2.1; omega⟩
    hs ⟨d,hd⟩ ⟨u.a,by have h:=hu.2.2.1; omega⟩
  have hs' : (⟨s.z,s.x,s.a⟩ : State)=s := by cases s; rfl
  have hu' : (⟨nextZ p s d,nextX p s,u.a⟩ : State)=u := by cases u; simp_all
  simpa only [hs',hu'] using he (by simpa only [hs',hu'] using hu)

/-- Seven consecutive actual local states already determine the middle
predecessor coefficient. No temporal return or periodicity of the unknown
columns is assumed. -/
theorem center_forced (P : Nat → Phase) (S : Nat → State)
    (hp : ∀ i, i<6 → P (i+1)=next (P i))
    (hv : ∀ i, i≤6 → Valid (P i) (S i))
    (he : ∀ i, i<6 → Edge (P i) (S i) (S (i+1))) :
    (S 3).x=wave ((P 3).val+6) := by
  have noRank : ∀ n i, n≤i → i+n≤6 →
      0<rank (P i) (S i) → rank (P i) (S i)≤n → False := by
    intro n
    induction n with
    | zero => intro i hl hr hp hn; omega
    | succ n ih =>
      intro i hl hr hpos hbound
      by_cases ho : outgoing (P i) (S i)
      · have hstep := (edge_rank (P i) (S i) (S (i+1)) (he i (by omega))).1 hpos ho
        rw [← hp i (by omega)] at hstep
        exact ih (i+1) (by omega) (by omega) hstep.1 (by omega)
      · have hi : i-1+1=i := by omega
        have hstep := (edge_rank (P (i-1)) (S (i-1)) (S ((i-1)+1))
          (he (i-1) (by omega))).2
        rw [← hp (i-1) (by omega),hi] at hstep
        have hh := hstep hpos ho
        exact ih (i-1) (by omega) (by omega) hh.1 (by omega)
  apply Decidable.byContradiction
  intro hn
  have hr := bad_rank (P 3) (S 3) (hv 3 (by decide)) hn
  exact noRank 3 3 (by decide) (by decide) hr.1 hr.2

#print axioms bad_rank
#print axioms edge_rank
#print axioms center_forced
end SpatialFourRigidity

