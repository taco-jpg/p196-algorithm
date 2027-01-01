import Std
namespace Fusion196.VirtualPeriodicObstruction

theorem width_crossing (L g : Nat → Nat) (N t : Nat)
    (hstep:∀u,L (u+1)=L u+g u) (hg:∀u,g u≤1)
    (hstart:L 0≤N) (hend:N<L t) : ∃u,L u=N∧g u=1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h:N<L t
    · exact ih h
    · have he:=hstep t
      have hb:=hg t
      refine ⟨t,?_⟩
      omega

theorem no_unbounded_periodic_virtual_carry (p : Nat) (hp:0<p)
    (L g e : Nat → Nat) (l h : Nat → Nat → Nat)
    (hstep:∀t,L (t+1)=L t+g t) (hg:∀t,g t≤1)
    (hunbounded:∀N,∃t,N<L t)
    (hperiod:∀t k,l t (k*p)=l t 0∧h t (k*p)=h t 0)
    (hleft:∀t,l t 0+h t (L t)=e t)
    (hright:∀t,l t (L t)+h t 0=e t+g t) : False := by
  let N:=(L 0+1)*p
  have hN:L 0≤N:=by
    have hb:=Nat.mul_le_mul_left (L 0+1) (show 1≤p by omega)
    dsimp[N] at *
    omega
  obtain ⟨t,ht⟩:=hunbounded N
  obtain ⟨u,hu,hg1⟩:=width_crossing L g N t hstep hg hN ht
  have hp0:=hperiod u (L 0+1)
  change l u N=l u 0∧h u N=h u 0 at hp0
  have hl:=hleft u
  have hr:=hright u
  rw[hu,hp0.2] at hl
  rw[hu,hp0.1,hg1] at hr
  omega

end Fusion196.VirtualPeriodicObstruction
