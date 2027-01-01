import ClockedMultiwallRecharge
import MultiwallTimerData
namespace Fusion196.ClockedVariableRecharge
open Agent107.FoldedTransducer Fusion196.NestedZeroGluing Fusion196.ClockedMultiwallRecharge Fusion196.MultiwallTimerData
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem thick_g : ∀ t:Fin 24,(thickPhase t.val).g=g t.val:=by decide +kernel
theorem thin_g : ∀ t:Fin 48,(thinPhase t.val).g=g t.val:=by decide +kernel
theorem thick_clock (t u v w z:Nat)(ht:t<24):ClockStep (g t) (thickRow t u v w z) (thickRow (t+1) u v w z):=by
  rw [←thick_g ⟨t,ht⟩]
  exact clock_of_valid _ _ _ _ (thick_valid t ht)
theorem thin_clock (t u v:Nat)(ht:t<48):ClockStep (g t) (thinRow t u v) (thinRow (t+1) u v):=by
  rw [←thin_g ⟨t,ht⟩]
  exact clock_of_valid _ _ _ _ (thin_valid t ht)
theorem thick (u v w z:Nat):SafeClockPath (calendar g 0 24)
    (seed (15+u) (19+v) (15+w) (10+z))
    (seed (21+u) (13+v) (21+w) (7+z)):=by
  have h:=safe_of_rows g (fun t=>thickRow t u v w z) 0 24
    (fun t _ ht=>thick_clock t u v w z (by omega))
    (fun t _ ht=>thick_safe_row t u v w z (by omega))
    (fun t _ _=>g_bound t)
  dsimp only at h
  rwa [thick_entry,thick_exit] at h
theorem thin (u v:Nat):SafeClockPath (calendar g 0 48)
    (seed (15+u) 13 (15+v) 7) (seed (27+u) 1 (27+v) 1):=by
  have h:=safe_of_rows g (fun t=>thinRow t u v) 0 48
    (fun t _ ht=>thin_clock t u v (by omega))
    (fun t _ ht=>thin_safe_row t u v (by omega))
    (fun t _ _=>g_bound t)
  dsimp only at h
  rwa [thin_entry,thin_exit] at h
theorem recharge_from_seed (u v:Nat):SafeClockPath (calendar g 0 139)
    (seed (u+9) 1 (v+9) 1)
    ⟨Fusion196.MultiwallRecharge.A139++List.replicate (u+30) 18++
      Fusion196.MultiwallRecharge.M139++List.replicate (v+32) 0++
      Fusion196.MultiwallRecharge.S139,some 2⟩:=by
  have h:=recharge u v
  rw [Fusion196.MultiwallRecharge.entry_shape,Fusion196.MultiwallRecharge.exit_shape] at h
  simpa [seed] using h
theorem source_safe {gs:List Nat}{a b:Word}(h:SafeClockPath gs a b):SafeWord a:=by
  cases h with
  |nil _ h=>exact h
  |cons _ hs _ _=>exact hs
theorem thick_repeat (k u v:Nat):SafeClockPath (calendar g 0 (24*k))
      (seed (15+u) (6*k+13) (15+v) (3*k+7))
      (seed (15+u+6*k) 13 (15+v+6*k) 7):=by
  induction k generalizing u v with
  |zero=>
    simp only [Nat.mul_zero,Nat.add_zero,calendar]
    exact SafeClockPath.nil _ (source_safe (thin u v))
  |succ k ih=>
    have first:=thick u (6*k) v (3*k)
    have later:=ih (u+6) (v+6)
    rw [show 21+u=15+(u+6) by omega,show 21+v=15+(v+6) by omega,
      show 13+6*k=6*k+13 by omega,show 7+3*k=3*k+7 by omega] at first
    have h:=safe_append first later
    rw [show 19+6*k=6*(k+1)+13 by omega,show 10+3*k=3*(k+1)+7 by omega,
      show 15+(u+6)+6*k=15+u+6*(k+1) by omega,
      show 15+(v+6)+6*k=15+v+6*(k+1) by omega,←cal24_prepend] at h
    exact h
theorem cal48_139:calendar g 0 187=calendar g 0 48++calendar g 0 139:=by decide +kernel
theorem variable_path (k u v:Nat):SafeClockPath (calendar g 0 (24*k+187))
      (seed (15+u) (6*k+13) (15+v) (3*k+7))
      ⟨Fusion196.MultiwallRecharge.A139++List.replicate (u+6*k+48) 18++
        Fusion196.MultiwallRecharge.M139++List.replicate (v+6*k+50) 0++
        Fusion196.MultiwallRecharge.S139,some 2⟩:=by
  have h1:=thick_repeat k u v
  have h2:=thin (u+6*k) (v+6*k)
  rw [show 15+(u+6*k)=15+u+6*k by omega,
    show 15+(v+6*k)=15+v+6*k by omega] at h2
  have h3:=recharge_from_seed (u+6*k+18) (v+6*k+18)
  rw [show u+6*k+18+9=27+(u+6*k) by omega,
    show v+6*k+18+9=27+(v+6*k) by omega,
    show u+6*k+18+30=u+6*k+48 by omega,
    show v+6*k+18+32=v+6*k+50 by omega] at h3
  have h:=safe_append h1 (safe_append h2 h3)
  rw [←cal48_139,←cal24_add] at h
  exact h
#print axioms variable_path
end Fusion196.ClockedVariableRecharge
