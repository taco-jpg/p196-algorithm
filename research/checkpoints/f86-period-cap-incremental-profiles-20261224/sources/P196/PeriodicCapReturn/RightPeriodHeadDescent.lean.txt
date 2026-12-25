import P196.PeriodicCapReturn.RightSpatialCutTransport
import P196.PeriodicCapReturn.Width

/-! One-cell physical peeling and width descent at an arbitrary positive
period divisible by228. The clock condition transports only prescribed bulk
cells at the true last-to-first edge. Actual cap rows keep the full period.
Head forcing and, in the final adapter, minimum width remain explicit.
This source is uncompiled; no numerical certificate or cap exclusion is supplied. -/
namespace PeriodicCapReturn.RightPeriodHeadDescent
open N228SpatialThreeBulk RightBulkWordPeel RightSpatialCutTransport
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cell_mod_period (period t s : Nat) (hclock : period%228=0) :
    cell (t%period) s=cell t s := by
  have hd : 114∣period :=
    Nat.dvd_trans (by decide : 114∣228) (Nat.dvd_of_mod_eq_zero hclock)
  have hm : (t%period)%114=t%114 := Nat.mod_mod_of_dvd t hd
  simp only [cell,hm]

/-- Changing the integer representative of the spatial cut leaves the
complete original cap predicate unchanged, for the same actual period. -/
theorem right_caps_cut_congr_period (period : Nat)
    (R : Nat → List Nat) (s r : Nat) (hc : s%3=r%3) :
    RightCaps period (fun t=>tile t s) R ↔
      RightCaps period (fun t=>tile t r) R := by
  simp only [RightCaps,PeriodicCapGluing.ResetTiles.rightFrameAt,
    tile,PeriodicCapGluing.ResetTile.lowPort,
    PeriodicCapGluing.ResetTile.lastDigit,PeriodicCapGluing.ResetTile.highPort,
    word,cell,Nat.add_mod,Nat.mod_mod,hc]

def BulkHeadPeriod (period s : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t<period → R t=cell t s::(R t).tail

/-- The full physical edge, including its actual reverse exit and prefix
guard, is inherited from right_cell_peel. At the closing edge only the
prescribed cell is reduced modulo the period; the successor cap is R0. -/
theorem right_caps_peel_cell_period (period s : Nat) (hp : 0<period)
    (hclock : period%228=0) (R : Nat → List Nat)
    (h : RightCaps period (fun t=>tile t s) R)
    (hhead : BulkHeadPeriod period s R) :
    RightCaps period (fun t=>tile t (s+1)) (peelCell R) := by
  intro t ht
  have hcur := hhead t ht
  have hn := hhead ((t+1)%period) (Nat.mod_lt _ hp)
  rw [cell_mod_period period (t+1) s hclock] at hn
  have he := h t ht
  change Accept (rightFrameAt t s) (word t s++R t)
    (word (t+1) s++R ((t+1)%period)) at he
  rw [hcur,hn] at he
  exact right_cell_peel t s (peelCell R t) (peelCell R ((t+1)%period)) he

theorem peel_cell_length_period (period s : Nat) (R : Nat → List Nat)
    (hhead : BulkHeadPeriod period s R) (t : Nat) (ht : t<period) :
    (peelCell R t).length+1=(R t).length := by
  have he := congrArg List.length (hhead t ht)
  simp only [List.length_cons] at he
  exact he.symm

/-- All-cut physical head forcing is sufficient for strict width descent
at the fixed specified period. Each step changes the spatial cut by one.
No smaller temporal return and no identification of different laps occur. -/
theorem no_caps_of_physical_head_forcing_period (period : Nat)
    (hp : 0<period) (hclock : period%228=0)
    (hforce : ∀ (s : Fin 3) (R : Nat → List Nat),
      RightCaps period (fun t=>tile t s.val) R →
      BulkHeadPeriod period s.val R) :
    ∀ (s : Fin 3) (R : Nat → List Nat),
      ¬RightCaps period (fun t=>tile t s.val) R := by
  have hall : ∀ n, ∀ (s : Fin 3) (R : Nat → List Nat),
      (R 0).length=n → ¬RightCaps period (fun t=>tile t s.val) R := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s R hn h
      have hh := hforce s R h
      have hpeel := right_caps_peel_cell_period period s.val hp hclock R h hh
      have hl := peel_cell_length_period period s.val R hh 0 hp
      let s' : Fin 3 := ⟨(s.val+1)%3,Nat.mod_lt _ (by decide)⟩
      have hc : (s.val+1)%3=s'.val%3 := by
        simp only [s',Nat.mod_mod]
      have hpeel' := (right_caps_cut_congr_period period
        (peelCell R) (s.val+1) s'.val hc).mp hpeel
      have hlt : (peelCell R 0).length<n := by omega
      exact ih _ hlt s' (peelCell R) rfl hpeel'
  intro s R
  exact hall (R 0).length s R rfl

/-- Adapter for a separate minimum-width theorem and a separate physical
head-forcing theorem. Both premises remain visible, and neither is supplied
by this module. Generic accepted width preservation rules out empty rows. -/
theorem no_caps_of_width_and_head_forcing_period (period : Nat)
    (hp : 0<period) (hclock : period%228=0)
    (hwidth : ∀ (s : Fin 3) (R : Nat → List Nat),
      RightCaps period (fun t=>tile t s.val) R → 5≤(R 0).length)
    (hforce : ∀ (s : Fin 3) (R : Nat → List Nat),
      RightCaps period (fun t=>tile t s.val) R → 5≤(R 0).length →
      ∀ t, t<period → (R t).headD 0=cell t s.val) :
    ∀ (s : Fin 3) (R : Nat → List Nat),
      ¬RightCaps period (fun t=>tile t s.val) R := by
  apply no_caps_of_physical_head_forcing_period period hp hclock
  intro s R h t ht
  have hw := hwidth s R h
  have hh := hforce s R h hw t ht
  have he := Dynamics.right_caps_constant_width period (fun u=>tile u s.val)
    (fun _=>rfl) R h t ht
  change R t=cell t s.val::(R t).tail
  cases hz : R t with
  | nil =>
      simp only [hz,List.length_nil] at he
      omega
  | cons a A =>
      rw [hz] at hh
      change a=cell t s.val at hh
      simp only [hz,List.tail_cons,hh]

#print axioms cell_mod_period
#print axioms right_caps_cut_congr_period
#print axioms right_caps_peel_cell_period
#print axioms peel_cell_length_period
#print axioms no_caps_of_physical_head_forcing_period
#print axioms no_caps_of_width_and_head_forcing_period
end PeriodicCapReturn.RightPeriodHeadDescent
