import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Basic
import P196.Boundaries.UniformCaps.UniformCapGluing.LeftTail

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Full shifted moving acceptance supplies the exact next tail value. -/
theorem shifted_moving_accept_tail (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat)
    (u x c d x' : Nat)
    (hl : f.lowIn≤1) (hc : c≤1)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (hhi : f.highIn=c)
    (hL0 : f.lowHead0=[d]) (hL1 : f.lowHead1=[d])
    (hH0 : f.highLeft0.length=1) (hH1 : f.highLeft1.length=1)
    (hR0 : f.highRight0=[]) (hR1 : f.highRight1=[])
    (hTL : f.targetLeft.length=1) (hTR : f.targetRight=[])
    (hcap : Accept f (P++[x,u,u]) (Z++[x',d+d,d+d])) :
    x'=(u+(x+exitCarry P f.lowIn)/10)%10+(x+c)%10 := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  let H := if exitCarry (P++[x,u,u]).reverse c=0 then f.highLeft0 else f.highLeft1
  have hlen : H.length=1 := by dsimp [H]; split <;> assumption
  obtain ⟨p,hp'⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hTL
  have hw := hcap.2.2.1
  simp only [frameWindow,hhi,hL0,hL1,hR0,hR1,ite_self,
    hq,hTR,List.nil_append,List.append_nil,List.singleton_append] at hw
  change window (P++[x,u,u]) f.lowIn c [d] H [] = _ at hw
  rw [hp'] at hw
  exact shifted_moving_tail P Z u x f.lowIn c d p q x' hx hl hc hp hreset hd hw

/-- Full accepted unshifted moving frames, retaining their actual physical
prefix selector, obey the exact temporal equation for the left-cap tail. -/
theorem unshifted_moving_accept_tail (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat)
    (u x c d x' : Nat)
    (hl : f.lowIn≤1) (hc : c≤1)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (hhi : f.highIn=c)
    (hL0 : f.lowHead0=[d]) (hL1 : f.lowHead1=[d])
    (hH0 : f.highLeft0=[]) (hH1 : f.highLeft1=[])
    (hR0 : f.highRight0=[d]) (hR1 : f.highRight1=[d])
    (hTL : f.targetLeft.length=1) (hTR : f.targetRight=[])
    (hcap : Accept f (P++[x,u,u]) (Z++[x',d+d,d+d])) :
    x'=(u+(x+exitCarry P f.lowIn)/10)%10+d := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hTL
  have hw := hcap.2.2.1
  simp only [frameWindow,hhi,hL0,hL1,hH0,hH1,hR0,hR1,ite_self,
    hq,hTR,List.nil_append,List.append_nil,List.singleton_append] at hw
  exact unshifted_moving_tail P Z u x f.lowIn c d q x' hx hl hc hp hreset hd hw

/-- A following row can supply the residue premise; the conclusion pins
both the intermediate last coefficient and its predecessor's actual carry. -/
theorem unshifted_moving_accept_pin (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat)
    (u x c d x' : Nat)
    (hl : f.lowIn≤1) (hc : c≤1)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (hhi : f.highIn=c)
    (hL0 : f.lowHead0=[d]) (hL1 : f.lowHead1=[d])
    (hH0 : f.highLeft0=[]) (hH1 : f.highLeft1=[])
    (hR0 : f.highRight0=[d]) (hR1 : f.highRight1=[d])
    (hTL : f.targetLeft.length=1) (hTR : f.targetRight=[])
    (hcap : Accept f (P++[x,u,u]) (Z++[x',d+d,d+d]))
    (hm : x'%9=(d+d)%9) :
    x'=d+d ∧ (x+exitCarry P f.lowIn)/10=c := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  exact moving_residue_arithmetic u c d x (exitCarry P f.lowIn) x' hx
    (exit_bound P f.lowIn hl hp) hc hreset hd
    (unshifted_moving_accept_tail f P Z u x c d x' hl hc hreset hd hhi
      hL0 hL1 hH0 hH1 hR0 hR1 hTL hTR hcap) hm

/-- An unshifted stationary accepted row evolves the last cap cell by its
two actual normalized digits. -/
theorem unshifted_stationary_accept_tail (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat)
    (u x c d x' : Nat)
    (hl : f.lowIn≤1) (hc : c≤1)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (hhi : f.highIn=c)
    (hL0 : f.lowHead0=[d]) (hL1 : f.lowHead1=[d])
    (hH0 : f.highLeft0=[]) (hH1 : f.highLeft1=[])
    (hR0 : f.highRight0=[d]) (hR1 : f.highRight1=[d])
    (hTL : f.targetLeft=[]) (hTR : f.targetRight=[d+d])
    (hcap : Accept f (P++[x,u,u]) (Z++[x',d+d,d+d])) :
    x'=(x+exitCarry P f.lowIn)%10+(x+c)%10 := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  have hw := hcap.2.2.1
  simp only [frameWindow,hhi,hL0,hL1,hH0,hH1,hR0,hR1,ite_self,
    hTL,hTR,List.nil_append,List.append_assoc,List.cons_append,List.nil_append] at hw
  exact unshifted_stationary_tail P Z u x f.lowIn c d x' hx hl hc hp hreset hd hw

/-- Stationary shifted acceptance bounds the unknown preceding actual high
digit. The empty-prefix case retains and bounds the actual selected pad. -/
theorem shifted_stationary_accept_tail_bounded (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P Z : List Nat)
    (u x c d x' : Nat)
    (hl : f.lowIn≤1) (hc : c≤1)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (hhi : f.highIn=c)
    (hL0 : f.lowHead0=[d]) (hL1 : f.lowHead1=[d])
    (hH0 : f.highLeft0.length=1) (hH1 : f.highLeft1.length=1)
    (hB0 : ∀ p∈f.highLeft0,p≤9) (hB1 : ∀ p∈f.highLeft1,p≤9)
    (hR0 : f.highRight0=[]) (hR1 : f.highRight1=[])
    (hTL : f.targetLeft=[]) (hTR : f.targetRight=[d+d])
    (hcap : Accept f (P++[x,u,u]) (Z++[x',d+d,d+d])) :
    ∃ q, q≤9 ∧ x'=(x+exitCarry P f.lowIn)%10+q := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : ∀ y∈P, y≤18 := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  let H := if exitCarry (P++[x,u,u]).reverse c=0 then f.highLeft0 else f.highLeft1
  have hlen : H.length=1 := by dsimp [H]; split <;> assumption
  obtain ⟨p,hp'⟩ := List.length_eq_one_iff.mp hlen
  have hpad : p≤9 := by
    have hm : p∈H := by rw [hp']; simp
    dsimp only [H] at hm
    split at hm
    · exact hB0 p hm
    · exact hB1 p hm
  have hw := hcap.2.2.1
  simp only [frameWindow,hhi,hL0,hL1,hR0,hR1,ite_self,
    hTL,hTR,List.nil_append,List.append_assoc,List.cons_append,List.nil_append] at hw
  change window (P++[x,u,u]) f.lowIn c [d] H [] = _ at hw
  rw [hp'] at hw
  exact shifted_stationary_tail_bounded P Z u x f.lowIn c d p x'
    hx hl hc hp hreset hd hpad hw

#print axioms shifted_moving_accept_tail
#print axioms unshifted_moving_accept_tail
#print axioms unshifted_moving_accept_pin
#print axioms unshifted_stationary_accept_tail
#print axioms shifted_stationary_accept_tail_bounded
end UniformCapLeftTailDynamics
