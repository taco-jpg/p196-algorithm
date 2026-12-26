import P196.Boundaries.Seam152.CarrySeparation.RenewalPrefixBarrier

namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct RenewalPrefixBarrier
set_option Elab.async false
set_option maxHeartbeats 4000000

def HasPrefix (S : List (List Nat)) (Q : List Nat) : Prop :=
  ∃ P ∈ S, ∃ T, Q = P ++ T

def prefixGate (f : Frame) (P : List Nat) (b : Nat) : Bool :=
  if exitCarry P.reverse b = 0 then f.prefix0 else f.prefix1

def prefixOK (f : Frame) (P : List Nat) (b : Nat) : Bool :=
  prefixGate f P b && decide ((prefixFrame f P b).take f.targetLeft.length = f.targetLeft)

def stepCheck (f : Frame) (S D : List (List Nat)) : Bool :=
  S.all (fun P => [0,1].all (fun b =>
    !prefixOK f P b || D.any (fun U => decide
      (f.targetLeft.length+U.length ≤ P.length ∧
       (prefixFrame f P b).take (f.targetLeft.length+U.length) = f.targetLeft++U))))

private theorem actual_prefixOK (f : Frame) (P T Z : List Nat)
    (h : Accept f (P++T) Z) (hl : f.targetLeft.length ≤ P.length) :
    prefixOK f P (exitCarry T.reverse f.highIn) = true := by
  have hg := h.2.1
  rw [List.reverse_append,exit_append] at hg
  have hw := take_window_prefix f P T
  have he := congrArg (List.take f.targetLeft.length) hw
  rw [List.take_take,Nat.min_eq_left hl,h.2.2.1] at he
  have hleft : (f.targetLeft ++ Z ++ f.targetRight).take f.targetLeft.length = f.targetLeft := by
    rw [List.append_assoc, List.take_left]
  rw [hleft] at he
  simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hg,he.symm⟩

theorem transfer (f : Frame) (S D : List (List Nat)) (Q Z : List Nat)
    (geom : Geometry f) (hi : f.highIn≤1)
    (lens : S.all (fun P => decide (f.targetLeft.length≤P.length)) = true)
    (cert : stepCheck f S D = true) (hp : HasPrefix S Q) (h : Accept f Q Z) :
    HasPrefix D Z := by
  obtain ⟨P,hP,T,rfl⟩ := hp
  let b := exitCarry T.reverse f.highIn
  have hb : b≤1 := exit_bound T.reverse f.highIn hi
    (fun x hx => h.1 x (List.mem_append_right _ (List.mem_reverse.mp hx)))
  have hbm : b∈([0,1] : List Nat) := by simp; omega
  have hlen := of_decide_eq_true ((List.all_eq_true.mp lens) P hP)
  have ok := actual_prefixOK f P T Z h hlen
  change prefixOK f P b = true at ok
  have hc := (List.all_eq_true.mp cert) P hP
  have hd := (List.all_eq_true.mp hc) b hbm
  simp only [ok,Bool.not_true,Bool.false_or] at hd
  obtain ⟨U,hU,hu⟩ := List.any_eq_true.mp hd
  have he := of_decide_eq_true hu
  obtain ⟨V,hV⟩ := prefix_transfer f P T Z U geom h he.1 he.2
  exact ⟨U,hU,V,hV⟩

def S7 : List (List Nat) := [[8,12,12]]
def S8 : List (List Nat) := [[5,5],[5,6]]
def S9 : List (List Nat) := [[13,10],[13,11]]
def S10 : List (List Nat) := [[8,1],[8,2],[8,3],[8,4]]
def S11 : List (List Nat) := [[14,9],[14,10],[14,11],[14,12]]
def S12 : List (List Nat) := [[9,9],[10,0],[10,1],[10,2],[10,3],[10,4],[10,5],[10,6]]
def S13 : List (List Nat) := [[3,1],[3,2],[3,3],[3,4],[3,5],[3,6],[3,7],[11,18],[12,9]]
def S14 : List (List Nat) := (List.range 14).map (fun n => [6,n+2])
def S15 : List (List Nat) := (List.range 10).map (fun n => [13,n+7])

-- A finite certificate of local arithmetic alternatives, not a finite orbit.
theorem short_prefix_no_renewal (T Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat)
    (h7 : Accept f7 ([8,12,12]++T) Q8)
    (h8 : Accept f8 Q8 Q9) (h9 : Accept f1 Q9 Q10)
    (h10 : Accept f10 Q10 Q11) (h11 : Accept f1 Q11 Q12)
    (h12 : Accept f12 Q12 Q13) (h13 : Accept f13 Q13 Q14)
    (h14 : Accept f14 Q14 Q15) (h15 : Accept f15 Q15 Q16) : False := by
  have p7 : HasPrefix S7 ([8,12,12]++T) := ⟨[8,12,12],by decide,T,rfl⟩
  have p8 := transfer f7 S7 S8 _ _ (by decide) (by decide) (by decide) (by decide) p7 h7
  have p9 := transfer f8 S8 S9 _ _ (by decide) (by decide) (by decide) (by decide) p8 h8
  have p10 := transfer f1 S9 S10 _ _ (by decide) (by decide) (by decide) (by decide) p9 h9
  have p11 := transfer f10 S10 S11 _ _ (by decide) (by decide) (by decide) (by decide) p10 h10
  have p12 := transfer f1 S11 S12 _ _ (by decide) (by decide) (by decide) (by decide) p11 h11
  have p13 := transfer f12 S12 S13 _ _ (by decide) (by decide) (by decide) (by decide) p12 h12
  have p14 := transfer f13 S13 S14 _ _ (by decide) (by decide) (by decide) (by decide) p13 h13
  have p15 := transfer f14 S14 S15 _ _ (by decide) (by decide) (by decide) (by decide) p14 h14
  have p16 := transfer f15 S15 [] _ _ (by decide) (by decide) (by decide) (by decide) p15 h15
  obtain ⟨P,hP,_⟩ := p16
  simp at hP

#print axioms transfer
#print axioms short_prefix_no_renewal
end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
