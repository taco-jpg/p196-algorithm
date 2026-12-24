import P196.Periodic.Centres.CentreEndpoints.Phases

/-! The exact finite endpoint state space, before imposing any transition. -/
namespace PaperCentreEndpoints

structure State where
  high : Nat
  digit : Nat
  low : Nat
  deriving DecidableEq, Repr

def Valid (K : Nat) (s : State) : Prop :=
  10^(K-1)≤s.high ∧ s.high<10^K ∧ s.digit≤9 ∧ s.low<10^K

instance (K : Nat) (s : State) : Decidable (Valid K s) := by
  unfold Valid; infer_instance

def states (K : Nat) : List State :=
  (List.range (9*10^(K-1))).flatMap fun a =>
    (List.range 10).flatMap fun d =>
      (List.range (10^K)).map fun b => ⟨10^(K-1)+a,d,b⟩

theorem width_power (K : Nat) (hK : 1≤K) : 10^K=10^(K-1)*10 := by
  rw [←Nat.pow_succ]
  congr 1
  omega

theorem mem_states (K : Nat) (hK : 1≤K) (s : State) : s∈states K ↔ Valid K s := by
  simp only [states,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨a,ha,d,hd,b,hb,rfl⟩
    have hp:=width_power K hK
    dsimp [Valid]
    omega
  · intro hs
    refine ⟨s.high-10^(K-1),?_,s.digit,by have:=hs.2.2.1; omega,s.low,hs.2.2.2,?_⟩
    · have hp:=width_power K hK
      have :=hs.1
      have :=hs.2.1
      omega
    · cases s with
      | mk a d b =>
        dsimp
        have hh : 10^(K-1)≤a := hs.1
        congr 1
        omega

private theorem flat_length {α β : Type} (xs : List α) (f : α→List β) (n : Nat)
    (h : ∀x,x∈xs→(f x).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [h x (by simp),ih (fun y hy=>h y (by simp [hy]))]
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem states_length (K : Nat) (hK : 1≤K) : (states K).length=9*10^(2*K) := by
  unfold states
  rw [flat_length _ _ (10*10^K)]
  · rw [List.length_range,show 2*K=K+K by omega,Nat.pow_add]
    have hp:=width_power K hK
    calc
      9*10^(K-1)*(10*10^K)=9*(10^(K-1)*10)*10^K := by ac_rfl
      _=9*10^K*10^K := by rw [←hp]
      _=9*(10^K*10^K) := by ac_rfl
  · intro a ha
    rw [flat_length _ _ (10^K),List.length_range]
    intro d hd
    simp only [List.length_map,List.length_range]

theorem states_nodup (K : Nat) : (states K).Nodup := by
  unfold states
  change List.Pairwise (fun a b : State=>a≠b) _
  rw [List.pairwise_flatMap]
  constructor
  · intro a ha
    rw [List.pairwise_flatMap]
    constructor
    · intro d hd
      rw [List.pairwise_map]
      exact (List.nodup_range).imp (fun {b c} h he=>h (congrArg State.low he))
    · apply (List.nodup_range).imp
      intro d e hde x hx y hy he
      simp only [List.mem_map] at hx hy
      obtain ⟨b,hb,rfl⟩:=hx
      obtain ⟨c,hc,rfl⟩:=hy
      exact hde (congrArg State.digit he)
  · apply (List.nodup_range).imp
    intro a b hab x hx y hy he
    simp only [List.mem_flatMap,List.mem_map] at hx hy
    obtain ⟨d,hd,c,hc,rfl⟩:=hx
    obtain ⟨e,he',f,hf,rfl⟩:=hy
    have hh:=congrArg State.high he
    exact hab (by simpa using hh)

end PaperCentreEndpoints
