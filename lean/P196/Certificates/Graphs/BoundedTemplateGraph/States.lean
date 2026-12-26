import P196.Bands.Interfaces.InterfaceDictionary.Enumeration
import P196.Bands.SaturatedEightCycle.ReturnCertificate

/-! The exact finite syntactic state set of REPORT_201 Theorem 201.2.
Every original phase and every bounded block word is retained. -/

namespace PaperBoundedTemplateGraph

open Agent109 Agent109.Cert PaperInterfaceDictionary P196.Agent9.Ensemble

def Capped (b : Nat) (s : State) : Prop :=
  s.B.length ≤ b ∧ s.A.length ≤ b ∧ s.C.length ≤ b

def Vertex (b : Nat) (s : State) : Prop :=
  Phase s.c ∧ Bounded s.B ∧ Bounded s.A ∧ Bounded s.C ∧ Capped b s

instance (b : Nat) (s : State) : Decidable (Vertex b s) := by
  unfold Vertex Capped
  infer_instance

def phases : List Nat := (List.range 18).filter (fun c => decide (Phase c))

theorem mem_phases (c : Nat) : c ∈ phases ↔ Phase c := by
  simp only [phases, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    exact ⟨by have hh := h.2.1; omega, h⟩

theorem phases_length : phases.length = 16 := by decide +kernel
theorem phases_nodup : phases.Nodup := by decide +kernel

def cart {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap (fun a => bs.map (fun b => (a,b)))

theorem mem_cart {α β : Type} (as : List α) (bs : List β) (a : α) (b : β) :
    (a,b) ∈ cart as bs ↔ a ∈ as ∧ b ∈ bs := by
  simp [cart, List.mem_flatMap, List.mem_map]

theorem cart_length {α β : Type} (as : List α) (bs : List β) :
    (cart as bs).length = as.length * bs.length :=
  length_flatMap_map as bs (fun a b => (a,b))

theorem cart_nodup {α β : Type} (as : List α) (bs : List β)
    (ha : as.Nodup) (hb : bs.Nodup) : (cart as bs).Nodup :=
  nodup_flatMap_map as bs (fun a b => (a,b)) ha hb
    (fun _ _ _ _ _ _ _ _ h => Prod.mk.inj h)

abbrev StateCode := Nat × Word × Word × Word

def encodeState (s : State) : StateCode := (s.c,s.B,s.A,s.C)
def decodeState (x : StateCode) : State := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩

theorem decode_encode (s : State) : decodeState (encodeState s) = s := rfl
theorem encode_decode (x : StateCode) : encodeState (decodeState x) = x := rfl

theorem decode_injective (x y : StateCode) (h : decodeState x = decodeState y) : x = y :=
  (encode_decode x).symm.trans ((congrArg encodeState h).trans (encode_decode y))

def stateCodes (b : Nat) : List StateCode :=
  cart phases (cart (boundedWords b) (cart (boundedWords b) (boundedWords b)))

def states (b : Nat) : List State := (stateCodes b).map decodeState

def vertexCount (b : Nat) : Nat := 16 * coreCount b ^ 3

theorem mem_stateCodes (b : Nat) (s : State) :
    encodeState s ∈ stateCodes b ↔ Vertex b s := by
  simp only [encodeState, stateCodes, mem_cart, mem_phases, mem_boundedWords_iff]
  constructor
  · rintro ⟨hp,⟨hlB,hB⟩,⟨hlA,hA⟩,hlC,hC⟩
    exact ⟨hp,hB,hA,hC,hlB,hlA,hlC⟩
  · rintro ⟨hp,hB,hA,hC,hlB,hlA,hlC⟩
    exact ⟨hp,⟨hlB,hB⟩,⟨hlA,hA⟩,hlC,hC⟩

theorem mem_states (b : Nat) (s : State) : s ∈ states b ↔ Vertex b s := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    apply (mem_stateCodes b _).mp
    simpa only [encode_decode] using hx
  · intro h
    exact List.mem_map.mpr ⟨encodeState s,(mem_stateCodes b s).mpr h,decode_encode s⟩

theorem stateCodes_length (b : Nat) : (stateCodes b).length = vertexCount b := by
  simp only [stateCodes, cart_length, phases_length, boundedWords_length, vertexCount]
  simp [Nat.pow_succ, Nat.mul_assoc]

theorem states_length (b : Nat) : (states b).length = vertexCount b := by
  rw [states, List.length_map, stateCodes_length]

theorem stateCodes_nodup (b : Nat) : (stateCodes b).Nodup :=
  cart_nodup _ _ phases_nodup (cart_nodup _ _ (boundedWords_nodup b)
    (cart_nodup _ _ (boundedWords_nodup b) (boundedWords_nodup b)))

theorem states_nodup (b : Nat) : (states b).Nodup :=
  List.Pairwise.map decodeState (fun x y hne he => hne (decode_injective x y he))
    (stateCodes_nodup b)

private theorem sum_snoc (xs : List Nat) (n : Nat) : (xs++[n]).sum = xs.sum+n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem coreCount_successor (b : Nat) : coreCount (b+1) = coreCount b + 19^(b+1) := by
  unfold coreCount
  rw [List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, sum_snoc]

theorem coreCount_geometric (b : Nat) : 18 * coreCount b + 1 = 19^(b+1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [coreCount_successor, Nat.pow_succ]
    omega

theorem coreCount_quotient (b : Nat) : coreCount b = (19^(b+1)-1)/18 := by
  rw [←coreCount_geometric b]
  omega

theorem finite_state_set (b : Nat) :
    (states b).Nodup ∧ (states b).length = 16 * coreCount b ^ 3 ∧
      ∀ s, s ∈ states b ↔ Vertex b s :=
  ⟨states_nodup b,states_length b,mem_states b⟩

end PaperBoundedTemplateGraph
