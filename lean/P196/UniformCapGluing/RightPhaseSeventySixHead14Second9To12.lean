import P196.UniformCapGluing.RightPrefixWindow

/-!
SOURCE ONLY: a small finite obstruction on the original76--83 transition block.
The accepted arbitrary-prefix physical theorem supplies every shared carry.
All finite checks below use kernel `decide`; the table producer is not trusted.
The source does not establish an actual196 entry or exclude a complete cap.
-/
namespace N76RightPhaseSeventySixHead14Second9To12
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightPrefixWindow
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private def states76 : List (List Nat) :=
  ([9,10,11,12] : List Nat).flatMap (fun b =>
    (List.range 19).map (fun c => [14,b,c]))

private def states77 : List (List Nat) := [
  [10,4,9],[10,4,10],[10,4,11],[10,4,12],[10,4,13],[10,4,14],[10,4,15],[10,4,16],
  [10,4,17],[10,4,18],[10,5,0],[10,5,1],[10,5,2],[10,5,3],[10,5,4],[10,5,5],
  [10,5,6],[10,5,7],[10,5,8],[10,5,9],[10,6,0],[10,6,1],[10,6,2],[10,6,3],
  [10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,6,8],[10,6,9],[10,6,10],[10,7,1],
  [10,7,2],[10,7,3],[10,7,4],[10,7,5],[10,7,6],[10,7,7],[10,7,8],[10,7,9],
  [10,7,10],[10,7,11],[10,8,2],[10,8,3],[10,8,4],[10,8,5],[10,8,6],[10,8,7],
  [10,8,8],[10,8,9],[10,8,10],[10,8,11],[10,8,12]
]

private def states78 : List (List Nat) := [
  [1,9,18],[1,10,0],[1,10,1],[1,10,2],[1,10,3],[1,10,4],[1,10,5],[1,10,6],
  [1,10,7],[1,10,8],[1,10,9],[1,10,10],[1,10,11],[1,10,12],[1,10,13],[1,10,14],
  [1,10,15],[1,10,16],[1,10,17],[1,11,0],[1,11,1],[1,11,2],[1,11,3],[1,11,4],
  [1,11,5],[1,11,6],[1,11,7],[1,11,8],[1,11,9],[1,11,10],[1,11,11],[1,11,12],
  [1,11,13],[1,11,14],[1,11,15],[1,11,16],[1,11,17],[1,11,18],[1,12,9],[1,13,0],
  [1,13,1],[1,13,2],[1,13,3],[1,13,4],[1,13,5],[1,13,6],[1,13,7],[1,13,8],
  [1,13,9],[1,13,10],[1,13,11],[1,13,12],[1,13,13],[1,13,14],[1,13,15],[1,13,16],
  [1,13,17],[1,13,18],[1,14,0],[1,14,1],[1,14,9],[1,15,2],[1,15,3],[1,15,4],
  [1,15,5],[1,15,6],[1,15,7],[1,15,8],[1,15,9],[1,15,10],[1,15,11],[1,15,12],
  [1,15,13],[1,15,14],[1,15,15],[1,15,16],[1,15,17],[1,15,18],[1,16,0],[1,16,1],
  [1,16,2],[1,16,3],[1,16,9],[1,17,4],[1,17,5],[1,17,6],[1,17,7],[1,17,8],
  [1,17,9],[1,17,10],[1,17,11],[1,17,12],[1,17,13],[1,17,14],[1,17,15],[1,17,16],
  [1,17,17],[1,17,18],[1,18,0],[1,18,1],[1,18,2],[1,18,3],[1,18,4],[1,18,5],
  [1,18,9]
]

private def states79 : List (List Nat) := [
  [3,2,0],[3,2,1],[3,2,2],[3,2,3],[3,2,4],[3,2,5],[3,2,6],[3,2,7],
  [3,2,8],[3,2,9],[3,3,1],[3,3,2],[3,3,3],[3,3,4],[3,3,5],[3,3,6],
  [3,3,7],[3,3,8],[3,3,9],[3,3,10],[3,3,11],[3,4,2],[3,4,3],[3,5,3],
  [3,5,4],[3,5,5],[3,5,6],[3,5,7],[3,5,8],[3,5,9],[3,5,10],[3,5,11],
  [3,5,12],[3,5,13],[3,6,4],[3,6,5],[3,6,6],[3,7,5],[3,7,6],[3,7,7],
  [3,7,8],[3,7,9],[3,7,10],[3,7,11],[3,7,12],[3,7,13],[3,7,14],[3,7,15],
  [3,8,6],[3,8,7],[3,8,8],[3,8,9],[3,8,10],[3,9,7],[3,9,8],[3,9,9],
  [3,9,10],[3,9,11],[3,9,12],[3,9,13],[3,9,14],[3,9,15],[3,9,16],[3,9,17],
  [3,10,8],[3,10,9],[3,10,10],[3,10,11],[3,10,12],[3,10,13],[3,10,14],[3,11,8]
]

private def states80 : List (List Nat) := [
  [6,4,0],[6,4,1],[6,4,2],[6,4,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],
  [6,4,8],[6,4,9],[6,4,10],[6,4,11],[6,4,12],[6,4,13],[6,4,14],[6,4,15],
  [6,4,16],[6,4,17],[6,4,18],[6,5,9],[6,6,2],[6,6,3],[6,6,4],[6,6,5],
  [6,6,6],[6,6,7],[6,6,8],[6,6,9],[6,6,10],[6,6,11],[6,6,12],[6,6,13],
  [6,6,14],[6,6,15],[6,6,16],[6,6,17],[6,6,18],[6,7,0],[6,7,1],[6,7,2],
  [6,7,3],[6,7,9],[6,8,4],[6,8,5],[6,8,6],[6,8,7],[6,10,6],[6,10,7],
  [6,10,8],[6,10,9],[6,10,10],[6,10,11],[6,10,12],[6,10,13],[6,10,14],[6,10,15],
  [6,10,16],[6,10,17],[6,10,18],[6,11,0],[6,11,1],[6,11,2],[6,11,3],[6,11,4],
  [6,11,5],[6,11,6],[6,11,7],[6,11,9],[6,12,8],[6,12,9],[6,12,10],[6,12,11],
  [6,12,12],[6,12,13],[6,14,10],[6,14,11],[6,14,12],[6,14,13],[6,14,14],[6,14,15],
  [6,14,16],[6,14,17],[6,14,18],[6,15,0],[6,15,1],[6,15,2],[6,15,3],[6,15,4],
  [6,15,5],[6,15,6],[6,15,7],[6,15,8],[6,15,9],[6,15,10],[6,15,11],[6,16,12],
  [6,16,13],[6,16,14],[6,16,15],[6,16,16],[6,16,17],[6,16,18],[6,17,0],[6,17,1],
  [6,17,9],[6,18,14],[6,18,15],[6,18,16],[6,18,17],[6,18,18],[7,0,9],[7,0,17],
  [7,0,18],[7,1,0],[7,1,1],[7,1,2],[7,1,3],[7,1,4],[7,1,5],[7,1,6],
  [7,1,7],[7,1,8],[7,1,9],[7,1,10],[7,2,17],[7,2,18],[7,9,0],[7,9,1],
  [7,9,2],[7,9,3],[7,9,4],[7,9,5],[7,9,6],[7,9,7],[7,9,8],[7,9,9],
  [7,9,10],[7,9,11],[7,9,12],[7,9,13],[7,9,14],[7,9,15]
]

private def states81 : List (List Nat) := [
  [14,7,0],[14,7,1],[14,7,2],[14,7,3],[14,7,4],[14,7,5],[14,7,6],[14,7,7],
  [14,7,8],[14,7,9],[14,7,10],[14,8,1],[14,8,2],[14,8,3],[14,8,4],[14,8,5],
  [14,8,6],[14,8,7],[14,8,8],[14,8,9],[14,9,2],[14,9,3],[14,9,4],[14,9,5],
  [14,9,6],[14,9,7],[14,9,11],[14,10,4],[14,10,5],[14,10,6],[14,10,7],[14,10,8],
  [14,10,9],[14,10,10],[14,10,11],[14,10,12],[14,10,13],[14,10,14],[14,11,6],[14,11,7],
  [14,11,8],[14,11,9],[14,11,10],[14,11,11],[14,11,12],[14,11,13],[14,11,14],[14,11,15],
  [14,12,5],[14,12,6],[14,12,7],[14,12,8],[14,12,9],[14,12,10],[14,12,11],[14,12,12],
  [14,12,13],[14,12,14],[14,12,15],[14,12,16],[14,13,7],[14,13,8],[14,13,9],[14,13,10],
  [14,13,11],[14,13,12],[14,13,13],[14,13,14],[14,13,15],[14,13,16],[14,13,17],[14,14,7],
  [14,14,8],[14,14,9],[14,14,12],[14,14,13],[14,14,14],[14,14,15],[14,15,14],[14,15,15],
  [14,15,16],[14,15,17],[14,15,18],[15,7,8],[15,7,9],[15,7,10],[15,8,1],[15,8,2],
  [15,8,3],[15,8,4],[15,8,5],[15,8,6],[15,8,7],[15,8,8],[15,8,9],[15,8,10],
  [15,8,11],[15,9,10],[15,9,11],[15,16,9],[15,16,10],[15,16,11],[15,16,12],[15,16,13],
  [15,16,14],[15,16,15],[15,16,16],[15,16,17],[15,16,18],[15,17,0],[15,17,1],[15,17,2],
  [15,17,3],[15,17,4],[15,17,5],[15,17,9]
]

private def states82 : List (List Nat) := [
  [9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9],[9,9,10],[9,9,11],[9,9,12],
  [9,9,13],[9,9,14],[9,9,15],[9,9,16],[9,15,0],[9,15,1],[9,15,2],[9,15,3],
  [9,15,4],[9,15,5],[9,15,6],[9,15,7],[9,15,8],[9,15,9],[9,15,10],[9,15,11],
  [9,15,12],[9,15,13],[9,15,14],[9,15,15],[9,15,16],[9,15,17],[9,15,18],[9,16,0],
  [9,16,1],[9,16,9],[9,17,2],[9,17,3],[9,17,4],[9,17,5],[9,17,6],[9,17,7],
  [9,17,8],[9,17,9],[9,17,10],[9,17,11],[9,17,12],[9,17,13],[9,17,14],[9,17,15],
  [9,17,16],[9,17,17],[9,17,18],[9,18,9],[10,0,3],[10,0,4],[10,1,9],[10,1,10],
  [10,1,11],[10,1,12],[10,1,13],[10,1,14],[10,1,15],[10,1,16],[10,1,17],[10,1,18],
  [10,2,0],[10,2,1],[10,2,2],[10,2,3],[10,2,4],[10,2,5],[10,2,6],[10,2,7],
  [10,2,8],[10,2,9],[10,2,10],[10,3,9],[10,3,13],[10,3,14],[10,3,15],[10,3,16],
  [10,3,17],[10,3,18],[10,4,0],[10,4,1],[10,4,2],[10,4,3],[10,4,4],[10,4,5],
  [10,4,6],[10,4,7],[10,4,8],[10,4,9],[10,4,10],[10,4,11],[10,4,12],[10,5,9],
  [10,5,11],[10,5,12],[10,5,13],[10,5,14],[10,5,15],[10,5,16],[10,5,17],[10,5,18],
  [10,6,0],[10,6,1],[10,6,2],[10,6,3],[10,6,4],[10,6,5],[10,6,6],[10,6,7],
  [10,6,8],[10,6,9],[10,6,10],[10,6,11],[10,6,12],[10,6,13],[10,6,14],[10,7,9],
  [10,7,15],[10,7,16],[10,7,17],[10,7,18],[10,8,0],[10,8,1],[10,8,2],[10,8,3],
  [10,8,4],[10,8,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9],[10,8,10],[10,8,11],
  [10,8,12],[10,8,13],[10,8,14],[10,8,15],[10,8,16],[10,9,9],[10,9,15],[10,9,16],
  [10,9,17],[10,9,18],[10,10,0],[10,10,5],[10,10,6],[10,10,7],[10,10,8],[10,10,9],
  [10,10,10],[10,10,11],[10,10,12],[10,12,9],[10,12,10],[10,12,11],[10,12,12],[10,12,13],
  [10,12,14],[10,12,15],[10,12,16],[10,12,17],[10,12,18],[11,15,16],[11,15,17],[11,15,18],
  [11,16,0],[11,16,1],[11,16,9],[11,17,2],[11,17,3],[11,17,4],[11,17,5],[11,17,6],
  [11,17,7],[11,17,8],[11,17,9],[11,17,10],[11,17,11],[11,17,12],[11,17,13],[11,17,14],
  [11,17,15],[11,17,16],[11,17,17],[11,17,18],[11,18,0],[11,18,1],[11,18,2],[11,18,3],
  [11,18,9],[12,0,1],[12,0,2],[12,0,3],[12,0,4],[12,13,9],[12,14,0],[12,14,1],
  [12,14,2],[12,14,3],[12,14,4],[12,14,5],[12,14,6],[12,14,7],[12,14,8],[12,14,9],
  [12,14,10],[12,14,11],[12,14,12],[12,14,13],[12,14,14],[12,14,15],[12,14,16],[12,14,17],
  [12,14,18],[12,15,1],[12,15,2],[12,15,3],[12,15,4],[12,15,5],[12,15,6],[12,15,7],
  [12,15,8],[12,15,9],[12,15,10],[12,15,11],[12,15,12],[12,16,0]
]

private def states83 : List (List Nat) := [
  [4,9,9],[4,9,15],[4,9,16],[4,9,17],[4,9,18],[5,0,0],[5,0,1],[5,0,2],
  [5,0,3],[5,0,4],[5,0,5],[5,0,6],[5,0,7],[5,6,5],[5,6,6],[5,6,7],
  [5,6,8],[5,6,9],[5,6,10],[5,6,11],[5,6,12],[5,6,13],[5,6,14],[5,6,15],
  [5,7,6],[5,7,7],[5,7,8],[5,8,7],[5,8,8],[5,8,9],[5,8,10],[5,8,11],
  [5,8,12],[5,8,13],[5,8,14],[5,8,15],[5,8,16],[5,8,17],[5,9,8],[5,9,9],
  [6,0,9],[6,1,0],[6,1,3],[6,1,4],[6,1,6],[6,1,7],[6,1,8],[6,1,9],
  [6,2,0],[6,2,1],[6,2,2],[6,2,3],[6,2,4],[6,2,5],[6,2,6],[6,2,7],
  [6,2,8],[6,2,9],[6,2,10],[6,2,11],[6,3,2],[6,3,3],[6,3,4],[6,3,5],
  [6,3,6],[6,3,7],[6,3,8],[6,3,9],[6,3,10],[6,3,11],[6,3,12],[6,4,2],
  [6,4,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,4,9],[6,4,10],
  [6,4,11],[6,4,12],[6,4,13],[6,5,4],[6,5,5],[6,5,6],[6,5,7],[6,5,8],
  [6,5,9],[6,5,10],[6,5,11],[6,5,12],[6,5,13],[6,5,14],[6,6,7],[6,6,8],
  [6,6,9],[6,6,10],[6,6,11],[6,6,12],[6,6,13],[6,6,14],[6,6,15],[6,7,6],
  [6,7,7],[6,7,8],[6,7,9],[6,7,10],[6,7,11],[6,7,12],[6,7,13],[6,7,14],
  [6,7,15],[6,7,16],[6,8,13],[6,8,14],[6,8,15],[6,8,16],[6,8,17],[6,9,8],
  [6,9,9],[6,9,10],[6,9,11],[6,9,12],[6,9,13],[6,9,14],[6,9,15],[6,9,16],
  [6,9,17],[6,9,18],[7,8,13],[7,8,14],[7,8,15],[7,9,6],[7,9,7],[7,9,8],
  [7,10,7],[7,10,8],[7,10,9],[7,10,10],[7,10,11],[7,10,12],[7,10,13],[7,10,14],
  [7,10,15],[7,10,16],[7,10,17],[7,11,8],[7,11,9],[7,11,10],[7,11,11],[7,11,12],
  [8,3,1],[8,3,2],[8,3,3],[8,3,4],[8,7,3],[8,7,4],[8,8,4],[8,8,5],
  [8,8,6],[8,8,7],[8,8,8],[8,8,9],[8,8,10],[8,8,11],[8,8,12],[8,8,13],
  [8,8,14],[8,9,5],[8,9,6],[8,9,7],[8,9,8],[8,9,9],[8,9,10],[8,9,11],
  [8,9,12],[8,9,13],[8,9,14],[8,10,7]
]

private def stepCover (H : Bool) (u : Nat)
    (S T : List (List Nat)) : Bool :=
  S.all (fun A => ([0,1] : List Nat).all (fun beta =>
    decide ((rawPrefix H false u A 0 beta).take 2 =
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10] →
      (rawPrefix H false u A 0 beta).drop 2 ∈ T)))

private theorem stepCover_mem (H : Bool) (u : Nat)
    (S T : List (List Nat)) (A B : List Nat)
    (hc : stepCover H u S T=true) (ha : A∈S)
    (he : PrefixEdge H false u A B) : B∈T := by
  obtain ⟨_hlen,e,beta,_he,hbeta,hzero,hr⟩ := he
  have e0 : e=0 := hzero rfl
  subst e
  have hbeta_mem : beta∈([0,1] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have hcA := List.all_eq_true.mp hc A ha
  have hcBeta := List.all_eq_true.mp hcA beta hbeta_mem
  have himp :
      (rawPrefix H false u A 0 beta).take 2 =
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10] →
      (rawPrefix H false u A 0 beta).drop 2 ∈ T :=
    of_decide_eq_true hcBeta
  have hr' : rawPrefix H false u A 0 beta =
      [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10]++B := by
    simpa using hr
  have ht : (rawPrefix H false u A 0 beta).take 2 =
      [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10] := by
    rw [hr']
    rfl
  have hd : (rawPrefix H false u A 0 beta).drop 2=B := by
    rw [hr']
    rfl
  simpa only [hd] using himp ht

private theorem start_mem (b c : Nat) (hb9 : 9≤b) (hb12 : b≤12)
    (hc18 : c≤18) : [14,b,c]∈states76 := by
  apply List.mem_flatMap.mpr
  refine ⟨b,?_,?_⟩
  · simp only [List.mem_cons,List.mem_singleton]
    omega
  · exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩

private theorem cover76 : stepCover true 14 states76 states77=true := by
  decide

private theorem cover77 : stepCover false 10 states77 states78=true := by
  decide

private theorem cover78 : stepCover true 2 states78 states79=true := by
  decide

private theorem cover79 : stepCover false 4 states79 states80=true := by
  decide

private theorem cover80 : stepCover true 8 states80 states81=true := by
  decide

private theorem cover81 : stepCover false 16 states81 states82=true := by
  decide

private theorem cover82 : stepCover true 14 states82 states83=true := by
  decide

private def terminalCover : Bool :=
  states83.all (fun A => (List.range 19).all (fun e =>
    ([0,1] : List Nat).all (fun beta =>
      decide ((rawPrefix false true 10 A e beta).take 3 ≠ [2,2,2]))))

private theorem terminal_checked : terminalCover=true := by
  decide

private theorem terminal_impossible (A B : List Nat)
    (ha : A∈states83) (he : PrefixEdge false true 10 A B) : False := by
  obtain ⟨_hlen,e,beta,he18,hbeta,_hzero,hr⟩ := he
  have he_mem : e∈List.range 19 := List.mem_range.mpr (by omega)
  have hbeta_mem : beta∈([0,1] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have hcA := List.all_eq_true.mp terminal_checked A ha
  have hcE := List.all_eq_true.mp hcA e he_mem
  have hcBeta := List.all_eq_true.mp hcE beta hbeta_mem
  have hn : (rawPrefix false true 10 A e beta).take 3 ≠ [2,2,2] :=
    of_decide_eq_true hcBeta
  apply hn
  rw [hr]
  rfl

/-- Exact finite-prefix exclusion retaining the original76--83 clocks. -/
theorem prefix_orbit_phase76_head14_second9to12_impossible
    (P : Fin 228 → List Nat)
    (h : ∀ t : Fin 228,
      PrefixEdge (Six.high t) (Six.moving t) (sixValue 0 t.val)
        (P t) (P (nextPhase t)))
    (b c : Nat) (row76 : P 76=[14,b,c])
    (hb9 : 9≤b) (hb12 : b≤12) (hc18 : c≤18) : False := by
  have mem76 : P 76∈states76 := by
    rw [row76]
    exact start_mem b c hb9 hb12 hc18
  have edge76 := h (76 : Fin 228)
  change PrefixEdge true false 14 (P 76) (P 77) at edge76
  have mem77 := stepCover_mem true 14 states76 states77
    (P 76) (P 77) cover76 mem76 edge76
  have edge77 := h (77 : Fin 228)
  change PrefixEdge false false 10 (P 77) (P 78) at edge77
  have mem78 := stepCover_mem false 10 states77 states78
    (P 77) (P 78) cover77 mem77 edge77
  have edge78 := h (78 : Fin 228)
  change PrefixEdge true false 2 (P 78) (P 79) at edge78
  have mem79 := stepCover_mem true 2 states78 states79
    (P 78) (P 79) cover78 mem78 edge78
  have edge79 := h (79 : Fin 228)
  change PrefixEdge false false 4 (P 79) (P 80) at edge79
  have mem80 := stepCover_mem false 4 states79 states80
    (P 79) (P 80) cover79 mem79 edge79
  have edge80 := h (80 : Fin 228)
  change PrefixEdge true false 8 (P 80) (P 81) at edge80
  have mem81 := stepCover_mem true 8 states80 states81
    (P 80) (P 81) cover80 mem80 edge80
  have edge81 := h (81 : Fin 228)
  change PrefixEdge false false 16 (P 81) (P 82) at edge81
  have mem82 := stepCover_mem false 16 states81 states82
    (P 81) (P 82) cover81 mem81 edge81
  have edge82 := h (82 : Fin 228)
  change PrefixEdge true false 14 (P 82) (P 83) at edge82
  have mem83 := stepCover_mem true 14 states82 states83
    (P 82) (P 83) cover82 mem82 edge82
  have edge83 := h (83 : Fin 228)
  change PrefixEdge false true 10 (P 83) (P 84) at edge83
  exact terminal_impossible (P 83) (P 84) mem83 edge83

private theorem take_three (V : List Nat) (hv : 3≤V.length) :
    V.take 3=[coeff V 0,coeff V 1,coeff V 2] := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem third_bound (V : List Nat) (hv : 3≤V.length)
    (hb : bounded V) : coeff V 2≤18 := by
  match V with
  | a::b::c::T => exact hb c (by simp)
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/-- The finite obstruction applies to complete original right-cap rows.
Every row has width at least4, but their widths need not be equal. -/
theorem right228_phase76_head14_second9to12_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228, 4≤(R t).length)
    (ha76 : coeff (R 76) 0=14)
    (hb9 : 9≤coeff (R 76) 1) (hb12 : coeff (R 76) 1≤12) : False := by
  let P : Fin 228 → List Nat := fun t => (R t).take 3
  have hp := right228_prefix_orbit R 0 3 h hw
  have len76 : 3≤(R 76).length := by
    have hh := hw (76 : Fin 228)
    change 4≤(R 76).length at hh
    omega
  have hb : bounded (R 76) := by
    intro x hx
    exact (h 76 (by decide)).1 x (by simp [hx])
  have hc18 := third_bound (R 76) len76 hb
  have row76 : P 76=[14,coeff (R 76) 1,coeff (R 76) 2] := by
    change (R 76).take 3=[14,coeff (R 76) 1,coeff (R 76) 2]
    rw [take_three (R 76) len76,ha76]
  exact prefix_orbit_phase76_head14_second9to12_impossible
    P hp (coeff (R 76) 1) (coeff (R 76) 2) row76 hb9 hb12 hc18

end N76RightPhaseSeventySixHead14Second9To12
#print axioms N76RightPhaseSeventySixHead14Second9To12.prefix_orbit_phase76_head14_second9to12_impossible
#print axioms N76RightPhaseSeventySixHead14Second9To12.right228_phase76_head14_second9to12_impossible
