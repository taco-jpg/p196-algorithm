import P196.Boundaries.Seam152.CarrySeparation.PhaseSevenRenewalHead

/-! The x=12 boundary alternative uses actual computed carry ports.
The complete literal output remains in the required next source class for
both subsequent odd guards, uniformly in the bounded interior. -/
namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem even_tail_split (P T : List Nat) (l h L v : Nat) :
    ∃ B b, B.length=P.length ∧
      window (P++T) l h [L] [v] [] =
        B++window T (exitCarry P l) h [L] [b] [] := by
  induction P generalizing l v with
  | nil => exact ⟨[],v,rfl,rfl⟩
  | cons a P ih =>
    obtain ⟨B,b,hl,hw⟩ := ih ((a+l)/10) ((a+exitCarry (P++T).reverse h)%10)
    refine ⟨((a+l)%10+v)::B,b,by simp [hl],?_⟩
    rw [List.cons_append,window_cons,hw]
    rfl

private theorem bounded_append (A B : List Nat) (a : bounded A) (b : bounded B) : bounded (A++B) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact a x h
  · exact b x h

private theorem digits_small (A : List Nat) (c : Nat) : ∀ x∈digits A c,x≤9 := by
  induction A generalizing c with
  | nil => simp [digits]
  | cons a A ih =>
    intro x hx; simp only [digits,List.mem_cons] at hx
    rcases hx with rfl|h
    · omega
    · exact ih _ x h

private theorem zip_bounded (A B : List Nat) (a : ∀ x∈A,x≤9) (b : ∀ x∈B,x≤9) :
    bounded (List.zipWith (·+·) A B) := by
  induction A generalizing B with
  | nil => simp [bounded]
  | cons x A ih =>
    cases B with
    | nil => simp [bounded]
    | cons y B =>
      intro z hz
      simp only [List.zipWith_cons_cons,List.mem_cons] at hz
      rcases hz with rfl|hz
      · have h := a x (by simp); have j := b y (by simp); omega
      · exact ih B (fun v hv=>a v (by simp [hv])) (fun v hv=>b v (by simp [hv])) z hz

private theorem even_bounded (Q : List Nat) (l h L v : Nat) (hL : L≤9) (hv : v≤9) :
    bounded (window Q l h [L] [v] []) := by
  apply zip_bounded
  · intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with h|rfl
    · exact digits_small _ _ _ h
    · exact hL
  · intro x hx
    simp only [List.append_nil,List.singleton_append,List.mem_cons,List.mem_reverse] at hx
    rcases hx with rfl|h
    · exact hv
    · exact digits_small _ _ _ h

private theorem bounded_prefix {P T : List Nat} (h : bounded (P++T)) : bounded P :=
  fun x hx => h x (List.mem_append_left _ hx)

-- Exact phase7 image, with both internal exits actual.
theorem twelve_phase7 (M : List Nat) (bM : bounded M) :
    let e := exitCarry M 1
    let g := exitCarry M.reverse 1
    let Q := 8::12::(M++[10,4,5])
    let Z := (4+g)::(NeutralRunInverse.aligned M 1 1++[e,9,10,10])
    Accept f7 Q Z := by
  dsimp only
  apply (phase7_exact_cut _ _).mpr
  have e := exit_bound M 1 (by decide) bM
  have g := exit_bound M.reverse 1 (by decide) (by simpa [bounded] using bM)
  refine ⟨12::(M++[10,4,5]),rfl,?_,?_,?_⟩
  · exact bounded_append [12] (M++[10,4,5]) (by simp [bounded]) (bounded_append M _ bM (by simp [bounded]))
  · rw [high_cons,List.reverse_append,exit_append]
    change (12+exitCarry M.reverse 1)/10=1
    omega
  · rw [aligned_cons,aligned_append]
    simp only [List.reverse_append,exit_append]
    change (4+exitCarry M.reverse 1)::(NeutralRunInverse.aligned M 1 1++[exitCarry M 1,9,10,10]) =
      (2+(12+exitCarry M.reverse 1)%10)::(NeutralRunInverse.aligned M 1 1++NeutralRunInverse.aligned [10,4,5] (exitCarry M 1) 0) ++ [10+exitCarry (12::(M++[10,4,5])) 0]
    have ee : exitCarry M 1=0 ∨ exitCarry M 1=1 := by omega
    have gg : exitCarry M.reverse 1=0 ∨ exitCarry M.reverse 1=1 := by omega
    have ex : exitCarry (12::(M++[10,4,5])) 0=0 := by
      change exitCarry (M++[10,4,5]) 1=0
      rw [exit_append]
      rcases ee with h|h <;> rw [h] <;> decide
    rw [ex]
    rcases ee with h|h <;> rcases gg with j|j <;> simp [h,j,NeutralRunInverse.aligned,digits,exitCarry,List.append_assoc]

-- Tail and head of phase8's actual image; only bounded middle is left.
theorem twelve_phase8 (M : List Nat) (e g : Nat) (be : e≤1) (bg : g≤1) (bM : bounded M) :
    ∃ X, bounded ((12+g)::(X++[10+e,0,2])) ∧
      Accept f8 ((4+g)::(M++[e,9,10,10])) ((12+g)::(X++[10+e,0,2])) := by
  let Q := (4+g)::(M++[e,9,10,10])
  have bT : bounded [e,9,10,10] := by
    intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> omega
  have bQ : bounded Q := by
    apply bounded_append [4+g] _ _ (bounded_append M _ bM bT)
    intro x hx; simp at hx; omega
  have hlo := exit_bound M 0 (by decide) bM
  have hhi := exit_bound (M++[e,9,10,10]).reverse 0 (by decide) (fun x hx => (bounded_append M _ bM bT) x (List.mem_reverse.mp hx))
  have lo : exitCarry Q 1=1 := by
    change exitCarry (M++[e,9,10,10]) ((4+g+1)/10)=1
    have h : (4+g+1)/10=0 := by omega
    rw [h,exit_append]
    have z : exitCarry M 0=0 ∨ exitCarry M 0=1 := by omega
    have ee : e=0 ∨ e=1 := by omega
    rcases z with z|z <;> rcases ee with e0|e0 <;> rw [z,e0] <;> decide
  have hi : exitCarry Q.reverse 0=0 := by
    change exitCarry ((4+g)::(M++[e,9,10,10])).reverse 0=0
    rw [high_cons]; omega
  obtain ⟨B,v,_,hw⟩ := even_tail_split M [e,9,10,10] 0 0 5 ((4+g+exitCarry (M++[e,9,10,10]).reverse 0)%10)
  have hh : window Q 1 0 [5] [7] [] =
      (12+g)::(B++window [e,9,10,10] (exitCarry M 0) 0 [5] [v] []) := by
    unfold Q
    rw [window_cons]
    have h : (4+g+1)/10=0 := by omega
    have j : (4+g+1)%10+7=12+g := by omega
    rw [h,j,hw]
  have z : exitCarry M 0=0 ∨ exitCarry M 0=1 := by omega
  have ee : e=0 ∨ e=1 := by omega
  have ht : window [e,9,10,10] (exitCarry M 0) 0 [5] [v] [] =
      [(e+exitCarry M 0)%10+v,10+e,0,2,5] := by
    rcases z with z|z <;> rcases ee with e0|e0 <;> rw [z,e0] <;> rfl
  rw [ht] at hh
  let X := B++[(e+exitCarry M 0)%10+v]
  have he : window Q 1 0 [5] [7] [] = ((12+g)::(X++[10+e,0,2]))++[5] := by
    simpa [X,List.append_assoc] using hh
  refine ⟨X,?_,(accept8 _ _).mpr ⟨bQ,?_⟩⟩
  · apply bounded_prefix (T:=[5]); rw [← he]; exact even_bounded _ _ _ _ _ (by decide) (by decide)
  · change window Q 1 0 [4+exitCarry Q 1] [7+exitCarry Q.reverse 0] [] = _
    rw [lo,hi]; exact he

-- Phase9's actual odd carry is forced by the leading coefficient;
-- its trailing coefficients retain precisely the needed phase10 reset.
theorem twelve_phase9 (X : List Nat) (e g : Nat) (be : e≤1) (bg : g≤1)
    (bQ : bounded ((12+g)::(X++[10+e,0,2]))) :
    let c := exitCarry X 1
    let j := exitCarry X.reverse 1
    let Q := (12+g)::(X++[10+e,0,2])
    let Z := (5+2*g+j)::(NeutralRunInverse.aligned X 1 1++[2*e+c,1,4])
    Accept f1 Q Z := by
  dsimp only
  have bX : bounded X := fun x hx => bQ x (by simp [hx])
  have bc := exit_bound X 1 (by decide) bX
  have bj := exit_bound X.reverse 1 (by decide) (by simpa [bounded] using bX)
  have bR : bounded (X++[10+e,0,2]) := fun x hx=>bQ x (by simp [hx])
  have br := exit_bound (X++[10+e,0,2]).reverse 0 (by decide) (fun x hx=> bR x (List.mem_reverse.mp hx))
  have hh : exitCarry ((12+g)::(X++[10+e,0,2])).reverse 0=1 := by rw [high_cons]; omega
  have gl : (12+g+1)/10=1 := by omega
  have gr : exitCarry ([10+e,0,2]:List Nat).reverse 0=1 := by
    have ee : e=0 ∨ e=1 := by omega
    rcases ee with h|h <;> rw [h] <;> decide
  have ce : exitCarry ((12+g)::(X++[10+e,0,2])) 1=0 := by
    change exitCarry (X++[10+e,0,2]) ((12+g+1)/10)=0
    rw [gl,exit_append]
    have ee : e=0 ∨ e=1 := by omega
    have cc : exitCarry X 1=0 ∨ exitCarry X 1=1 := by omega
    rcases ee with h|h <;> rcases cc with k|k <;> rw [h,k] <;> decide
  apply (accept1 _ _).mpr
  refine ⟨bQ,hh,?_⟩
  rw [ce,odd_window,aligned_cons,gl,aligned_append,List.reverse_append,exit_append,gr]
  have hhead : (12+g+1)%10+(12+g+exitCarry X.reverse 1)%10=5+2*g+exitCarry X.reverse 1 := by omega
  rw [hhead]
  have ht : NeutralRunInverse.aligned [10+e,0,2] (exitCarry X 1) 0=[2*e+exitCarry X 1,1,4] := by
    have ee : e=0 ∨ e=1 := by omega
    have cc : exitCarry X 1=0 ∨ exitCarry X 1=1 := by omega
    rcases ee with h|h <;> rcases cc with k|k <;> rw [h,k] <;> decide
  rw [ht]
  rfl

-- A whole even frame, not a selected reverse carry, gives the new
-- head class 11..14 and a final coefficient 5.
theorem twelve_phase10 (Y : List Nat) (q d : Nat) (hq : 5≤q ∧ q≤8) (hd : d≤3)
    (bY : bounded Y) :
    ∃ V, bounded ((q+6)::(V++[d+1,5])) ∧
      Accept f10 (q::(Y++[d,1,4])) ((q+6)::(V++[d+1,5])) := by
  let Q := q::(Y++[d,1,4])
  have bT : bounded [d,1,4] := by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> omega
  have bR := bounded_append Y _ bY bT
  have bQ : bounded Q := by
    apply bounded_append [q] _ _ bR
    intro x hx; simp at hx; omega
  have a := exit_bound Y 0 (by decide) bY
  have h := exit_bound (Y++[d,1,4]).reverse 1 (by decide) (fun x hx=> bR x (List.mem_reverse.mp hx))
  have lo : exitCarry Q 0=0 := by
    change exitCarry (Y++[d,1,4]) (q/10)=0
    have hz : q/10=0 := by omega
    rw [hz,exit_append]
    simp only [exitCarry]
    omega
  have hi : exitCarry Q.reverse 1=0 := by
    change exitCarry (q::(Y++[d,1,4])).reverse 1=0
    rw [high_cons]; omega
  obtain ⟨B,v,_,hw⟩ := even_tail_split Y [d,1,4] 0 1 0 ((q+exitCarry (Y++[d,1,4]).reverse 1)%10)
  have hh : window Q 0 1 [0] [6] [] =
      (q+6)::(B++window [d,1,4] (exitCarry Y 0) 1 [0] [v] []) := by
    unfold Q
    rw [window_cons]
    have h : (q+0)/10=0 := by omega
    have j : (q+0)%10+6=q+6 := by omega
    rw [h,j,hw]
  have ht : window [d,1,4] (exitCarry Y 0) 1 [0] [v] [] =
      [d+exitCarry Y 0+v,d+1,5,5] := by
    have dd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    have aa : exitCarry Y 0=0 ∨ exitCarry Y 0=1 := by omega
    rcases dd with dd|dd|dd|dd <;> rcases aa with aa|aa <;> rw [dd,aa] <;> rfl
  rw [ht] at hh
  let V := B++[d+exitCarry Y 0+v]
  have he : window Q 0 1 [0] [6] [] = ((q+6)::(V++[d+1,5]))++[5] := by
    simpa [V,List.append_assoc] using hh
  refine ⟨V,?_,(accept10 _ _).mpr ⟨bQ,?_⟩⟩
  · apply bounded_prefix (T:=[5]); rw [← he]; exact even_bounded _ _ _ _ _ (by decide) (by decide)
  · change window Q 0 1 [exitCarry Q 0] [6+exitCarry Q.reverse 1] [] = _
    rw [lo,hi]; exact he

theorem phase11_reset_head_tail (V : List Nat) (p d : Nat) (hp : 11≤p ∧ p≤14) (hd : d≤3)
    (bQ : bounded (p::(V++[d+1,5]))) :
    Accept f1 (p::(V++[d+1,5])) (NeutralRunInverse.aligned (p::(V++[d+1,5])) 1 0) := by
  let Q := p::(V++[d+1,5])
  have bV : bounded V := fun x hx=>bQ x (by simp [hx])
  have bR : bounded (V++[d+1,5]) := fun x hx=>bQ x (by simp [hx])
  have a := exit_bound V 1 (by decide) bV
  have h := exit_bound (V++[d+1,5]).reverse 0 (by decide) (fun x hx=> bR x (List.mem_reverse.mp hx))
  have hi : exitCarry Q.reverse 0=1 := by
    change exitCarry (p::(V++[d+1,5])).reverse 0=1
    rw [high_cons]; omega
  have lo : exitCarry Q 1=0 := by
    change exitCarry (V++[d+1,5]) ((p+1)/10)=0
    have hh : (p+1)/10=1 := by omega
    rw [hh,exit_append]
    simp only [exitCarry]
    omega
  apply (accept1 _ _).mpr
  refine ⟨bQ,hi,?_⟩
  change window Q 1 0 [5+exitCarry Q 1] [] [5] = _
  rw [lo,odd_window]; rfl

/-- Full coupled boundary alternative: an arbitrary bounded interior is
    compatible with the five literal checks. No finite-width or guessed
    port restriction. Earlier attainment and period closure are separate. -/
theorem twelve_connected (M : List Nat) (bM : bounded M) :
    ∃ Q8 Q9 Q10 Q11 Q12,
    Accept f7 (8::12::(M++[10,4,5])) Q8 ∧ Accept f8 Q8 Q9 ∧
    Accept f1 Q9 Q10 ∧ Accept f10 Q10 Q11 ∧ Accept f1 Q11 Q12 := by
  let e := exitCarry M 1
  let g := exitCarry M.reverse 1
  have be : e≤1 := exit_bound M 1 (by decide) bM
  have bg : g≤1 := exit_bound M.reverse 1 (by decide) (by simpa [bounded] using bM)
  obtain ⟨X,bQ9,h8⟩ := twelve_phase8 (NeutralRunInverse.aligned M 1 1) e g be bg (aligned_bounded _ _ _)
  have h7 := twelve_phase7 M bM
  have h9 := twelve_phase9 X e g be bg bQ9
  have bX : bounded X := fun x hx=>bQ9 x (by simp [hx])
  let c := exitCarry X 1
  let j := exitCarry X.reverse 1
  let q := 5+2*g+j
  let d := 2*e+c
  have bc : c≤1 := exit_bound X 1 (by decide) bX
  have bj : j≤1 := exit_bound X.reverse 1 (by decide) (by simpa [bounded] using bX)
  have hq : 5≤q ∧ q≤8 := by dsimp [q]; omega
  have hd : d≤3 := by dsimp [d]; omega
  obtain ⟨V,bQ11,h10⟩ := twelve_phase10 (NeutralRunInverse.aligned X 1 1) q d hq hd (aligned_bounded _ _ _)
  have hp : 11≤q+6 ∧ q+6≤14 := by omega
  have h11 := phase11_reset_head_tail V (q+6) d hp hd bQ11
  exact ⟨_,_,_,_,_,h7,h8,h9,h10,h11⟩

#print axioms twelve_phase7
#print axioms twelve_phase8
#print axioms twelve_phase9
#print axioms twelve_phase10
#print axioms phase11_reset_head_tail
#print axioms twelve_connected
end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
