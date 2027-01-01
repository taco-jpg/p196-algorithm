import P196.Boundaries.Seam152.CarrySeparation.TraceExit

/-! Exact aligned (no-growth) decimal neutral-run inverse. This is a local
raw normalization theorem; exterior ports are not freely asserted. -/
namespace N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation
set_option Elab.async false

def aligned (A : List Nat) (l h : Nat) : List Nat :=
  List.zipWith (·+·) (digits A l) (digits A.reverse h).reverse

theorem exit_append (A B : List Nat) (c : Nat) :
    exitCarry (A++B) c = exitCarry B (exitCarry A c) := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => exact ih ((a+c)/10)

theorem digits_append (A B : List Nat) (c : Nat) :
    digits (A++B) c = digits A c ++ digits B (exitCarry A c) := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, digits, exitCarry, ih]

theorem exit_bound (A : List Nat) (c : Nat) (hc : c ≤ 1)
    (hA : ∀ x ∈ A, x ≤ 18) : exitCarry A c ≤ 1 := by
  induction A generalizing c with
  | nil => exact hc
  | cons a A ih =>
    have ha := hA a (by simp)
    exact ih ((a+c)/10) (by omega) (fun x hx => hA x (by simp [hx]))

theorem aligned_cons (a : Nat) (A : List Nat) (l h : Nat) :
    aligned (a::A) l h = ((a+l)%10 + (a+exitCarry A.reverse h)%10) ::
      aligned A ((a+l)/10) h := by
  simp only [aligned, digits, List.reverse_cons, digits_append, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.zipWith_cons_cons]

-- Boundary state is (leftward-position low inlet, high exit), encoded
-- clockwise as 00,01,11,10. The paired high scan runs in reverse.
def state (l h : Nat) : Nat := if l = 0 then h else 3-h

def tick (s : Nat) : Nat := (s+1)%4

def tile (s : Nat) : Nat := if s=1 ∨ s=2 then 14 else 4

def canHold (s : Nat) : Prop := s=1 ∨ s=3

theorem state_bound (l h : Nat) :
    (hl : l≤1) →
    (hh : h≤1) →
    (state l h < 4) := fun _hl hh => by
  unfold state; split <;> omega

theorem state_injective (l h l' h' : Nat) (hl : l≤1) (hh : h≤1)
    (hl' : l'≤1) (hh' : h'≤1) (hs : state l h = state l' h') : l=l' ∧ h=h' := by
  unfold state at hs
  split at hs <;> split at hs <;> omega

-- Complete scalar classification, including the actual two output carries.
theorem neutral_cell (x l h : Nat) (hx : x≤18) (hl : l≤1) (hh : h≤1) :
    let s := state l ((x+h)/10)
    let t := state ((x+l)/10) h
    ((x+l)%10+(x+h)%10 = 9) ↔
      (x=9 ∧ canHold s ∧ t=s) ∨ (x=tile s ∧ t=tick s) := by
  have hf : ∀ x : Fin 19, ∀ l h : Fin 2,
      let s := state l.val ((x.val+h.val)/10)
      let t := state ((x.val+l.val)/10) h.val
      ((x.val+l.val)%10+(x.val+h.val)%10 = 9) ↔
        (x.val=9 ∧ canHold s ∧ t=s) ∨ (x.val=tile s ∧ t=tick s) := by
    unfold canHold; decide +kernel
  exact hf ⟨x, by omega⟩ ⟨l, by omega⟩ ⟨h, by omega⟩

-- For arbitrary outputs, non-neutral columns have only one predecessor
-- coefficient and one next pair of carries when both left ports are fixed.
theorem nonnine_cell_unique (x y l h j : Nat) :
    (hx : x≤18) →
    (hy : y≤18) →
    (hl : l≤1) →
    (hh : h≤1) →
    (hj : j≤1) →
    (hout : (x+h)/10 = (y+j)/10) →
    (hd : (x+l)%10+(x+h)%10 = (y+l)%10+(y+j)%10) →
    (hn : (x+l)%10+(x+h)%10 ≠ 9) →
    (x=y ∧ h=j) := fun _hx _hy hl hh hj hout hd hn => by
  omega

-- A completely symbolic grammar: only actual neutral holds or a four-state
-- rotation, with no arbitrary carry guesses in the middle of the run.
inductive Route : Nat → List Nat → Nat → Prop where
  | nil (s : Nat) : Route s [] s
  | hold {s t : Nat} {A : List Nat} (hs : canHold s) (r : Route s A t) : Route s (9::A) t
  | move {s t : Nat} {A : List Nat} (r : Route (tick s) A t) : Route s (tile s::A) t

theorem actual_to_route (A : List Nat) (l h : Nat) (hl : l≤1) (hh : h≤1)
    (hA : ∀ x ∈ A, x≤18) :
    aligned A l h = List.replicate A.length 9 →
      Route (state l (exitCarry A.reverse h)) A (state (exitCarry A l) h) := by
  induction A generalizing l with
  | nil => intro; exact Route.nil _
  | cons a A ih =>
    have ha := hA a (by simp)
    have hB : ∀ x ∈ A, x≤18 := fun x hx => hA x (by simp [hx])
    have he : (a+l)/10 ≤ 1 := by omega
    have hd : exitCarry A.reverse h ≤ 1 := exit_bound _ _ hh (by simpa using hB)
    have hrev : exitCarry (a::A).reverse h = (a+exitCarry A.reverse h)/10 := by
      rw [List.reverse_cons, exit_append]; rfl
    rw [aligned_cons, List.length_cons, List.replicate_succ, List.cons.injEq, hrev]
    intro ⟨hcell, hrest⟩
    have hr := ih ((a+l)/10) he hB hrest
    change Route (state l ((a+exitCarry A.reverse h)/10)) (a::A)
      (state (exitCarry A ((a+l)/10)) h)
    rcases (neutral_cell a l (exitCarry A.reverse h) ha hl hd).mp hcell with ⟨ha',hs,ht⟩|⟨ha',ht⟩
    · rw [ha']; rw [ha'] at hs ht hr
      exact Route.hold hs (ht ▸ hr)
    · -- Preserve the dependent occurrence of a in the boundary state.
      have hroute := Route.move (ht ▸ hr)
      rw [← ha'] at hroute
      exact hroute

-- Decode the two physical boundary carry bits from the four states.
def leftBit (s : Nat) : Nat := if s<2 then 0 else 1
def rightBit (s : Nat) : Nat := if s=1 ∨ s=2 then 1 else 0

theorem decode_state (l h : Nat) (hl : l≤1) (hh : h≤1) :
    leftBit (state l h) = l ∧ rightBit (state l h) = h := by
  have h1 : l=0 ∨ l=1 := by omega
  have h2 : h=0 ∨ h=1 := by omega
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> decide

theorem move_digits (s : Nat) (hs : s<4) :
    (tile s + leftBit s)/10 = leftBit (tick s) ∧
    (tile s + rightBit (tick s))/10 = rightBit s ∧
    (tile s + leftBit s)%10 + (tile s + rightBit (tick s))%10 = 9 := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem hold_digits (s : Nat) (hs : canHold s) :
    (9 + leftBit s)/10 = leftBit s ∧
    (9 + rightBit s)/10 = rightBit s ∧
    (9 + leftBit s)%10 + (9 + rightBit s)%10 = 9 := by
  rcases hs with rfl|rfl <;> decide

/-- Every symbolic route is an attained normalization with its decoded
boundary carries, not just a locally consistent set of scalar equations. -/
theorem route_to_actual {s t : Nat} {A : List Nat} (r : Route s A t) (hs : s<4) :
    t<4 ∧ exitCarry A (leftBit s) = leftBit t ∧
    exitCarry A.reverse (rightBit t) = rightBit s ∧
    aligned A (leftBit s) (rightBit t) = List.replicate A.length 9 := by
  induction r with
  | nil s => exact ⟨hs,rfl,rfl,rfl⟩
  | @hold s t A hc r ih =>
    obtain ⟨ht,hl,hh,hd⟩ := ih hs
    obtain ⟨el,eh,ed⟩ := hold_digits s hc
    refine ⟨ht,?_,?_,?_⟩
    · simp only [exitCarry,el,hl]
    · rw [List.reverse_cons,exit_append,hh]; exact eh
    · rw [aligned_cons, hh, el, ed, hd]; rfl
  | @move s t A r ih =>
    obtain ⟨ht,hl,hh,hd⟩ := ih (by unfold tick; omega)
    obtain ⟨el,eh,ed⟩ := move_digits s hs
    refine ⟨ht,?_,?_,?_⟩
    · simp only [exitCarry,el,hl]
    · rw [List.reverse_cons,exit_append,hh]; exact eh
    · rw [aligned_cons, hh, el, ed, hd]; rfl

/-- Exact inverse grammar with all four specified boundary carries. -/
theorem neutral_ports_iff (A : List Nat) (li he le hi : Nat)
    (hli : li≤1) (hhe : he≤1) (hle : le≤1) (hhi : hi≤1)
    (hA : ∀ x ∈ A, x≤18) :
    (exitCarry A li=le ∧ exitCarry A.reverse hi=he ∧
      aligned A li hi = List.replicate A.length 9) ↔
    Route (state li he) A (state le hi) := by
  constructor
  · rintro ⟨el,eh,hd⟩
    have r := actual_to_route A li hi hli hhi hA hd
    rwa [el,eh] at r
  · intro r
    obtain ⟨_,el,eh,hd⟩ := route_to_actual r (state_bound li he hli hhe)
    obtain ⟨dl,dh⟩ := decode_state li he hli hhe
    obtain ⟨dl',dh'⟩ := decode_state le hi hle hhi
    simp only [dl,dl',dh,dh'] at el eh hd
    exact ⟨el,eh,hd⟩

-- Strip precisely the actual neutral holds. The remaining coefficients are
-- a prefix of the rotated 4,14,14,4 cycle (no other source symbols).
def nonneutralCount (A : List Nat) : Nat := (A.filter (· != 9)).length

def cycleWord (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => tile s :: cycleWord (tick s) n

theorem route_strip {s t : Nat} {A : List Nat} (r : Route s A t) :
    A.filter (· != 9) = cycleWord s (nonneutralCount A) := by
  induction r with
  | nil => rfl
  | @hold s t A hs r ih => simpa [nonneutralCount] using ih
  | @move s t A r ih =>
    have hn : tile s ≠ 9 := by unfold tile; split <;> decide
    simp [nonneutralCount, hn, cycleWord] at *
    exact ih

theorem route_phase {s t : Nat} {A : List Nat} (r : Route s A t) (hs : s<4) :
    t = (s+nonneutralCount A)%4 := by
  induction r with
  | nil => simp [nonneutralCount,Nat.mod_eq_of_lt hs]
  | @hold s t A hc r ih => simpa [nonneutralCount] using ih hs
  | @move s t A r ih =>
    have hn : tile s ≠ 9 := by unfold tile; split <;> decide
    rw [ih (by unfold tick; omega)]
    simp [nonneutralCount, hn, tick]
    omega

-- An aligned block composes exactly with its neighbours; both carry inlets
-- are computed from the genuine neighbouring source words.
theorem aligned_append (A B : List Nat) (l h : Nat) :
    aligned (A++B) l h = aligned A l (exitCarry B.reverse h) ++
      aligned B (exitCarry A l) h := by
  unfold aligned
  rw [digits_append, List.reverse_append, digits_append, List.reverse_append]
  exact List.zipWith_append (by simp [digits_length])

/-- Boundary-neutral replacement works inside an arbitrary surrounding
source, not merely when the block is normalized in isolation. -/
theorem replace_aligned (P A B S : List Nat) (l h : Nat)
    (hl : exitCarry A (exitCarry P l) = exitCarry B (exitCarry P l))
    (hh : exitCarry A.reverse (exitCarry S.reverse h) =
      exitCarry B.reverse (exitCarry S.reverse h))
    (hm : aligned A (exitCarry P l) (exitCarry S.reverse h) =
      aligned B (exitCarry P l) (exitCarry S.reverse h)) :
    aligned (P++A++S) l h = aligned (P++B++S) l h ∧
    exitCarry (P++A++S) l = exitCarry (P++B++S) l ∧
    exitCarry (P++A++S).reverse h = exitCarry (P++B++S).reverse h := by
  simp only [aligned_append, exit_append, List.reverse_append, hl, hh, hm, and_self]

/-- An odd-frame middle window has one extra border coordinate, which is
retained. The replacement theorem therefore does not discard a moving cut. -/
theorem odd_window (A L R : List Nat) (l h : Nat) :
    window A l h L [] R = aligned A l h ++ List.zipWith (·+·) L R := by
  unfold window aligned
  rw [List.nil_append, List.zipWith_append (by simp [digits_length])]

-- A genuine local four-cell refill. Arbitrary strings of 9 can be inserted
-- at either mixed-carry state; these are independent lengths, not free bits.
theorem route_append {s t u : Nat} {A B : List Nat} (r : Route s A t) (q : Route t B u) :
    Route s (A++B) u := by
  induction r with
  | nil => exact q
  | hold hc r ih => exact Route.hold hc (ih q)
  | move r ih => exact Route.move (ih q)

theorem route_nines (s n : Nat) (hs : canHold s) : Route s (List.replicate n 9) s := by
  induction n with
  | zero => exact Route.nil s
  | succ n ih => exact Route.hold hs ih

theorem cycle01 : Route 1 [14,14,4,4] 1 := by
  exact Route.move (Route.move (Route.move (Route.move (Route.nil 1))))

theorem cycle10 : Route 3 [4,4,14,14] 3 := by
  exact Route.move (Route.move (Route.move (Route.move (Route.nil 3))))

/-- A block with actual mixed carries may spend any four neutral positions
on a complete nonneutral rotation, without changing the odd target or exits.
This is a local inverse repair, not an accepted even/odd two-step cycle. -/
theorem replace_four_nines01 (p q : Nat) :
    let A := List.replicate p 9 ++ [14,14,4,4] ++ List.replicate q 9
    exitCarry A 0 = 0 ∧ exitCarry A.reverse 1 = 1 ∧
      aligned A 0 1 = List.replicate A.length 9 := by
  dsimp only
  have r := route_append (route_append (route_nines 1 p (Or.inl rfl)) cycle01)
    (route_nines 1 q (Or.inl rfl))
  exact (route_to_actual r (by decide)).2

theorem replace_four_nines10 (p q : Nat) :
    let A := List.replicate p 9 ++ [4,4,14,14] ++ List.replicate q 9
    exitCarry A 1 = 1 ∧ exitCarry A.reverse 0 = 0 ∧
      aligned A 1 0 = List.replicate A.length 9 := by
  dsimp only
  have r := route_append (route_append (route_nines 3 p (Or.inr rfl)) cycle10)
    (route_nines 3 q (Or.inr rfl))
  exact (route_to_actual r (by decide)).2

-- The exact mass of a run is fixed by its length and boundary states.
def potential (s : Nat) : Int := if s=1 then -5 else if s=3 then 5 else 0

theorem move_mass (s : Nat) (hs : s<4) :
    (tile s : Int) - 9 = potential (tick s) - potential s := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem route_mass {s t : Nat} {A : List Nat} (r : Route s A t) (hs : s<4) :
    (A.sum : Int) = 9 * (A.length : Int) + potential t - potential s := by
  induction r with
  | nil => simp
  | @hold s t A hc r ih =>
    have h := ih hs
    simp only [List.sum_cons,List.length_cons,Int.natCast_add]
    omega
  | @move s t A r ih =>
    have h := ih (by unfold tick; omega)
    have hp := move_mass s hs
    simp only [List.sum_cons,List.length_cons,Int.natCast_add]
    omega

/-- Equal-length grammar routes with the same endpoints may replace one
another anywhere in a full odd source. The two actual outer scans, their
exit-dependent borders, and the complete window all remain unchanged. -/
theorem replace_routes_in_window (P A B S L R : List Nat) (l h s t : Nat)
    (hs : s<4) (ra : Route s A t) (rb : Route s B t) (hlen : A.length=B.length)
    (hl : exitCarry P l=leftBit s) (hh : exitCarry S.reverse h=rightBit t) :
    window (P++A++S) l h L [] R = window (P++B++S) l h L [] R ∧
    exitCarry (P++A++S) l = exitCarry (P++B++S) l ∧
    exitCarry (P++A++S).reverse h = exitCarry (P++B++S).reverse h := by
  obtain ⟨_,al,ah,am⟩ := route_to_actual ra hs
  obtain ⟨_,bl,bh,bm⟩ := route_to_actual rb hs
  obtain ⟨hm,el,eh⟩ := replace_aligned P A B S l h
    (by rw [hl,al,bl]) (by rw [hh,ah,bh]) (by rw [hl,hh,am,bm,hlen])
  exact ⟨by rw [odd_window,odd_window,hm],el,eh⟩

/-- The fixed 01-oriented replacement is valid inside arbitrary physical
prefix and suffix words whenever the actual computed inlets are 0 and 1. -/
theorem replace_four_in_window01 (P S L R : List Nat) (l h p q : Nat)
    (hl : exitCarry P l=0) (hh : exitCarry S.reverse h=1) :
    let A := List.replicate (p+4+q) 9
    let B := List.replicate p 9 ++ [14,14,4,4] ++ List.replicate q 9
    window (P++A++S) l h L [] R = window (P++B++S) l h L [] R ∧
    exitCarry (P++A++S) l = exitCarry (P++B++S) l ∧
    exitCarry (P++A++S).reverse h = exitCarry (P++B++S).reverse h := by
  dsimp only
  apply replace_routes_in_window P _ _ S L R l h 1 1 (by decide)
    (route_nines 1 _ (Or.inl rfl))
    (route_append (route_append (route_nines 1 p (Or.inl rfl)) cycle01)
      (route_nines 1 q (Or.inl rfl)))
  · simp; omega
  · exact hl
  · exact hh

theorem replace_four_in_window10 (P S L R : List Nat) (l h p q : Nat)
    (hl : exitCarry P l=1) (hh : exitCarry S.reverse h=0) :
    let A := List.replicate (p+4+q) 9
    let B := List.replicate p 9 ++ [4,4,14,14] ++ List.replicate q 9
    window (P++A++S) l h L [] R = window (P++B++S) l h L [] R ∧
    exitCarry (P++A++S) l = exitCarry (P++B++S) l ∧
    exitCarry (P++A++S).reverse h = exitCarry (P++B++S).reverse h := by
  dsimp only
  apply replace_routes_in_window P _ _ S L R l h 3 3 (by decide)
    (route_nines 3 _ (Or.inr rfl))
    (route_append (route_append (route_nines 3 p (Or.inr rfl)) cycle10)
      (route_nines 3 q (Or.inr rfl)))
  · simp; omega
  · exact hl
  · exact hh

-- Specialization to the published terminal-four phase-five source, whose
-- free U is followed by [0,10] in the phase17-compatible refinement.
-- The public report gives this exact source factorization. Both inlets to U
-- are computed here from the actual surrounding literals, not supplied bits.
def terminalPrefix : List Nat := [3,4,11,9,3,10]
def terminalSuffix : List Nat := [0,10,0,0,11,3,6,5,2]

theorem terminal_four_inlets (l h : Nat) (hl : l≤1) (hh : h≤1) :
    exitCarry terminalPrefix l=1 ∧ exitCarry terminalSuffix.reverse h=0 := by
  have h1 : l=0 ∨ l=1 := by omega
  have h2 : h=0 ∨ h=1 := by omega
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> decide

theorem terminal_four_neutral_repair (l h p q : Nat) (L R : List Nat)
    (hl : l≤1) (hh : h≤1) :
    let A := terminalPrefix ++ List.replicate (p+4+q) 9 ++ terminalSuffix
    let B := terminalPrefix ++ (List.replicate p 9 ++ [4,4,14,14] ++ List.replicate q 9) ++ terminalSuffix
    window A l h L [] R = window B l h L [] R ∧
    exitCarry A l = exitCarry B l ∧ exitCarry A.reverse h = exitCarry B.reverse h := by
  exact replace_four_in_window10 terminalPrefix terminalSuffix L R l h p q
    (terminal_four_inlets l h hl hh).1 (terminal_four_inlets l h hl hh).2

#print axioms terminal_four_inlets
#print axioms terminal_four_neutral_repair
#print axioms replace_routes_in_window
#print axioms replace_four_in_window01
#print axioms replace_four_in_window10
#print axioms aligned_append
#print axioms replace_aligned
#print axioms odd_window
#print axioms route_append
#print axioms route_nines
#print axioms cycle01
#print axioms cycle10
#print axioms replace_four_nines01
#print axioms replace_four_nines10
#print axioms move_mass
#print axioms route_mass
#print axioms exit_append
#print axioms digits_append
#print axioms exit_bound
#print axioms aligned_cons
#print axioms state_bound
#print axioms state_injective
#print axioms neutral_cell
#print axioms nonnine_cell_unique
#print axioms actual_to_route
#print axioms decode_state
#print axioms move_digits
#print axioms hold_digits
#print axioms route_to_actual
#print axioms neutral_ports_iff
#print axioms route_strip
#print axioms route_phase
end N152CarrySeparation.NeutralRunInverse
