import Std
namespace HeavyFGTransport
set_option autoImplicit false
set_option warningAsError true

structure Port where
  l : Nat
  h : Nat
  d : Nat
  deriving DecidableEq, Repr
def p00 : Port := ⟨0,0,0⟩
def p01 : Port := ⟨0,1,0⟩
def p10 : Port := ⟨1,0,0⟩
def p11 : Port := ⟨1,1,0⟩

def Row (g : Bool) (s : Port) (x y : Nat) (t : Port) : Prop :=
  x ≤ 18 ∧ s.l ≤ 1 ∧ s.h ≤ 1 ∧ t.l ≤ 1 ∧ t.h ≤ 1 ∧
  (x+s.l)/10=t.l ∧ (x+t.h)/10=s.h ∧
  (if g then (x+s.l)%10+s.d else (x+s.l)%10+(x+t.h)%10)=y ∧
  t.d=(if g then (x+t.h)%10 else 0)
instance (g : Bool)(s : Port)(x y : Nat)(t : Port) : Decidable (Row g s x y t) := by
  unfold Row
  infer_instance

inductive Walk (g : Bool) : Port → Port → List Nat → List Nat → Prop where
  | nil (s : Port) : Walk g s s [] []
  | cons {s t u : Port} {x y : Nat} {xs ys : List Nat} :
    Row g s x y t → Walk g t u xs ys → Walk g s u (x::xs) (y::ys)

theorem appendWalk {g : Bool}{a b c : Port}{xs ys zs ws : List Nat}
    (h : Walk g a b xs ys)(k : Walk g b c zs ws) :
    Walk g a c (xs++zs) (ys++ws) := by
  induction h with
  | nil => exact k
  | cons h rest ih => exact Walk.cons h (ih k)

def gA : Port := ⟨0,1,0⟩
def gB : Port := ⟨1,0,4⟩
def gC : Port := ⟨1,0,9⟩
def gD : Port := ⟨0,1,5⟩

inductive Tile where
  | plain | turn
  deriving DecidableEq, Repr
def tile : Tile → List Nat
  | .plain => [9,9,9,9]
  | .turn => [14,9,4,9]
def rtile : Tile → List Nat
  | .plain => [9,9,9,9]
  | .turn => [4,4,14,14]
def body : List Tile → List Nat
  | [] => []
  | t::ts => tile t ++ body ts
def rbody : List Tile → List Nat
  | [] => []
  | t::ts => rtile t ++ rbody ts
def stock (ts : List Tile) := List.replicate (4*ts.length) 9

theorem gPrefix :
    Walk true ⟨0,1,1⟩ gA [10,7,9] [1,8,17] := by
  exact Walk.cons (t:=⟨1,0,0⟩) (by decide)
    (Walk.cons (t:=⟨0,1,8⟩) (by decide)
      (Walk.cons (t:=gA) (by decide) (Walk.nil gA)))
theorem gTile (t : Tile) : Walk true gA gA (tile t) (rtile t) := by
  cases t
  · exact Walk.cons (t:=gA) (by decide)
      (Walk.cons (t:=gA) (by decide)
        (Walk.cons (t:=gA) (by decide)
          (Walk.cons (t:=gA) (by decide) (Walk.nil gA))))
  · exact Walk.cons (t:=gB) (by decide)
      (Walk.cons (t:=gC) (by decide)
        (Walk.cons (t:=gD) (by decide)
          (Walk.cons (t:=gA) (by decide) (Walk.nil gA))))
theorem gSuffix : Walk true gA gD [14,9,4] [4,4,14] := by
  exact Walk.cons (t:=gB) (by decide)
    (Walk.cons (t:=gC) (by decide)
      (Walk.cons (t:=gD) (by decide) (Walk.nil gD)))
theorem gCenter :
    16%2=0 ∧ 16≤18 ∧ (16+gD.l)/10=gD.h ∧ (16+gD.l)%10+gD.d=11 := by decide

theorem gBody (ts : List Tile) : Walk true gA gA (body ts) (rbody ts) := by
  induction ts with
  | nil => exact Walk.nil gA
  | cons t ts ih => exact appendWalk (gTile t) ih

theorem f2Prefix : Walk false p00 p10 [1,8,17] [2,17,14] := by
  exact Walk.cons (t:=p00) (by decide)
    (Walk.cons (t:=p01) (by decide)
      (Walk.cons (t:=p10) (by decide) (Walk.nil p10)))
theorem f2Tile (t : Tile) : Walk false p10 p10 (rtile t) [9,9,9,9] := by
  cases t
  · exact Walk.cons (t:=p10) (by decide)
      (Walk.cons (t:=p10) (by decide)
        (Walk.cons (t:=p10) (by decide)
          (Walk.cons (t:=p10) (by decide) (Walk.nil p10))))
  · exact Walk.cons (t:=p00) (by decide)
      (Walk.cons (t:=p01) (by decide)
        (Walk.cons (t:=p11) (by decide)
          (Walk.cons (t:=p10) (by decide) (Walk.nil p10))))
theorem f2Suffix : Walk false p10 p11 [4,4,14,11] [9,9,9,4] := by
  exact Walk.cons (t:=p00) (by decide)
    (Walk.cons (t:=p01) (by decide)
      (Walk.cons (t:=p11) (by decide)
        (Walk.cons (t:=p11) (by decide) (Walk.nil p11))))
theorem f1Prefix : Walk false p00 p10 [2,17,14] [5,15,9] := by
  exact Walk.cons (t:=p01) (by decide)
    (Walk.cons (t:=p11) (by decide)
      (Walk.cons (t:=p10) (by decide) (Walk.nil p10)))
theorem f1Suffix : Walk false p10 p00 [9,9,9,4] [9,9,9,9] := by
  exact Walk.cons (t:=p10) (by decide)
    (Walk.cons (t:=p10) (by decide)
      (Walk.cons (t:=p10) (by decide)
        (Walk.cons (t:=p00) (by decide) (Walk.nil p00))))
theorem stockLoop (n : Nat) :
    Walk false p10 p10 (List.replicate n 9) (List.replicate n 9) := by
  induction n with
  | zero => exact Walk.nil p10
  | succ n ih => exact Walk.cons (t:=p10) (by decide) ih
theorem repadd (a b x : Nat) : List.replicate (a+b) x=List.replicate a x++List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add]
    change x::List.replicate (a+b) x=x::(List.replicate a x++List.replicate b x)
    rw [ih]
theorem stock_cons (t : Tile)(ts : List Tile) :
    stock (t::ts) = [9,9,9,9] ++ stock ts := by
  simp only [stock,List.length_cons]
  have e : 4*(ts.length+1)=4+4*ts.length := by omega
  rw [e,repadd]
  rfl
theorem f2Body (ts : List Tile) : Walk false p10 p10 (rbody ts) (stock ts) := by
  induction ts with
  | nil => exact Walk.nil p10
  | cons t ts ih =>
    rw [rbody,stock_cons]
    exact appendWalk (f2Tile t) ih

def rootPairs (ts : List Tile) := [10,7,9] ++ body ts ++ [14,9,4]
def row1 (ts : List Tile) := [1,8,17] ++ rbody ts ++ [4,4,14,11]
def row2 (ts : List Tile) := [2,17,14] ++ stock ts ++ [9,9,9,4]
def row3 (ts : List Tile) := [5,15,9] ++ stock ts ++ [9,9,9,9]
def row4 (ts : List Tile) := [11,11] ++ List.replicate (4*ts.length+5) 0

theorem completeGBody (ts : List Tile) :
    Walk true ⟨0,1,1⟩ gD (rootPairs ts) ([1,8,17] ++ rbody ts ++ [4,4,14]) := by
  exact appendWalk (appendWalk gPrefix (gBody ts)) gSuffix
theorem completeF2 (ts : List Tile) : Walk false p00 p11 (row1 ts) (row2 ts) :=
  appendWalk (appendWalk f2Prefix (f2Body ts)) f2Suffix
theorem completeF1 (ts : List Tile) : Walk false p00 p00 (row2 ts) (row3 ts) :=
  appendWalk (appendWalk f1Prefix (stockLoop (4*ts.length))) f1Suffix
theorem fHitPrefix : Walk false p00 p11 [5,15] [11,11] := by
  exact Walk.cons (t:=p01) (by decide)
    (Walk.cons (t:=p11) (by decide) (Walk.nil p11))
theorem fHitStock (n : Nat) :
    Walk false p11 p11 (List.replicate n 9) (List.replicate n 0) := by
  induction n with
  | zero => exact Walk.nil p11
  | succ n ih => exact Walk.cons (t:=p11) (by decide) ih
theorem row3_eq (ts : List Tile) : row3 ts=[5,15]++List.replicate (4*ts.length+5) 9 := by
  unfold row3 stock
  have e : 4*ts.length+5=1+(4*ts.length+4) := by omega
  rw [e,repadd 1,repadd (4*ts.length) 4]
  simp [List.append_assoc]
theorem completeFHit (ts : List Tile) : Walk false p00 p11 (row3 ts) (row4 ts) := by
  rw [row3_eq]
  exact appendWalk fHitPrefix (fHitStock (4*ts.length+5))

def splitWeight (q : Nat) := ((List.range 10).filter fun d => d ≤ q && q-d ≤ 9).length
def mass : List Nat → Nat
  | [] => 1
  | q::qs => splitWeight q * mass qs
theorem mass_append (a b : List Nat) : mass (a++b)=mass a*mass b := by
  induction a with
  | nil => simp [mass]
  | cons q qs ih => simp [mass,ih,Nat.mul_assoc]
theorem mass_tile_plain : mass (tile .plain)=10000 := by decide
theorem mass_tile_turn : mass (tile .turn)=2500 := by decide
theorem mass_prefix : mass [10,7,9]=720 := by decide
theorem mass_suffix : mass [14,9,4]=250 := by decide
theorem mass_root (ts : List Tile) : mass (rootPairs ts)=180000*mass (body ts) := by
  unfold rootPairs
  rw [mass_append,mass_append,mass_prefix,mass_suffix]
  omega

def words : Nat → List (List Nat)
  | 0 => [[]]
  | r+1 => ((words r).map fun w => tile .plain ++ w) ++
      ((words r).map fun w => tile .turn ++ w)
def sumMass : List (List Nat) → Nat
  | [] => 0
  | a::as => mass a + sumMass as
theorem sumMass_append (a b : List (List Nat)) :
    sumMass (a++b)=sumMass a+sumMass b := by
  induction a with
  | nil => simp [sumMass]
  | cons a as ih => simp [sumMass,ih,Nat.add_assoc]
theorem sumMass_map (p : List Nat)(as : List (List Nat)) :
    sumMass (as.map fun a => p++a)=mass p * sumMass as := by
  induction as with
  | nil => simp [sumMass]
  | cons a as ih => simp [sumMass,mass_append,ih,Nat.mul_add]
theorem allWordMass (r : Nat) : sumMass (words r)=12500^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [words,sumMass_append,sumMass_map,sumMass_map,mass_tile_plain,mass_tile_turn,ih,Nat.pow_succ]
    omega

theorem sumMass_wrap (as : List (List Nat)) :
    sumMass (as.map fun a => [10,7,9]++a++[14,9,4])=180000*sumMass as := by
  induction as with
  | nil => simp [sumMass]
  | cons a as ih =>
    simp only [List.map_cons,sumMass,ih,mass_append,mass_prefix,mass_suffix]
    omega
theorem full_weight (r : Nat) :
    sumMass ((words r).map fun a => [10,7,9]++a++[14,9,4])=180000*12500^r := by
  rw [sumMass_wrap,allWordMass]
structure Four where
  s00 : Nat
  s01 : Nat
  s11 : Nat
  s10 : Nat
def diag (a : Four) := a.s00+a.s11
def opp (a : Four) := a.s01+a.s10
def transfer (w : Nat)(a : Four) : Four :=
  ⟨a.s10,a.s00+w*a.s01,a.s01,a.s11+w*a.s10⟩
theorem aggregate (w : Nat)(a : Four) :
    diag (transfer w a)=opp a ∧ opp (transfer w a)=diag a+w*opp a := by
  simp [diag,opp,transfer,Nat.mul_add]
  omega
def stepCount (w : Nat)(d o : Nat) : Nat × Nat := (o,d+w*o)
def counts (w : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => stepCount w (counts w n).1 (counts w n).2
theorem count_recurrence (w n : Nat) :
    (counts w (n+2)).1=(counts w n).1+w*(counts w (n+1)).1 := by
  simp [counts,stepCount]
def slot (x : Nat) (s : Port) (t : Port) : Prop := Row false s x 9 t
set_option maxHeartbeats 0 in
theorem nine_edges (l h a b x : Nat) (hl:l≤1)(hh:h≤1)(ha:a≤1)(hb:b≤1)(_hx:x≤18) :
    slot x ⟨l,h,0⟩ ⟨a,b,0⟩ ↔
    (l=0∧h=0∧a=0∧b=1∧x=4) ∨
    (l=0∧h=1∧a=0∧b=1∧x=9) ∨
    (l=0∧h=1∧a=1∧b=1∧x=14) ∨
    (l=1∧h=1∧a=1∧b=0∧x=14) ∨
    (l=1∧h=0∧a=1∧b=0∧x=9) ∨
    (l=1∧h=0∧a=0∧b=0∧x=4) := by
  have el : l=0 ∨ l=1 := by omega
  have eh : h=0 ∨ h=1 := by omega
  have ea : a=0 ∨ a=1 := by omega
  have eb : b=0 ∨ b=1 := by omega
  rcases el with rfl|rfl <;> rcases eh with rfl|rfl <;>
    rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;>
    simp [slot,Row] <;> omega

def alt : List Nat → Int
  | [] => 0
  | q::qs => Int.ofNat q - alt qs
theorem alt_tile (t : Tile) : alt (tile t)=0 := by cases t <;> decide
theorem alt_tile_append (t : Tile)(xs : List Nat) :
    alt (tile t ++ xs)=alt xs := by cases t <;> simp [tile,alt] <;> omega
theorem alt_body_suffix (ts : List Tile) :
    alt (body ts ++ [14,9,4])=9 := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    rw [body,List.append_assoc,alt_tile_append,ih]
theorem alt_root (ts : List Tile) : alt (rootPairs ts)=3 := by
  unfold rootPairs
  rw [List.append_assoc]
  simp only [List.cons_append,List.nil_append,alt]
  rw [alt_body_suffix]; decide
theorem mod11_charge (ts : List Tile) : alt (rootPairs ts)+8=11 := by
  rw [alt_root]; decide

theorem body_length (ts : List Tile) : (body ts).length=4*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [body,tile,ih] <;> omega
theorem root_width (ts : List Tile) : 2*(rootPairs ts).length+1=8*ts.length+13 := by
  simp [rootPairs,body_length]; omega
theorem heavy_width (ts : List Tile) : 2*(row3 ts).length=8*ts.length+14 := by
  rw [row3_eq]
  simp; omega
theorem tile_inj (ts us : List Tile)(h : body ts=body us) : ts=us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      have e:=congrArg List.length h
      simp [body_length] at e
      omega
  | cons t ts ih =>
    cases us with
    | nil =>
      have e:=congrArg List.length h
      simp [body_length] at e
      omega
    | cons u us =>
      have ht:t=u := by
        have e:=congrArg List.head? h
        cases t <;> cases u <;> simp_all [tile,body]
      subst u
      have e:=congrArg (List.drop 4) h
      have et : body ts=body us := by cases t <;> simpa [body,tile] using e
      rw [ih us et]
theorem all_split_growth (n : Nat) :
    180000*12500^(n+11)>2000000*10000^(n+11) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+11=n+11+1 by omega,Nat.pow_succ 12500 (n+11),Nat.pow_succ 10000 (n+11)]
    have h : 2000000*10000^(n+11)*10000 < 180000*12500^(n+11)*10000 :=
      Nat.mul_lt_mul_of_pos_right ih (by decide)
    have e : 180000*12500^(n+11)*10000 ≤ 180000*12500^(n+11)*12500 :=
      Nat.mul_le_mul_left _ (by decide)
    simpa only [←Nat.mul_assoc] using Nat.lt_of_lt_of_le h e

#print axioms aggregate
#print axioms full_weight
#print axioms root_width
#print axioms heavy_width
#print axioms tile_inj
#print axioms all_split_growth
#print axioms completeGBody
#print axioms completeF2
#print axioms completeF1
#print axioms completeFHit
#print axioms gCenter
#print axioms allWordMass
#print axioms mass_root
#print axioms nine_edges
#print axioms count_recurrence
#print axioms mod11_charge
end HeavyFGTransport
