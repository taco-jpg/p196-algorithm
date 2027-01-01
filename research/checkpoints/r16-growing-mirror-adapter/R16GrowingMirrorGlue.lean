import NeutralSwitchPhysicalBridge
namespace P196.R16GrowingMirrorGlue
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Row where
  g : Nat
  n : Nat
  left : List Nat
  right : List Nat
  c : Option Nat
  deriving Inhabited

def rows : List Row := [
  ⟨1,4,[11,10],[8,7],some 18⟩,
  ⟨0,3,[2,3,0],[18,15,16],none⟩,
  ⟨0,3,[4,6,1],[17,12,14],none⟩,
  ⟨0,3,[8,12,3],[15,6,10],none⟩,
  ⟨1,3,[17,4,8],[10,14,1],none⟩,
  ⟨0,2,[12,12,18],[0,6,6],some 2⟩,
  ⟨0,2,[6,6,17],[1,12,12],some 4⟩,
  ⟨0,2,[13,13,14],[4,5,5],some 10⟩,
  ⟨1,4,[7,8],[10,11],some 0⟩,
  ⟨0,3,[16,15,18],[0,3,2],none⟩,
  ⟨0,3,[14,12,17],[1,6,4],none⟩,
  ⟨0,3,[10,6,15],[3,12,8],none⟩,
  ⟨1,3,[1,14,10],[8,4,17],none⟩,
  ⟨0,2,[6,6,0],[18,12,12],some 16⟩,
  ⟨0,2,[12,12,1],[17,6,6],some 14⟩,
  ⟨0,2,[5,5,4],[14,13,13],some 8⟩
]
def row (t : Nat) : Row := rows[t % 16]!
def nextPhase (t : Nat) : Nat := (t+1)%16
def body (t k : Nat) : List Nat :=
  (row t).left ++ List.replicate ((row t).n+k) 9 ++ (row t).right
def preQ (t : Nat) : List Nat := (row t).left ++ List.replicate 1 9
def postQ (t : Nat) : List Nat := List.replicate ((row t).n-1) 9 ++ (row t).right

def dec (g n : Nat) : State :=
  ⟨g,n/20,(n/10)%2,if g=0 then -1 else Int.ofNat (n%10),true⟩

def check (s t : State) : List Nat → List Nat → List State → Bool
  | [],[],[] => decide (s=t)
  | a::as,b::bs,p::ps =>
      decide (Transition s a p) && decide (emit s a p.high=b) && check p t as bs ps
  | _,_,_ => false

theorem check_sound (s t : State) (as bs : List Nat) (ps : List State)
    (h : check s t as bs ps=true) : Walk s t as bs := by
  induction as generalizing s bs ps with
  | nil =>
    cases bs <;> cases ps <;> simp [check] at h
    subst t; exact Walk.nil s
  | cons a as ih =>
    cases bs with
    | nil => simp [check] at h
    | cons b bs =>
      cases ps with
      | nil => simp [check] at h
      | cons p ps =>
        simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
        rw [←h.1.2]
        exact Walk.cons h.1.1 (ih p bs ps h.2)

theorem rep (s : State) (k : Nat) (h : Transition s 9 s) (he : emit s 9 s.high=9) :
    Walk s s (List.replicate k 9) (List.replicate k 9) := by
  induction k with
  | zero => exact Walk.nil s
  | succ k ih =>
    simp only [List.replicate_succ]
    simpa only [he] using (Walk.cons h ih)

structure Frame where
  t : Nat
  start : Nat
  loop : Nat
  last : Nat
  guard : List Nat
  a : Nat
  b : Nat
  preY : List Nat
  postY : List Nat
  prePorts : List Nat
  postPorts : List Nat

def frames : List Frame := [
  ⟨0,11,29,18,[],0,3,[2,3,0],[9,9,9,18,15],[32,20,29],[29,29,29,8,18]⟩,
  ⟨0,30,29,18,[],0,3,[2,3,0],[9,9,9,18,15],[32,20,29],[29,29,29,8,18]⟩,
  ⟨1,0,10,30,[],1,2,[4,6,1,9],[9,9,17,12,14],[0,0,10,10],[10,10,30,30,30]⟩,
  ⟨2,0,10,30,[],1,2,[8,12,3,9],[9,9,15,6,10],[0,0,10,10],[10,10,30,30,30]⟩,
  ⟨3,0,10,30,[],1,2,[17,4,8,9],[9,9,10,14,1],[10,20,10,10],[10,10,20,10,30]⟩,
  ⟨4,10,10,1,[7],0,2,[7,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,11,10,1,[8],0,2,[8,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,12,10,1,[9],0,2,[9,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,13,10,1,[10],0,2,[10,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,14,10,1,[11],0,2,[11,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,15,10,1,[12],0,2,[12,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,16,10,1,[13],0,2,[13,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,17,10,1,[14],0,2,[14,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,18,10,1,[15],0,2,[15,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,19,10,1,[16],0,2,[16,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,30,10,1,[8],0,2,[8,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,31,10,1,[9],0,2,[9,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,32,10,1,[10],0,2,[10,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,33,10,1,[11],0,2,[11,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,34,10,1,[12],0,2,[12,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,35,10,1,[13],0,2,[13,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,36,10,1,[14],0,2,[14,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,37,10,1,[15],0,2,[15,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,38,10,1,[16],0,2,[16,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨4,39,10,1,[17],0,2,[17,12,12,18],[9,9,0,6,6],[27,4,19,10],[10,10,31,24,1]⟩,
  ⟨5,30,20,0,[],1,1,[6,6,17,9],[9,1,12,12],[30,30,20,20],[20,0,0,0]⟩,
  ⟨6,20,20,20,[],1,1,[13,13,14,9],[9,4,5,5],[0,10,20,20],[20,10,30,20]⟩,
  ⟨7,10,20,10,[],2,2,[7,8,9,9],[9,9,10,11],[30,30,20,20],[20,0,0,10]⟩,
  ⟨8,9,10,21,[],0,3,[16,15,18],[9,9,9,0,3],[7,19,10],[10,10,10,31,21]⟩,
  ⟨8,28,10,21,[],0,3,[16,15,18],[9,9,9,0,3],[7,19,10],[10,10,10,31,21]⟩,
  ⟨9,30,20,0,[],1,2,[14,12,17,9],[9,9,1,6,4],[30,30,20,20],[20,20,0,0,0]⟩,
  ⟨10,30,20,0,[],1,2,[10,6,15,9],[9,9,3,12,8],[30,30,20,20],[20,20,0,0,0]⟩,
  ⟨11,30,20,0,[],1,2,[1,14,10,9],[9,9,8,4,17],[20,10,20,20],[20,20,10,20,0]⟩,
  ⟨12,0,29,38,[1],0,2,[1,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,1,29,38,[2],0,2,[2,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,2,29,38,[3],0,2,[3,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,3,29,38,[4],0,2,[4,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,4,29,38,[5],0,2,[5,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,5,29,38,[6],0,2,[6,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,6,29,38,[7],0,2,[7,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,7,29,38,[8],0,2,[8,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,8,29,38,[9],0,2,[9,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,9,29,38,[10],0,2,[10,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,20,29,38,[2],0,2,[2,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,21,29,38,[3],0,2,[3,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,22,29,38,[4],0,2,[4,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,23,29,38,[5],0,2,[5,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,24,29,38,[6],0,2,[6,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,25,29,38,[7],0,2,[7,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,26,29,38,[8],0,2,[8,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,27,29,38,[9],0,2,[9,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,28,29,38,[10],0,2,[10,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨12,29,29,38,[11],0,2,[11,6,6,0],[9,9,18,12,12],[12,35,20,29],[29,29,8,15,38]⟩,
  ⟨13,0,10,30,[],1,1,[12,12,1,9],[9,17,6,6],[0,0,10,10],[10,30,30,30]⟩,
  ⟨14,10,10,10,[],1,1,[5,5,4,9],[9,14,13,13],[30,20,10,10],[10,20,0,10]⟩,
  ⟨15,20,10,20,[],2,2,[11,10,9,9],[9,9,8,7],[0,0,10,10],[10,30,30,20]⟩
]

def startState (f : Frame) : State := dec (row f.t).g f.start
def loopState (f : Frame) : State := dec (row f.t).g f.loop
def lastState (f : Frame) : State := dec (row f.t).g f.last

def Valid (f : Frame) : Prop :=
    check (startState f) (loopState f) (preQ f.t) f.preY
       (f.prePorts.map (dec (row f.t).g)) = true ∧
    check (loopState f) (lastState f) (postQ f.t) f.postY
       (f.postPorts.map (dec (row f.t).g)) = true ∧
    Transition (loopState f) 9 (loopState f) ∧
    emit (loopState f) 9 (loopState f).high = 9 ∧
    Terminal (lastState f) (row f.t).c ∧
    terminalCenter (lastState f) (row f.t).c = (row (nextPhase f.t)).c ∧
    f.preY = f.guard ++ (row (nextPhase f.t)).left ++ List.replicate f.a 9 ∧
    f.postY ++ (terminalExtra (lastState f) (row f.t).c).toList =
      List.replicate f.b 9 ++ (row (nextPhase f.t)).right ∧
    f.a+f.b=(row (nextPhase f.t)).n ∧
    0 < (row f.t).n ∧ (row f.t).g≤1

instance (f : Frame) : Decidable (Valid f) := by unfold Valid; infer_instance

theorem frames_checked : frames.all (fun f => decide (Valid f)) = true := by decide +kernel

theorem frames_valid (f : Frame) (hf : f∈frames) : Valid f := by
  exact of_decide_eq_true (List.all_eq_true.mp frames_checked f hf)

theorem repAdd (a b : Nat) :
    List.replicate (a+b) 9=List.replicate a 9++List.replicate b 9 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]; rfl

theorem input_shape (t k : Nat) (hn : 0 < (row t).n) :
    preQ t ++ List.replicate k 9 ++ postQ t = body t k := by
  have h : List.replicate 1 9 ++ List.replicate k 9 ++ List.replicate ((row t).n-1) 9 =
      List.replicate ((row t).n+k) 9 := by
    rw [←repAdd,←repAdd]; congr 1; omega
  calc
    _ = (row t).left ++ (List.replicate 1 9 ++ List.replicate k 9 ++
        List.replicate ((row t).n-1) 9) ++ (row t).right := by
      simp only [preQ,postQ,List.append_assoc]
    _ = _ := by rw [h]; rfl

theorem output_shape (f : Frame) (hf : Valid f) (k : Nat) :
    f.preY ++ List.replicate k 9 ++ f.postY ++
      (terminalExtra (lastState f) (row f.t).c).toList =
      f.guard ++ body (nextPhase f.t) k := by
  obtain ⟨_,_,_,_,_,_,hp,hq,hn,_,_⟩ := hf
  have h : List.replicate f.a 9 ++ List.replicate k 9 ++ List.replicate f.b 9 =
      List.replicate ((row (nextPhase f.t)).n+k) 9 := by
    rw [←repAdd,←repAdd]; congr 1; omega
  calc
    _ = f.preY ++ List.replicate k 9 ++
        (f.postY ++ (terminalExtra (lastState f) (row f.t).c).toList) := by
      simp only [List.append_assoc]
    _ = f.guard ++ (row (nextPhase f.t)).left ++
        (List.replicate f.a 9 ++ List.replicate k 9 ++ List.replicate f.b 9) ++
        (row (nextPhase f.t)).right := by rw [hp,hq]; simp only [List.append_assoc]
    _ = _ := by rw [h]; simp only [body,List.append_assoc]

/-- Full original physical step for any matching head adapter, with an
arbitrarily long protected Opp-nine stock. The adapter may grow. -/
theorem glued_step (f : Frame) (hf : f∈frames) (k : Nat) (A B : List Nat)
    (hA : Walk (initial (row f.t).g) (startState f) A B) :
    CompleteStep ⟨A++body f.t k,(row f.t).c⟩
      ⟨(B++f.guard)++body (nextPhase f.t) k,(row (nextPhase f.t)).c⟩ := by
  have hv := frames_valid f hf
  obtain ⟨hp,hq,hl,he,ht,hc,_,_,_,hn,hg⟩ := hv
  have h1 := check_sound _ _ _ _ _ hp
  have h2 := check_sound _ _ _ _ _ hq
  have hr := rep _ k hl he
  have hw := appendWalk hA (appendWalk (appendWalk h1 hr) h2)
  refine ⟨(row f.t).g,lastState f,B++f.preY++List.replicate k 9++f.postY,hg,?_,ht,?_,hc⟩
  · have hs : A++body f.t k = A++(preQ f.t ++ List.replicate k 9 ++ postQ f.t) := by
      rw [input_shape f.t k hn]
    change Walk (initial (row f.t).g) (lastState f) (A++body f.t k)
      (B++f.preY++List.replicate k 9++f.postY)
    rw [hs]
    simpa only [List.append_assoc] using hw
  · change (B++f.preY++List.replicate k 9++f.postY)++
        (terminalExtra (lastState f) (row f.t).c).toList =
      (B++f.guard)++body (nextPhase f.t) k
    calc
      _ = B++(f.preY++List.replicate k 9++f.postY++
        (terminalExtra (lastState f) (row f.t).c).toList) := by simp only [List.append_assoc]
      _ = _ := by rw [output_shape f (frames_valid f hf) k]; simp only [List.append_assoc]

#print axioms frames_checked
#print axioms glued_step
end P196.R16GrowingMirrorGlue
