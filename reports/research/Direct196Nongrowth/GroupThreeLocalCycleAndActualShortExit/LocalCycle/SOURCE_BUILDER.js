const c=input.certificate;
function state(v){return "⟨"+[0,3,6,9,12].map(i=>"⟨"+v.slice(i,i+3).join(",")+ "⟩").join(",")+"⟩";}
const ns="P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle";
const header=`import Std

/-!
SOURCE_ONLY_UNCOMPILED.
Exact local obstruction to a uniform short K-nine bound using only
X/W/V/S/M coefficients and carries with clocks [1,0,0,0,1].
The certificate starts at retained column7 upstream row443, M6=12/M7=15.
Finite widths, global reflected symmetry, centers and actual196 reachability
are not asserted. This is not a P196 return cycle.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace ${ns}

structure Port where
  q : Nat
  lowNext : Nat
  reflectedNext : Nat
  deriving DecidableEq

structure State where
  x : Port
  w : Port
  v : Port
  s : Port
  m : Port
  deriving DecidableEq

def Bounded (a : Port) : Prop :=
  a.q ≤ 18 ∧ a.lowNext ≤ 1 ∧ a.reflectedNext ≤ 1

instance (a : Port) : Decidable (Bounded a) := by
  unfold Bounded
  infer_instance

def PortStep (previous current : Port) : Prop :=
  Bounded previous ∧ Bounded current ∧
  current.lowNext = (current.q + previous.lowNext) / 10 ∧
  previous.reflectedNext = (current.q + current.reflectedNext) / 10

instance (previous current : Port) : Decidable (PortStep previous current) := by
  unfold PortStep
  infer_instance

def growingEmission (previous current : Port) : Nat :=
  (current.q + previous.lowNext) % 10 +
  (previous.q + previous.reflectedNext) % 10

def nongrowingEmission (previous current : Port) : Nat :=
  (current.q + previous.lowNext) % 10 +
  (current.q + current.reflectedNext) % 10

def Step (previous current : State) : Prop :=
  PortStep previous.x current.x ∧
  PortStep previous.w current.w ∧
  PortStep previous.v current.v ∧
  PortStep previous.s current.s ∧
  PortStep previous.m current.m ∧
  growingEmission previous.x current.x = current.w.q ∧
  nongrowingEmission previous.w current.w = current.v.q ∧
  nongrowingEmission previous.v current.v = current.s.q ∧
  nongrowingEmission previous.s current.s = current.m.q ∧
  growingEmission previous.m current.m = 9

instance (previous current : State) : Decidable (Step previous current) := by
  unfold Step
  infer_instance

def HasInfiniteRun (initial : State) : Prop :=
  ∃ run : Nat → State, run 0 = initial ∧
    ∀ n, Step (run n) (run (n+1))

private theorem prepend_run (start next : State)
    (hStep : Step start next) (hNext : HasInfiniteRun next) :
    HasInfiniteRun start := by
  obtain ⟨run,hZero,hRun⟩ := hNext
  refine ⟨(fun n => match n with | 0 => start | k+1 => run k), rfl, ?_⟩
  intro n
  cases n with
  | zero => simpa only [hZero] using hStep
  | succ n => exact hRun n

def chainValid (start finish : State) : List State → Bool
  | [] => decide (Step start finish)
  | next :: rest =>
      decide (Step start next) && chainValid next finish rest

private theorem chain_to_run (start finish : State) (middle : List State)
    (hChain : chainValid start finish middle = true)
    (hFinish : HasInfiniteRun finish) : HasInfiniteRun start := by
  induction middle generalizing start with
  | nil =>
      exact prepend_run start finish (of_decide_eq_true hChain) hFinish
  | cons next rest ih =>
      have hs : decide (Step start next) = true ∧
          chainValid next finish rest = true := Bool.and_eq_true.mp hChain
      exact prepend_run start next (of_decide_eq_true hs.1) (ih next hs.2)

`;
const defs=c.cycle_states.map((v,i)=>"def cycle"+i+" : State := "+state(v)+"\n").join("");
const cycleType=c.cycle_states.map((_,i)=>"Step cycle"+i+" cycle"+((i+1)%6)).join(" ∧\n  ");
const periodic=`
def periodic (n : Nat) : State :=
  match n % 6 with
  | 0 => cycle0
  | 1 => cycle1
  | 2 => cycle2
  | 3 => cycle3
  | 4 => cycle4
  | _ => cycle5

theorem cycle_valid :
  ${cycleType} := by
  decide

theorem periodic_step (n : Nat) :
    Step (periodic n) (periodic (n+1)) := by
  have hBound : n % 6 < 6 := Nat.mod_lt n (by decide)
  have hNext : (n+1) % 6 = (n % 6+1) % 6 := by omega
  have hCases : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨
      n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  have hCycle := cycle_valid
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
`;
const projections=[".1",".2.1",".2.2.1",".2.2.2.1",".2.2.2.2.1",".2.2.2.2.2"];
const branches=projections.map((p,i)=>"  · simpa only [periodic,hNext,h"+i+",Nat.reduceAdd,Nat.reduceMod] using hCycle"+p+"\n").join("");
const middle=c.path_states.slice(1,-1).map(state).join(",\n    ");
const tail=`
def seed : State := ${state(c.seed_state)}

def prefixMiddle : List State :=
  [${middle}]

theorem seed_path_valid : chainValid seed cycle0 prefixMiddle = true := by
  decide

theorem seed_has_infinite_local_run : HasInfiniteRun seed := by
  have hCycle : HasInfiniteRun cycle0 :=
    ⟨periodic, rfl, periodic_step⟩
  exact chain_to_run seed cycle0 prefixMiddle seed_path_valid hCycle

theorem arbitrarily_long_seeded_run (length : Nat) :
    ∃ run : Nat → State, run 0 = seed ∧
      ∀ i, i < length → Step (run i) (run (i+1)) := by
  obtain ⟨run,hZero,hRun⟩ := seed_has_infinite_local_run
  exact ⟨run,hZero,fun i _ => hRun i⟩

#print axioms cycle_valid
#print axioms periodic_step
#print axioms seed_path_valid
#print axioms seed_has_infinite_local_run
#print axioms arbitrarily_long_seeded_run
end ${ns}
`;
const source=header+defs+periodic+branches+tail;
const audit=`import ${ns}
set_option autoImplicit false
set_option Elab.async false
open ${ns}
example : ${cycleType} := cycle_valid
example (n : Nat) : Step (periodic n) (periodic (n+1)) := periodic_step n
example : chainValid seed cycle0 prefixMiddle = true := seed_path_valid
example : HasInfiniteRun seed := seed_has_infinite_local_run
example (length : Nat) :
    ∃ run : Nat → State, run 0 = seed ∧
      ∀ i, i < length → Step (run i) (run (i+1)) :=
  arbitrarily_long_seeded_run length
#print axioms cycle_valid
#print axioms periodic_step
#print axioms seed_path_valid
#print axioms seed_has_infinite_local_run
#print axioms arbitrarily_long_seeded_run
`;
return {source,audit,namespace:ns,endpoint_names:["cycle_valid","periodic_step","seed_path_valid","seed_has_infinite_local_run","arbitrarily_long_seeded_run"],arities:[0,1,0,0,1],status:"SOURCE_ONLY_UNCOMPILED"};