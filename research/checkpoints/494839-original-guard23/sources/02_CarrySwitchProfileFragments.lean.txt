import P196.CarrySwitchRunControl
import P196.CarrySwitchGlobalRank

/-! Literal finite/infinite run fragments used by the original physical
output. Canonical merging preserves simultaneous reserves and cannot create
an additional unbounded coordinate. -/
namespace N152CarrySeparation.CarrySwitchProfileFragments
open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchGlobalRank
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev MarkedRun := Nat × Option Nat

def mark (o : Option Nat) : Nat := if o=none then 1 else 0

def rank : List MarkedRun → Nat
  | [] => 0
  | (_,o)::ps => mark o + rank ps

def profileVector (ps : List MarkedRun) : Fin ps.length → Option Nat :=
  fun i => (ps[i]).2

def Fits (K : Nat) : List MarkedRun → List Run → Prop
  | [], [] => True
  | (a,o)::ps, (b,n)::rs => a=b ∧ coordinateMatch o K n ∧ Fits K ps rs
  | _, _ => False

def addLength : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

def pushProfile (a : Nat) (o : Option Nat) (ps : List MarkedRun) : List MarkedRun :=
  if o=some 0 then ps else
    match ps with
    | [] => [(a,o)]
    | (b,p)::ps => if a=b then (a,addLength o p)::ps else (a,o)::(b,p)::ps

def pushRun (a n : Nat) (rs : List Run) : List Run :=
  if n=0 then rs else
    match rs with
    | [] => [(a,n)]
    | (b,m)::rs => if a=b then (a,n+m)::rs else (a,n)::(b,m)::rs

def normalizeProfile : List MarkedRun → List MarkedRun
  | [] => []
  | (a,o)::ps => pushProfile a o (normalizeProfile ps)

def normalizeRuns : List Run → List Run
  | [] => []
  | (a,n)::rs => pushRun a n (normalizeRuns rs)

theorem fits_labels (K : Nat) (ps : List MarkedRun) (rs : List Run)
    (h : Fits K ps rs) : ps.map Prod.fst=rs.map Prod.fst := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => rfl
      | cons r rs => exact False.elim h
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          change a=b ∧ coordinateMatch o K n ∧ Fits K ps rs at h
          simp only [List.map_cons,h.1,ih rs h.2.2]

theorem fits_downward (A B : Nat) (hAB : A≤B)
    (ps : List MarkedRun) (rs : List Run) (h : Fits B ps rs) : Fits A ps rs := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => exact True.intro
      | cons r rs => exact False.elim h
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          exact ⟨h.1,coordinateMatch_downward o A B n hAB h.2.1,
            ih rs h.2.2⟩

theorem fits_append (K : Nat) (ps qs : List MarkedRun) (rs ss : List Run)
    (hP : Fits K ps rs) (hQ : Fits K qs ss) :
    Fits K (ps++qs) (rs++ss) := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => exact hQ
      | cons r rs => exact False.elim hP
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim hP
      | cons r rs =>
          rcases r with ⟨b,n⟩
          exact ⟨hP.1,hP.2.1,ih rs hP.2.2⟩

private theorem match_add (o p : Option Nat) (K n m : Nat)
    (hN : coordinateMatch o K n) (hM : coordinateMatch p K m) :
    coordinateMatch (addLength o p) K (n+m) := by
  cases o with
  | none =>
      change K≤n at hN
      cases p <;> change K≤n+m <;> omega
  | some a =>
      change n=a at hN
      cases p with
      | none =>
          change K≤m at hM
          change K≤n+m
          omega
      | some b =>
          change m=b at hM
          change n+m=a+b
          omega

private theorem match_zero (o : Option Nat) (K n : Nat) (hK : 0<K)
    (h : coordinateMatch o K n) : o=some 0 ↔ n=0 := by
  cases o with
  | none =>
      change K≤n at h
      constructor
      · intro he
        cases he
      · intro hz
        omega
  | some a =>
      change n=a at h
      constructor
      · intro he
        have ha : a=0 := Option.some.inj he
        omega
      · intro hz
        have ha : a=0 := by omega
        rw [ha]

private theorem push_expand (a n : Nat) (rs : List Run) :
    expand (pushRun a n rs)=List.replicate n a++expand rs := by
  by_cases hn : n=0
  · simp only [pushRun,if_pos hn,hn,List.replicate_zero,List.nil_append]
  · cases rs with
    | nil =>
        simp only [pushRun,if_neg hn,expand,List.append_nil]
    | cons r rs =>
        rcases r with ⟨b,m⟩
        by_cases hab : a=b
        · subst b
          simp only [pushRun,if_neg hn,if_pos rfl,expand]
          rw [← List.replicate_append_replicate,List.append_assoc]
        · simp only [pushRun,if_neg hn,if_neg hab,expand]

private theorem push_reduced (a n : Nat) (rs : List Run) (hr : Reduced rs) :
    Reduced (pushRun a n rs) := by
  by_cases hn : n=0
  · simpa only [pushRun,if_pos hn] using hr
  · cases rs with
    | nil =>
        change Reduced (if n=0 then [] else [(a,n)])
        rw [if_neg hn]
        refine ⟨by omega,?_,True.intro⟩
        intro he
        cases he
    | cons r rs =>
        rcases r with ⟨b,m⟩
        by_cases hab : a=b
        · subst b
          change Reduced (if n=0 then (a,m)::rs else
            if a=a then (a,n+m)::rs else (a,n)::(a,m)::rs)
          rw [if_neg hn,if_pos rfl]
          exact ⟨by omega,hr.2.1,hr.2.2⟩
        · change Reduced (if n=0 then (b,m)::rs else
            if a=b then (a,n+m)::rs else (a,n)::(b,m)::rs)
          rw [if_neg hn,if_neg hab]
          refine ⟨by omega,?_,hr⟩
          intro he
          have hb : b=a :=
            Option.some.inj ((expand_head b m rs hr.1).symm.trans he)
          exact hab hb.symm

private theorem fits_push (K : Nat) (hK : 0<K)
    (a : Nat) (o : Option Nat) (n : Nat)
    (ps : List MarkedRun) (rs : List Run)
    (hN : coordinateMatch o K n) (h : Fits K ps rs) :
    Fits K (pushProfile a o ps) (pushRun a n rs) := by
  by_cases ho : o=some 0
  · have hn : n=0 := (match_zero o K n hK hN).mp ho
    simpa only [pushProfile,if_pos ho,pushRun,if_pos hn] using h
  · have hn : n≠0 := fun hz => ho ((match_zero o K n hK hN).mpr hz)
    cases ps with
    | nil =>
        cases rs with
        | nil =>
            simp only [pushProfile,if_neg ho,pushRun,if_neg hn]
            exact ⟨rfl,hN,True.intro⟩
        | cons r rs => exact False.elim h
    | cons p ps =>
        rcases p with ⟨b,p⟩
        cases rs with
        | nil => exact False.elim h
        | cons r rs =>
            rcases r with ⟨c,m⟩
            change b=c ∧ coordinateMatch p K m ∧ Fits K ps rs at h
            rcases h with ⟨hbc,hM,hTail⟩
            subst c
            by_cases hab : a=b
            · simp only [pushProfile,if_neg ho,pushRun,if_neg hn,if_pos hab]
              exact ⟨rfl,match_add o p K n m hN hM,hTail⟩
            · simp only [pushProfile,if_neg ho,pushRun,if_neg hn,if_neg hab]
              exact ⟨rfl,hN,rfl,hM,hTail⟩

private theorem mark_add (o p : Option Nat) :
    mark (addLength o p) ≤ mark o+mark p := by
  cases o <;> cases p <;> simp only [addLength,mark,ite_true,
    Option.some_ne_none,if_false] <;> omega

theorem rank_append (ps qs : List MarkedRun) :
    rank (ps++qs)=rank ps+rank qs := by
  induction ps with
  | nil => simp only [List.nil_append,rank,Nat.zero_add]
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      simp only [List.cons_append,rank,ih,Nat.add_assoc]

private theorem rank_push (a : Nat) (o : Option Nat) (ps : List MarkedRun) :
    rank (pushProfile a o ps) ≤ mark o+rank ps := by
  by_cases ho : o=some 0
  · rw [pushProfile,if_pos ho]
    have hm : mark o=0 := by
      simpa only [ho] using (show mark (some 0)=0 from rfl)
    simpa only [hm,Nat.zero_add] using (Nat.le_refl (rank ps))
  · cases ps with
    | nil =>
        simpa only [pushProfile,if_neg ho,rank] using
          (Nat.le_refl (mark o+0))
    | cons p ps =>
        rcases p with ⟨b,p⟩
        by_cases hab : a=b
        · simp only [pushProfile,if_neg ho,if_pos hab,rank]
          have hm := mark_add o p
          omega
        · simpa only [pushProfile,if_neg ho,if_neg hab,rank] using
            (Nat.le_refl (mark o+(mark p+rank ps)))

/-- Canonical merging preserves the literal word and reduced uniqueness. -/
theorem normalize_runs_spec (rs : List Run) :
    Reduced (normalizeRuns rs) ∧ expand (normalizeRuns rs)=expand rs := by
  induction rs with
  | nil => exact ⟨True.intro,rfl⟩
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      refine ⟨push_reduced a n (normalizeRuns rs) ih.1,?_⟩
      calc
        expand (pushRun a n (normalizeRuns rs)) =
            List.replicate n a++expand (normalizeRuns rs) :=
          push_expand a n (normalizeRuns rs)
        _ = List.replicate n a++expand rs :=
          congrArg (fun w => List.replicate n a++w) ih.2
        _ = expand ((a,n)::rs) := rfl

/-- Every finite length and simultaneous infinite reserve survives merging. -/
theorem normalize_fits (K : Nat) (hK : 0<K)
    (ps : List MarkedRun) (rs : List Run) (h : Fits K ps rs) :
    Fits K (normalizeProfile ps) (normalizeRuns rs) := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => exact True.intro
      | cons r rs => exact False.elim h
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          change a=b ∧ coordinateMatch o K n ∧ Fits K ps rs at h
          rcases h with ⟨hab,hN,hTail⟩
          subst b
          exact fits_push K hK a o n (normalizeProfile ps) (normalizeRuns rs)
            hN (ih rs hTail)

/-- Equal-label merging never increases the number of unbounded pieces. -/
theorem normalize_rank_le (ps : List MarkedRun) :
    rank (normalizeProfile ps)≤rank ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      have h := rank_push a o (normalizeProfile ps)
      change rank (pushProfile a o (normalizeProfile ps)) ≤ mark o+rank ps
      omega

/-- This literal list count equals the existing finite-vector infiniteRank. -/
theorem rank_eq_infiniteRank (ps : List MarkedRun) :
    rank ps=infiniteRank ps.length (profileVector ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      change mark o+rank ps = mark o+
        infiniteRank ps.length (fun i => (ps[i]).2)
      exact congrArg (fun n => mark o+n) ih


theorem getD_at {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i<xs.length) : xs.getD i d=xs[i] := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

theorem fits_length (K : Nat) (ps : List MarkedRun) (rs : List Run)
    (h : Fits K ps rs) : ps.length=rs.length := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => rfl
      | cons r rs => exact False.elim h
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          exact congrArg Nat.succ (ih rs h.2.2)

theorem fits_of_getD (K : Nat) (ps : List MarkedRun) (rs : List Run)
    (hLength : ps.length=rs.length)
    (h : ∀ i, i<ps.length →
      (ps.getD i (0,none)).1=(rs.getD i (0,0)).1 ∧
      coordinateMatch (ps.getD i (0,none)).2 K (rs.getD i (0,0)).2) :
    Fits K ps rs := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => exact True.intro
      | cons r rs =>
          simp only [List.length_nil,List.length_cons] at hLength
          omega
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil =>
          simp only [List.length_nil,List.length_cons] at hLength
          omega
      | cons r rs =>
          rcases r with ⟨b,n⟩
          have hHead := h 0 (by simp only [List.length_cons]; omega)
          have hHead' : a=b ∧ coordinateMatch o K n := by
            simpa only [List.getD_cons_zero] using hHead
          refine ⟨hHead'.1,hHead'.2,ih rs ?_ ?_⟩
          · simp only [List.length_cons] at hLength
            omega
          · intro i hi
            have hNext := h (i+1) (by simp only [List.length_cons]; omega)
            simpa only [List.getD_cons_succ] using hNext

theorem fits_getD (K : Nat) (ps : List MarkedRun) (rs : List Run)
    (h : Fits K ps rs) :
    ∀ i, i<ps.length →
      (ps.getD i (0,none)).1=(rs.getD i (0,0)).1 ∧
      coordinateMatch (ps.getD i (0,none)).2 K (rs.getD i (0,0)).2 := by
  induction ps generalizing rs with
  | nil =>
      intro i hi
      simp only [List.length_nil] at hi
      omega
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          intro i hi
          cases i with
          | zero => exact ⟨h.1,h.2.1⟩
          | succ i =>
              have ht := ih rs h.2.2 i (by
                simp only [List.length_cons] at hi
                omega)
              simpa only [List.getD_cons_succ] using ht

theorem rank_ofFn (d : Nat) :
    ∀ f : Fin d → MarkedRun,
      rank (List.ofFn f)=infiniteRank d (fun i => (f i).2) := by
  induction d with
  | zero =>
      intro f
      simp only [List.ofFn_zero,rank,infiniteRank]
  | succ d ih =>
      intro f
      rw [List.ofFn_succ]
      change mark (f 0).2+rank (List.ofFn (fun i => f i.succ)) =
        mark (f 0).2+infiniteRank d (fun i => (f i.succ).2)
      exact congrArg (fun n => mark (f 0).2+n) (ih (fun i => f i.succ))


theorem rank_eq_getD (ps : List MarkedRun) :
    rank ps=infiniteRank ps.length
      (fun i : Fin ps.length => (ps.getD i.val (0,none)).2) := by
  rw [rank_eq_infiniteRank]
  apply congrArg (infiniteRank ps.length)
  funext i
  change (ps[i]).2=(ps.getD i.val (0,none)).2
  rw [getD_at ps i.val (0,none) i.isLt]

#print axioms normalize_runs_spec
#print axioms normalize_fits
#print axioms normalize_rank_le
#print axioms rank_eq_infiniteRank
end N152CarrySeparation.CarrySwitchProfileFragments
