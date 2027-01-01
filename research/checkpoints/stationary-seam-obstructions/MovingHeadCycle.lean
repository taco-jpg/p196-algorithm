import NeutralSwitchPhysicalBridge
namespace Fusion196.MovingHeadCycle
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def zeroPort (g:Nat):State:=⟨g,0,0,if g=0 then -1 else 0,true⟩
def scan (s:State):List Nat→List (List Nat)
  | []=>[[]]
  |x::xs=>[0,1].flatMap fun b=>
    let t:=nextState s x b
    if Transition s x t then (scan t xs).map (fun ys=>emit s x b::ys) else []

theorem scan_complete {s t:State} {xs ys:List Nat} (h:Walk s t xs ys):ys∈scan s xs:=by
  induction h with
  |nil s=>simp [scan]
  |@cons s t u x xs ys hT hW ih=>
    have ht:=hT.2.2.2.2
    have hb:=hT.2.2.1
    rw [ht] at hW ih hT ⊢
    simp only [scan,List.mem_flatMap]
    refine ⟨t.high,?_,?_⟩
    · simp;omega
    · have hs:(nextState s x t.high).high=t.high:=rfl
      simp only [hs] at *
      rw [if_pos hT]
      exact List.mem_map.mpr ⟨ys,ih,rfl⟩

def takeNext (z:List Nat) (k:Nat):Nat×List Nat :=
  let r:=z.headD 0
  (r,if r=1 then z.take k else z.drop 1)
def uniq {α:Type} [DecidableEq α] : List α→List α
  | []=>[]
  | a::as=>let bs:=uniq as; if a∈bs then bs else a::bs
theorem mem_uniq {α:Type} [DecidableEq α] (x:α) (xs:List α): x∈uniq xs↔x∈xs:=by
  induction xs generalizing x with
  |nil=>simp [uniq]
  |cons a as ih=>
    simp only [uniq]
    split
    · rename_i h
      have ha: a∈as := (ih a).1 h
      rw [ih x]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|hX)
        · exact ha
        · exact hX
    · simp [ih]

 theorem getD_mem_of_lt (x:List Nat) (k:Nat) (hk:k<x.length):x.getD k 0∈x:=by
  induction x generalizing k with
  |nil=>simp at hk
  |cons a xs ih=>
    cases k with
    |zero=>simp
    |succ k=>
      simp only [List.getD_cons_succ,List.mem_cons]
      right;apply ih;simpa using hk

def moves (g:Nat) (x:List Nat):List (Nat×List Nat):=
  uniq ((scan (zeroPort g) (0::x)).map (fun z=>takeNext z x.length))

def Move (g r:Nat) (x y:List Nat):Prop :=
  ∃t z,Walk (zeroPort g) t (0::x) z ∧ takeNext z x.length=(r,y)

theorem move_complete (g r:Nat) (x y:List Nat) (h:Move g r x y):
    (r,y)∈moves g x:=by
  obtain ⟨t,z,hW,hE⟩:=h
  simp only [moves,mem_uniq,List.mem_map]
  exact ⟨z,scan_complete hW,hE⟩

theorem take_walk {s t:State} {xs ys:List Nat} (h:Walk s t xs ys) (n:Nat):
    ∃u,Walk s u (xs.take n) (ys.take n):=by
  induction h generalizing n with
  |nil s=>exact ⟨s,by simp;exact Walk.nil s⟩
  |@cons s t u x xs ys hT hW ih=>
    cases n with
    |zero=>exact ⟨s,by simp;exact Walk.nil s⟩
    |succ n=>
      obtain ⟨v,hv⟩:=ih n
      exact ⟨v,by simpa using Walk.cons hT hv⟩

theorem walk_len {s t:State} {xs ys:List Nat} (h:Walk s t xs ys):xs.length=ys.length:=by
  induction h with
  |nil=>rfl
  |cons _ _ ih=>simp [ih]

theorem move_take (g r k:Nat) (x y:List Nat) (h:Move g r x y)
    (hk:k≤x.length):Move g r (x.take k) (y.take k):=by
  obtain ⟨t,z,hW,hE⟩:=h
  obtain ⟨u,hU⟩:=take_walk hW (k+1)
  have hL:=walk_len hW
  cases z with
  |nil=>simp at hL
  |cons a z=>
    simp only [takeNext,List.headD_cons] at hE
    have ha:a=r:=(Prod.mk.inj hE).1
    subst a
    have hy:(if r=1 then (r::z).take x.length else z)=y:=by
      simpa using (Prod.mk.inj hE).2
    refine ⟨u,(r::z).take (k+1),by simpa using hU,?_⟩
    simp only [takeNext,List.take_succ_cons,List.headD_cons,List.length_take]
    rw [Nat.min_eq_left hk]
    by_cases hr:r=1
    · rw [if_pos hr] at hy ⊢
      rw [←hy,List.take_take,Nat.min_eq_left hk]
      rw [←List.take_succ_cons,List.take_take,Nat.min_eq_left (by omega: k≤k+1)]
    · rw [if_neg hr] at hy ⊢
      rw [←hy];rfl

abbrev Frame:=Nat×List Nat
abbrev History:=List Frame
abbrev HistEnd:=History×List Nat
abbrev Cycle:=List Nat×History

inductive Path : List Nat→List Nat→History→List Nat→Prop
  |nil (x:List Nat):Path [] x [] x
  |cons {g r:Nat} {gs x y z:List Nat} {hist:History} :
    Move g r x y→Path gs y hist z→Path (g::gs) x ((r,x)::hist) z

def paths : List Nat→List Nat→List HistEnd
  |[],x=>[([],x)]
  |g::gs,x=>(moves g x).flatMap fun (r,y)=>
    (paths gs y).map fun (hs,z)=>((r,x)::hs,z)

theorem paths_complete {gs x z:List Nat} {hist:History} (h:Path gs x hist z):
    (hist,z)∈paths gs x:=by
  induction h with
  |nil=>simp [paths]
  |@cons g r gs x y z hist hM hP ih=>
    simp only [paths,List.mem_flatMap]
    refine ⟨(r,y),move_complete _ _ _ _ hM,?_⟩
    exact List.mem_map.mpr ⟨(hist,z),ih,rfl⟩

def project (k:Nat) (h:History):History:=h.map fun (r,x)=>(r,x.take k)

theorem move_len (g r:Nat) (x y:List Nat) (h:Move g r x y):x.length=y.length:=by
  obtain ⟨t,z,hW,hE⟩:=h
  have hL:=walk_len hW
  simp only [takeNext] at hE
  have hy: (if z.headD 0=1 then z.take x.length else z.drop 1)=y:=(Prod.mk.inj hE).2
  rw [←hy]
  split
  · simp only [List.length_take]
    simp at hL
    omega
  · simp only [List.length_drop]
    simp at hL
    omega

theorem path_take {gs x z:List Nat} {hist:History} (h:Path gs x hist z)
    (k:Nat) (hk:k≤x.length):Path gs (x.take k) (project k hist) (z.take k):=by
  induction h with
  |nil=>exact .nil _
  |@cons g r gs x y z hist hM hP ih=>
    have hy:=move_len _ _ _ _ hM
    exact .cons (move_take _ _ _ _ _ hM hk) (ih (by omega))

def guided (k:Nat) : List Nat→List Nat→History→List HistEnd
  |[],x,[]=>[([],x)]
  |g::gs,x,(rr,xx)::hs=>
    if x.take k=xx then (moves g x).flatMap fun (r,y)=>
       if r=rr then (guided k gs y hs).map fun (hist,z)=>((r,x)::hist,z) else []
    else []
  |_,_,_=>[]

theorem guided_complete {gs x z:List Nat} {hist:History} (h:Path gs x hist z)
    (k:Nat):(hist,z)∈guided k gs x (project k hist):=by
  induction h with
  |nil=>simp [guided,project]
  |@cons g r gs x y z hist hM hP ih=>
    simp only [guided,project,List.map_cons,if_true,List.mem_flatMap]
    refine ⟨(r,y),move_complete _ _ _ _ hM,?_⟩
    simp only [if_pos rfl]
    exact List.mem_map.mpr ⟨(hist,z),ih,rfl⟩

def cycleBase (gs:List Nat):List Cycle:=
  ((paths gs [1]).filter fun p=>p.2=[1]).map fun p=>([1],p.1)
def extend (k:Nat) (gs:List Nat) (cs:List Cycle):List Cycle:=
  cs.flatMap fun (x,hist)=>(List.range 19).flatMap fun a=>
    let y:=x++[a]
    ((guided k gs y hist).filter fun p=>p.2=y).map fun p=>(y,p.1)
def cycles (gs:List Nat):Nat→List Cycle
  |0=>cycleBase gs
  |k+1=>extend (k+1) gs (cycles gs k)

theorem append_last (x:List Nat) (k:Nat) (h:x.length=k+1):
    x.take k++[x.getD k 0]=x:=by
  induction x generalizing k with
  |nil=>simp at h
  |cons a xs ih=>
    cases k with
    |zero=>simp at h;subst xs;rfl
    |succ k=>
      have he:xs.length=k+1:=by simp at h;omega
      simp only [List.take_succ_cons,List.getD_cons_succ,List.cons_append]
      rw [ih k he]

theorem covered (gs x:List Nat) (hist:History) (k:Nat)
    (hLen:x.length=k+1) (h1:x.headD 0=1) (hB:∀a,a∈x→a≤18)
    (h:Path gs x hist x):(x,hist)∈cycles gs k:=by
  induction k generalizing x hist with
  |zero=>
    cases x with
    |nil=>simp at hLen
    |cons a xs=>
      have ha:a=1:=h1
      have he:xs=[]:=by simpa using hLen
      subst a;subst xs
      simp only [cycles,cycleBase,List.mem_map,List.mem_filter,decide_eq_true_eq]
      exact ⟨(hist,[1]),⟨paths_complete h,rfl⟩,rfl⟩
  |succ k ih=>
    have hK:k+1≤x.length:=by omega
    have hT:=path_take h (k+1) hK
    have hL:(x.take (k+1)).length=k+1:=by simp [List.length_take,Nat.min_eq_left hK]
    have hH:(x.take (k+1)).headD 0=1:=by
      cases x <;> simp_all
    have hBound:∀a,a∈x.take (k+1)→a≤18:=by
      intro a ha;exact hB a (List.mem_of_mem_take ha)
    have hOld:=ih _ _ hL hH hBound hT
    have hLast:x.getD (k+1) 0∈x:=by
      exact getD_mem_of_lt x (k+1) (by omega)
    have hApp:=append_last x (k+1) hLen
    simp only [cycles,extend,List.mem_flatMap]
    refine ⟨(x.take (k+1),project (k+1) hist),hOld,?_⟩
    simp only [List.mem_flatMap]
    refine ⟨x.getD (k+1) 0,by rw [List.mem_range];have:=hB _ hLast;omega,?_⟩
    rw [hApp]
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    exact ⟨(hist,x),⟨guided_complete h _,rfl⟩,rfl⟩

def clocks (shift:Nat):List Nat:=(List.range 12).map fun t=>if (t+shift)%4=0 then 1 else 0


def sub (a b:List Cycle):Bool:=a.all (fun c=>decide (c∈b))
theorem sub_sound (a b:List Cycle) (h:sub a b=true):∀c,c∈a→c∈b:=by
  intro c hc
  unfold sub at h
  have he:decide (c∈b)=true:=List.all_eq_true.mp h c hc
  exact of_decide_eq_true he

def allowed (k:Nat) (gs:List Nat) (a b:List Cycle):Bool:=
  a.all fun c=>sub (extend k gs [c]) b

theorem allowed_append (k:Nat) (gs:List Nat) (a b c:List Cycle):
    allowed k gs (a++b) c=(allowed k gs a c && allowed k gs b c):=by
  simp [allowed,List.all_append]

theorem extend_mono (k:Nat) (gs:List Nat) (a b:List Cycle)
    (h:∀c,c∈a→c∈b):∀d,d∈extend k gs a→d∈extend k gs b:=by
  intro d hd
  simp only [extend,List.mem_flatMap] at hd ⊢
  obtain ⟨c,hc,he⟩:=hd
  exact ⟨c,h c hc,he⟩

theorem allowed_sound (k:Nat) (gs:List Nat) (a b:List Cycle)
    (h:allowed k gs a b=true):∀d,d∈extend k gs a→d∈b:=by
  intro d hd
  simp only [extend,List.mem_flatMap] at hd
  obtain ⟨c,hc,he⟩:=hd
  have hs:sub (extend k gs [c]) b=true:=List.all_eq_true.mp h c hc
  apply sub_sound _ _ hs d
  simp only [extend,List.mem_flatMap,List.mem_singleton]
  exact ⟨c,rfl,he⟩

theorem eliminate (gs:List Nat) (a b c:List Cycle)
    (h0:sub (cycleBase gs) a=true)
    (h1:allowed 1 gs a b=true)
    (h2:allowed 2 gs b c=true)
    (h3:allowed 3 gs c []=true)
    (x:List Nat) (hist:History)
    (hLen:x.length=4) (hHead:x.headD 0=1) (hB:∀a,a∈x→a≤18)
    (h:Path gs x hist x):False:=by
  have ha:∀d,d∈cycles gs 0→d∈a:=sub_sound _ _ h0
  have hb:∀d,d∈cycles gs 1→d∈b:=by
    intro d hd
    exact allowed_sound _ _ _ _ h1 d (extend_mono _ _ _ _ ha d hd)
  have hc:∀d,d∈cycles gs 2→d∈c:=by
    intro d hd
    exact allowed_sound _ _ _ _ h2 d (extend_mono _ _ _ _ hb d hd)
  have hd: (x,hist)∈cycles gs 3:=covered gs x hist 3 hLen hHead hB h
  have he:=allowed_sound _ _ _ _ h3 _ (extend_mono _ _ _ _ hc _ hd)
  simp at he

#print axioms covered
#print axioms eliminate
end Fusion196.MovingHeadCycle
