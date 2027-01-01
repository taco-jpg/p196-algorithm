import P29NeutralOddRelay
namespace Recovery962P29RelayRootless
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.P29NeutralOddRelay
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def uniq : List State→List State
  | []=>[]
  | a::as=>if a∈as then uniq as else a::uniq as
theorem mem_uniq (x:State)(xs:List State):x∈uniq xs↔x∈xs:=by
  induction xs with
  |nil=>simp [uniq]
  |cons a as ih=>
    by_cases h:a∈as
    · simp only [uniq,h,if_true,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · intro hx;rcases hx with rfl|hx
        · exact h
        · exact hx
    · simp [uniq,h,ih]
def localPost (s:State)(y:Nat):List State :=
  (List.range 19).flatMap (fun q=>[0,1].flatMap (fun b=>
    let t:=nextState s q b
    if Transition s q t ∧ emit s q b=y then [t] else []))
def post (S:List State)(y:Nat):List State:=uniq (S.flatMap (fun s=>localPost s y))
def run : List State→List Nat→List State
  | S,[]=>S
  | S,y::ys=>run (post S y) ys
theorem step_post {s t:State}{q y:Nat}{S:List State} (hs:s∈S)
    (ht:Transition s q t)(hy:emit s q t.high=y):t∈post S y:=by
  have hq:=ht.1
  have hb:=ht.2.2.1
  have he:=ht.2.2.2.2
  apply (mem_uniq _ _).2
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,?_⟩
  unfold localPost
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.high,by simp;omega,?_⟩
  rw [←he]
  simp [ht,hy]
theorem walk_run {s t:State}{xs ys:List Nat}{S:List State}
    (hs:s∈S)(h:Walk s t xs ys):t∈run S ys:=by
  induction h generalizing S with
  |nil=>exact hs
  |cons ht hw ih=>exact ih (step_post hs ht rfl)

def Sub (S T:List State):Prop:=∀s,s∈S→s∈T
theorem check_sub (S T:List State)(h:S.all (fun x=>decide (x∈T))=true):Sub S T:=by
  intro s hs
  have := (List.all_eq_true.mp h) s hs
  exact of_decide_eq_true this
theorem post_mono {S T:List State}(h:Sub S T)(y:Nat):Sub (post S y) (post T y):=by
  intro s hs
  apply (mem_uniq _ _).2
  apply List.mem_flatMap.mpr
  obtain ⟨u,hu,hp⟩:=List.mem_flatMap.mp ((mem_uniq _ _).1 hs)
  exact ⟨u,h u hu,hp⟩
theorem run_mono {S T:List State}(h:Sub S T)(ys:List Nat):Sub (run S ys) (run T ys):=by
  induction ys generalizing S T with
  |nil=>exact h
  |cons y ys ih=>exact ih (post_mono h y)
theorem run_append (S:List State)(xs ys:List Nat):run S (xs++ys)=run (run S xs) ys:=by
  induction xs generalizing S with
  |nil=>rfl
  |cons x xs ih=>exact ih _
theorem sub_trans {S T U:List State}(h:Sub S T)(g:Sub T U):Sub S U:=fun x hx=>g x (h x hx)
theorem rep_closed (S:List State)(y:Nat)(h:Sub (post S y) S)(n:Nat):
    Sub (run S (List.replicate n y)) S:=by
  induction n with
  |zero=>exact fun _ h=>h
  |succ n ih=>
    simp only [List.replicate_succ,run]
    exact sub_trans (run_mono h _) ih
theorem run_empty (ys:List Nat):run [] ys=[]:=by
  induction ys with
  |nil=>rfl
  |cons y ys ih=>exact ih

def s1:List State:=[⟨1,1,0,9,true⟩]
def s2:List State:=[⟨1,0,0,9,true⟩,⟨1,1,0,8,true⟩,⟨1,1,1,9,true⟩]
def s3:List State:=[⟨1,0,1,0,true⟩]
def s4:List State:=[⟨1,0,0,4,true⟩,⟨1,0,1,5,true⟩]
theorem cap0:Sub (run [initial 1] A0) s1:=check_sub _ _ (by decide)
theorem cap1:Sub (run s1 B0) s2:=check_sub _ _ (by decide)
theorem cap2:Sub (run s2 C0) s3:=check_sub _ _ (by decide)
theorem cap3:Sub (run s3 D0) s4:=check_sub _ _ (by decide)
theorem stock1:Sub (post s1 9) s1:=check_sub _ _ (by decide)
theorem stock2:Sub (post s2 18) s2:=check_sub _ _ (by decide)
theorem stock3:Sub (post s3 9) s3:=check_sub _ _ (by decide)
theorem flat_head_empty:run [initial 0] A0=[]:=by decide

theorem all_width_range (u v w:Nat):
    Sub (run [initial 1] (row 0 u v w).pairs) s4:=by
  rw [shape0]
  simp only [run_append]
  have h1:=sub_trans (run_mono cap0 (List.replicate (u+5) 9)) (rep_closed s1 9 stock1 (u+5))
  have h2:=sub_trans (run_mono h1 B0) cap1
  have h3:=sub_trans (run_mono h2 (List.replicate (v+5) 18)) (rep_closed s2 18 stock2 (v+5))
  have h4:=sub_trans (run_mono h3 C0) cap2
  have h5:=sub_trans (run_mono h4 (List.replicate (w+5) 9)) (rep_closed s3 9 stock3 (w+5))
  exact sub_trans (run_mono h5 D0) cap3
theorem flat_range (u v w:Nat):run [initial 0] (row 0 u v w).pairs=[]:=by
  rw [shape0]
  simp only [run_append,flat_head_empty,run_empty]

theorem walk_overflow {s t:State}{xs ys:List Nat}(h:Walk s t xs ys):t.overflow=s.overflow:=by
  induction h with
  |nil=>rfl
  |cons ht hh ih=>
    have e:=congrArg State.overflow ht.2.2.2.2
    simp only [nextState] at e
    omega
theorem rootless (u v w:Nat)(a:Word):¬ CompleteStep a (row 0 u v w):=by
  intro h
  obtain ⟨f,t,ys,hf,hw,hT,hy,hc⟩:=h
  have hc' : (row 0 u v w).center=some 16 := by rw [shape0]
  rw [hc'] at hc
  have hov : t.overflow=f:=by simpa [initial] using walk_overflow hw
  rcases show f=0∨f=1 by omega with rfl|rfl
  · have he : terminalExtra t a.center=none:=by simp [terminalExtra,hov]
    rw [he,Option.toList,List.append_nil] at hy
    have hh:=walk_run (S:=[initial 0]) (by simp) hw
    rw [hy,flat_range] at hh
    contradiction
  · have hC:a.center=none:=by
      cases h:a.center with
      |none=>rfl
      |some c=>simp [terminalCenter,hov,h] at hc
    have he : terminalExtra t a.center=none:=by simp [terminalExtra,hC]
    rw [he,Option.toList,List.append_nil] at hy
    have hh:=walk_run (S:=[initial 1]) (by simp) hw
    rw [hy] at hh
    have h4:=all_width_range u v w t hh
    simp [s4] at h4
    rcases h4 with rfl|rfl <;> simp [terminalCenter,hC] at hc
#print axioms all_width_range
#print axioms rootless
end Recovery962P29RelayRootless
