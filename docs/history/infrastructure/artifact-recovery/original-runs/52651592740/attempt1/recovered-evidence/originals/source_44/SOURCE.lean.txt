import P196.W20ScalarT240.Terminal49HistoryJoinAlgebra
import P196.W20ScalarT240.Terminal49FourthFutureAlgebra
import P196.W20ScalarT240.Terminal49TripleFutureAlgebra

namespace W20ScalarT240.Terminal53TwelveSixteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- A projection of the retained JoinedThird and FourthCover statements. -/
theorem source51_high (u v x y a : Nat)
    (joined : Terminal49HistoryJoin.JoinedThird u v x)
    (selected : Terminal49FourthFuture.FourthCover u v x y a 12) :
    v=1 := by
  rcases joined with ⟨rfl,rfl,hx⟩ | ⟨_,hv,_⟩ | ⟨_,hv,_⟩
  · rcases hx with rfl | rfl <;>
      simp [Terminal49FourthFuture.FourthCover] at selected
  · exact hv
  · exact hv

def EarlierCases (q50 q51 q52 : List Nat) (c51 : Nat) : Prop :=
  (q50=[0,17,14] ∧ q51=[6,8,13] ∧ q52=[13,17,6] ∧ c51=0) ∨
  (q50=[0,17,18] ∧ q51=[6,8,17] ∧ q52=[13,17,15] ∧ c51=1) ∨
  (q50=[0,8,9] ∧ q51=[6,8,17] ∧ q52=[13,17,15] ∧ c51=1)

/-- Only the already proved triple profile is projected here.
Its four cut3 inlets remain distinct from the later cut4/cut5 inlets. -/
theorem earlier_sources (u v x a b c h : Nat) (q50 q51 q52 q53 : List Nat)
    (joined : Terminal49HistoryJoin.JoinedThird u v x) (hv : v=1)
    (prior : Terminal49TripleFuture.Profile u v x a b c h q50 q51 q52 q53)
    (entry53 : q53=[12,14]) : EarlierCases q50 q51 q52 c := by
  have row50 := prior.2.1
  rcases prior.2.2 with p | p | p | p | p | p | p
  · have hz := p.2.1
    omega
  · have hz := p.2.1
    omega
  · have hz := p.2.1
    omega
  · rcases p with ⟨_,_,_,_,_,_,bad⟩
    have badSecond : 14=10 :=
      congrArg (fun q : List Nat => q.getD 1 0) (entry53.symm.trans bad)
    omega
  · rcases p with ⟨_,_,_,_,_,_,bad⟩
    have badSecond : 14=10 :=
      congrArg (fun q : List Nat => q.getD 1 0) (entry53.symm.trans bad)
    omega
  · rcases p with ⟨_,_,hc,shape,row51,row52,_⟩
    have flags : u=0 ∧ x=7 ∧ a=0 := by
      rcases joined with ⟨hu,hzero,_⟩ | ⟨hu,_,hx⟩ | ⟨hu,_,hx⟩
      · omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases shape with shape | shape <;> omega
      · rcases shape with shape | shape <;> omega
    have fixed50 : q50=[0,17,14] := by
      simpa [flags.1,hv,flags.2.1,flags.2.2] using row50
    exact Or.inl ⟨fixed50,row51,row52,hc⟩
  · rcases p with ⟨_,_,hc,shape,row51,row52,_⟩
    rcases shape with ⟨hu,hx,ha⟩ | ⟨hu,hx,ha,_⟩
    · have fixed50 : q50=[0,17,18] := by
        simpa [hu,hv,hx,ha] using row50
      exact Or.inr (Or.inl ⟨fixed50,row51,row52,hc⟩)
    · have xnine : x=9 := by
        rcases joined with p | p | p <;> omega
      have fixed50 : q50=[0,8,9] := by
        simpa [hu,hv,xnine,ha] using row50
      exact Or.inr (Or.inr ⟨fixed50,row51,row52,hc⟩)

def image50 (s t r n b : Nat) : List Nat :=
  (step 50 [0,s,t,r,n] b).take 5
def image51 (k m n e : Nat) : List Nat :=
  (step 51 [6,8,k,m,n] e).take 5

theorem coordinate50 (s t r n b : Nat) :
    (image50 s t r n b).getD 3 0=
      (r+(t+s/10)/10)%10+(t+(r+(n+b)/10)/10)%10 ∧
    (image50 s t r n b).getD 4 0=
      (n+(r+(t+s/10)/10)/10)%10+(r+(n+b)/10)%10 := by
  exact ⟨rfl,rfl⟩

theorem coordinate51 (k m n e : Nat) :
    (image51 k m n e).getD 3 0=
      (m+k/10)%10+(m+(n+e)/10)%10 ∧
    (image51 k m n e).getD 4 0=
      (n+(m+k/10)/10)%10+(n+e)%10 := by
  exact ⟨rfl,rfl⟩

private theorem sixth_pair (m B : Nat) (hm : m≤18) (hB : B≤1)
    (image : (m+1)%10+(m+B)%10=6) :
    B=1 ∧ (m=2 ∨ m=12) := by
  have q1 : (m+1)/10=0 ∨ (m+1)/10=1 := by omega
  have q2 : (m+B)/10=0 ∨ (m+B)/10=1 := by omega
  rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> omega

theorem source51_low_fourth (m n e : Nat)
    (hm : m≤18) (hn : n≤18) (he : e≤1)
    (gate : (m+(n+e)/10)/10=0)
    (fourth : (image51 13 m n e).getD 3 0=6) : m=2 := by
  have hB : (n+e)/10≤1 := by omega
  rw [(coordinate51 13 m n e).1] at fourth
  change (m+1)%10+(m+(n+e)/10)%10=6 at fourth
  have ports := sixth_pair m ((n+e)/10) hm hB fourth
  rcases ports.2 with h | h
  · exact h
  · omega

theorem source51_high_fifth (m n e : Nat)
    (hm : m≤18) (hn : n≤18) (he : e≤1)
    (gate : (m+(n+e)/10)/10=1)
    (fourth : (image51 17 m n e).getD 3 0=6)
    (fifth : (image51 17 m n e).getD 4 0=9) :
    m=12 ∧ n=14 ∧ e=0 := by
  have hB : (n+e)/10≤1 := by omega
  rw [(coordinate51 17 m n e).1] at fourth
  change (m+1)%10+(m+(n+e)/10)%10=6 at fourth
  obtain ⟨B1,choices⟩ := sixth_pair m ((n+e)/10) hm hB fourth
  have m12 : m=12 := by
    rcases choices with h | h
    · omega
    · exact h
  rw [(coordinate51 17 m n e).2,m12] at fifth
  change (n+1)%10+(n+e)%10=9 at fifth
  have qn : (n+1)/10=0 ∨ (n+1)/10=1 := by omega
  have values : n=14 ∧ e=0 := by
    rcases qn with qn | qn <;> omega
  exact ⟨m12,values⟩

theorem source50_fourteen_not_two (r n b : Nat)
    (hr : r≤18) (hn : n≤18) (hb : b≤1)
    (fourth : (image50 17 14 r n b).getD 3 0=2) : False := by
  have B : (n+b)/10≤1 := by omega
  have R : (r+(n+b)/10)/10≤1 := by omega
  have digit : (14+(r+(n+b)/10)/10)%10=4+(r+(n+b)/10)/10 := by omega
  rw [(coordinate50 17 14 r n b).1] at fourth
  change (r+1)%10+(14+(r+(n+b)/10)/10)%10=2 at fourth
  rw [digit] at fourth
  omega

private theorem eighteen_delayed (r B : Nat) (hr : r≤18) (hB : B≤1)
    (fourth : (r+1)%10+(18+(r+B)/10)%10=12) :
    (r+B)%10≤4 := by
  have q : (r+B)/10=0 ∨ (r+B)/10=1 := by omega
  have p : (r+1)/10=0 ∨ (r+1)/10=1 := by omega
  have digits : r=3 ∨ r=12 := by
    rcases q with q | q <;> rcases p with p | p
    all_goals omega
  rcases digits with rfl | rfl <;> omega

private theorem nine_delayed (r B : Nat) (hr : r≤18) (hB : B≤1)
    (fourth : r%10+(9+(r+B)/10)%10=12) :
    (r+B)%10≤4 := by
  have q : (r+B)/10=0 ∨ (r+B)/10=1 := by omega
  have p : r/10=0 ∨ r/10=1 := by omega
  have digit : r=3 := by
    rcases q with q | q <;> rcases p with p | p
    all_goals omega
  subst r
  omega

theorem source50_high_fifth_upper (s t r n b : Nat)
    (hr : r≤18) (hn : n≤18) (hb : b≤1)
    (source : (s=17 ∧ t=18) ∨ (s=8 ∧ t=9))
    (fourth : (image50 s t r n b).getD 3 0=12) :
    (image50 s t r n b).getD 4 0≤13 := by
  have B : (n+b)/10≤1 := by omega
  have delayed : (r+(n+b)/10)%10≤4 := by
    rcases source with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply eighteen_delayed r ((n+b)/10) hr B
      rw [(coordinate50 17 18 r n b).1] at fourth
      change (r+1)%10+(18+(r+(n+b)/10)/10)%10=12 at fourth
      exact fourth
    · apply nine_delayed r ((n+b)/10) hr B
      rw [(coordinate50 8 9 r n b).1] at fourth
      change r%10+(9+(r+(n+b)/10)/10)%10=12 at fourth
      exact fourth
  rw [(coordinate50 s t r n b).2]
  have low := Nat.mod_lt (n+(r+(t+s/10)/10)/10) (by decide : 0<10)
  omega

#print axioms source51_high
#print axioms earlier_sources
#print axioms coordinate50
#print axioms coordinate51
#print axioms source51_low_fourth
#print axioms source51_high_fifth
#print axioms source50_fourteen_not_two
#print axioms source50_high_fifth_upper
end W20ScalarT240.Terminal53TwelveSixteenClosed
