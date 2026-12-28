from pathlib import Path
import hashlib,json
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase25_forward';S=D/'source/P196/W20ScalarT240';H=D/'history/uninvoked_narrow'
algebra='''import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! The generic head gate retains the extra [17,18] branch. Its removal
requires the separate actual phase28 prefix bound. -/
namespace W20ScalarT240.Terminal29PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,v.val] a.val).take 2
def row31 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 v a) b.val).take 2
def row32 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 v a b) c.val).take 2
def row33 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 v a b c) d.val).take 1

def PairProfile (v a c : Nat) : Prop :=
  (v=11 ∧ a=1 ∧ c=1) ∨ (v=16 ∧ a=0 ∧ c=1) ∨ (v=18 ∧ a=1 ∧ c=0)

def PairEntry (q : List Nat) (a : Nat) : Prop :=
  (q=[17,11] ∧ a=1) ∨ (q=[17,16] ∧ a=0) ∨ (q=[17,18] ∧ a=1)

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  PairProfile v.val a.val c.val ∧
  row30 v a=[15,if v.val=11 then 4 else if v.val=16 then 13 else 18] ∧
  row31 v a b=[8,if v.val=18 then 15 else 10] ∧
  row32 v a b c=[18,if v.val=18 then 10 else 1] ∧
  row33 v a b c d=[10]

private instance (v a c : Nat) : Decidable (PairProfile v a c) := by
  unfold PairProfile
  infer_instance

private instance (q : List Nat) (a : Nat) : Decidable (PairEntry q a) := by
  unfold PairEntry
  infer_instance

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row30 v a)=15 →
  headDigit (row32 v a b c)=18 →
  headDigit (row33 v a b c d)=10 →
  RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

theorem narrow_gate_counterexample :
    row30 18 1=[15,18] ∧ row31 18 1 0=[8,15] ∧
    row32 18 1 0 0=[18,10] ∧ row33 18 1 0 0 0=[10] ∧
    ¬((18 : Nat)=16-5*(1 : Nat)) := by
  decide +kernel

#print axioms certificate
#print axioms narrow_gate_counterexample
end W20ScalarT240.Terminal29PairFuture
'''
old=(H/'Terminal29PairFutureActual.lean').read_text()
header=old.split('theorem caps_phase29_pair_profile',1)[0]
body=old.split('  have hw : 2≤width := caps_width_two width rows hc',1)[1].split('  rcases result with',1)[0]
body='  have hw : 2≤width := caps_width_two width rows hc'+body
main='''theorem caps_phase29_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a c : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2 ∧
      PairProfile ((rows.getD (base+29) []).getD 1 0) a.val c.val ∧
      (rows.getD (base+29) []).take 2=[17,(rows.getD (base+29) []).getD 1 0] ∧
      (rows.getD (base+30) []).take 2=
        [15,if (rows.getD (base+29) []).getD 1 0=11 then 4
          else if (rows.getD (base+29) []).getD 1 0=16 then 13 else 18] ∧
      (rows.getD (base+31) []).take 2=
        [8,if (rows.getD (base+29) []).getD 1 0=18 then 15 else 10] ∧
      (rows.getD (base+32) []).take 2=
        [18,if (rows.getD (base+29) []).getD 1 0=18 then 10 else 1] := by
'''+body+'''  rcases result with ⟨profile,p30,p31,p32,_p33⟩
  exact ⟨a,c,aa,ca,profile,q29,q30.trans p30,q31.trans p31,q32.trans p32⟩

theorem caps_phase29_pair_entry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      PairEntry ((rows.getD (base+29) []).take 2) a.val := by
  obtain ⟨a,c,aa,_ca,profile,q29,_q30,_q31,_q32⟩ :=
    caps_phase29_pair_profile width rows hc base hb
  refine ⟨a,aa,?_⟩
  rcases profile with ⟨v11,a1,_c1⟩ | ⟨v16,a0,_c1⟩ | ⟨v18,a1,_c0⟩
  · exact Or.inl ⟨by simpa only [v11] using q29,a1⟩
  · exact Or.inr (Or.inl ⟨by simpa only [v16] using q29,a0⟩)
  · exact Or.inr (Or.inr ⟨by simpa only [v18] using q29,a1⟩)

theorem caps_phase29_selected_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+29) []).take 2=[17,11] ∨
      (rows.getD (base+29) []).take 2=[17,16]) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2=1 ∧
      (rows.getD (base+29) []).take 2=[17,16-5*a.val] ∧
      (rows.getD (base+30) []).take 2=[15,13-9*a.val] ∧
      (rows.getD (base+31) []).take 2=[8,10] ∧
      (rows.getD (base+32) []).take 2=[18,1] := by
  obtain ⟨a,c,aa,ca,profile,q29,q30,q31,q32⟩ :=
    caps_phase29_pair_profile width rows hc base hb
  have vgood : (rows.getD (base+29) []).getD 1 0=11 ∨
      (rows.getD (base+29) []).getD 1 0=16 := by
    rcases hpair with h | h
    · have value := congrArg (fun q : List Nat => q.getD 1 0) h
      dsimp only at value
      rw [take_getD _ 2 1 (by decide)] at value
      exact Or.inl value
    · have value := congrArg (fun q : List Nat => q.getD 1 0) h
      dsimp only at value
      rw [take_getD _ 2 1 (by decide)] at value
      exact Or.inr value
  rcases profile with ⟨v11,a1,c1⟩ | ⟨v16,a0,c1⟩ | ⟨v18,_a1,_c0⟩
  · refine ⟨a,aa,ca.symm.trans c1,?_,?_,?_,?_⟩
    · simpa only [v11,a1] using q29
    · simpa [v11,a1] using q30
    · simpa [v11] using q31
    · simpa [v11] using q32
  · refine ⟨a,aa,ca.symm.trans c1,?_,?_,?_,?_⟩
    · simpa only [v16,a0] using q29
    · simpa [v16,a0] using q30
    · simpa [v16] using q31
    · simpa [v16] using q32
  · rcases vgood with vgood | vgood <;> omega

#print axioms caps_phase29_pair_profile
#print axioms caps_phase29_pair_entry
#print axioms caps_phase29_selected_profile
end W20ScalarT240.Terminal29PairFuture
'''
algebra=algebra.replace('#print axioms certificate','''theorem step28_prefix (x d : Nat) (hx : x≤18) (hd : d≤1) :
    step 28 [9,7,x] d=[17,x%10+7+(x+d)/10] := by
  change [8+(9+(7+(x+d)/10)/10)%10,
    x%10+(7+(x+d)/10)%10]=[17,x%10+7+(x+d)/10]
  have hq : (x+d)/10≤1 := by omega
  have h0 : 8+(9+(7+(x+d)/10)/10)%10=17 := by omega
  have h1 : x%10+(7+(x+d)/10)%10=x%10+7+(x+d)/10 := by omega
  rw [h0,h1]

theorem step28_second_bound (x d : Nat) (hx : x≤18) (hd : d≤1) :
    x%10+7+(x+d)/10≤17 := by
  have hq : (x+d)/10≤1 := by omega
  have hr : x%10<10 := Nat.mod_lt x (by decide)
  omega

#print axioms step28_prefix
#print axioms step28_second_bound
#print axioms certificate''')
header=header.replace('import P196.W20ScalarT240.Terminal29PairFutureAlgebra\n',
 'import P196.W20ScalarT240.Terminal29PairFutureAlgebra\nimport P196.W20ScalarT240.Terminal21RigidFutureActual\n')
header+='''private theorem take_three_from_pair (q : List Nat) (hq : 3≤q.length) :
    q.take 3=q.take 2 ++ [q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

'''
main=main.replace('#print axioms caps_phase29_pair_profile','''theorem caps_phase29_second_le_seventeen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).getD 1 0≤17 := by
  have hw := caps_width_three width rows hc
  have rigid := Terminal21RigidFuture.caps_phase25_forward_rigid width rows hc base hb
  have pair28 : (rows.getD (base+28) []).take 2=[9,7] := rigid.2.2.2.2.2
  have ports := edge_ports width (base+28) _ _
    (actual_edge width rows hc (base+28) (by omega))
  let x : Nat := (rows.getD (base+28) []).getD 2 0
  have q28 : (rows.getD (base+28) []).take 3=[9,7,x] := by
    rw [take_three_from_pair _ (by rw [ports.1]; exact hw),pair28]
  have xb : x≤18 := ports.2.2.1 x (List.mem_of_mem_take (by rw [q28]; simp))
  obtain ⟨d,_da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 3 (by decide) hw 2 (by decide)
  have q29 : (rows.getD (base+29) []).take 2=[17,x%10+7+(x+d.val)/10] := by
    change (rows.getD (base+29) []).take 2=
      (step 28 ((rows.getD (base+28) []).take 3) d.val).take 2 at e28
    simpa only [q28,step28_prefix x d.val xb (Nat.le_of_lt_succ d.isLt)] using e28
  have value := congrArg (fun q : List Nat => q.getD 1 0) q29
  dsimp only at value
  rw [take_getD _ 2 1 (by decide)] at value
  rw [value]
  exact step28_second_bound x d.val xb (Nat.le_of_lt_succ d.isLt)

theorem caps_phase29_two_pair_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).take 2=[17,11] ∨
      (rows.getD (base+29) []).take 2=[17,16] := by
  obtain ⟨_a,_c,_aa,_ca,profile,q29,_q30,_q31,_q32⟩ :=
    caps_phase29_pair_profile width rows hc base hb
  have bound := caps_phase29_second_le_seventeen width rows hc base hb
  rcases profile with ⟨v11,_,_⟩ | ⟨v16,_,_⟩ | ⟨v18,_,_⟩
  · exact Or.inl (by simpa only [v11] using q29)
  · exact Or.inr (by simpa only [v16] using q29)
  · omega

theorem caps_phase29_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 2=1 ∧
      (rows.getD (base+29) []).take 2=[17,16-5*a.val] ∧
      (rows.getD (base+30) []).take 2=[15,13-9*a.val] ∧
      (rows.getD (base+31) []).take 2=[8,10] ∧
      (rows.getD (base+32) []).take 2=[18,1] := by
  exact caps_phase29_selected_profile width rows hc base hb
    (caps_phase29_two_pair_cover width rows hc base hb)

#print axioms caps_phase29_second_le_seventeen
#print axioms caps_phase29_two_pair_cover
#print axioms caps_phase29_forward_profile
#print axioms caps_phase29_pair_profile''')
actual=header+main
def pin(s):
 b=s.encode();return {'git_blob':hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
inverse=[]
for n,s in [('Terminal29PairFutureAlgebra',algebra),('Terminal29PairFutureActual',actual)]:
 before=(H/(n+'.lean')).read_text();p=S/(n+'.lean');p.write_text(s);inverse.append({'module':'P196.W20ScalarT240.'+n,'before':pin(before),'after':pin(s),'before_text':before,'after_text':s});print(json.dumps({'path':str(p),**pin(s)}))
(D/'NARROW_GATE_INVERSE.json').write_text(json.dumps({'schema':'P196_PHASE29_UNINVOKED_CONTRACT_CORRECTION_V1','status':'BOTH_PREDECESSORS_NOT_INVOKED','reason':'The same required heads also admit the explicit18/1 branch. The corrected generic profile retains it; the SAME actual phase28 prefix bounds the next second coefficient by17.','finite_query_calls':0,'native_calls':0,'whole_source_inverse':inverse},indent=2)+'\n')
