import FoldedAliasHitTime
namespace Fusion196.FactorSkipRaw
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily DecimalDigits Lychrel196
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- The fixed-width split identity is reproduced from ScalarRayDigits
-- (source c3b8b15e85722298dd7e5bf545b6ad29b7e8ca90), removing a separate import.
theorem value_split (d : Nat → Nat) (m n : Nat) :
    value d (m+n) = value d m + 10^m * value (fun i => d (m+i)) n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have e : m + (n+1) = m+n+1 := by omega
    rw [e]
    change value d (m+n) + d (m+n) * 10^(m+n) =
      value d m + 10^m * (value (fun i => d (m+i)) n + d (m+n)*10^n)
    rw [ih, Nat.pow_add]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm]

def raw (r t:Nat):Word:=⟨[10]++List.replicate r 9++[8]++List.replicate t 18,some 18⟩
def full (r t:Nat):List Nat:=(raw r t).pairs++[18]++(raw r t).pairs.reverse
def lv : List Nat → Nat
| []=>0
| a::as=>a+10*lv as

theorem lv_append (xs ys:List Nat):lv (xs++ys)=lv xs+10^xs.length*lv ys:=by
  induction xs with
  | nil=>simp [lv]
  | cons x xs ih=>
    simp only [List.cons_append,lv,ih,List.length_cons,Nat.pow_succ,Nat.mul_add]
    rw [Nat.mul_comm (10^xs.length) 10,Nat.mul_assoc]
    omega

theorem lv_ofFn (d:Nat→Nat)(m:Nat):lv (List.ofFn (fun i:Fin m=>d i.val))=value d m:=by
  induction m generalizing d with
  | zero=>simp [lv,value]
  | succ m ih=>
    rw [List.ofFn_succ]
    simp only [lv,Fin.val_zero,Fin.val_succ]
    rw [show (fun i:Fin m=>d (i.val+1))=(fun i:Fin m=>d (1+i.val)) by funext i; rw [Nat.add_comm]]
    rw [ih (fun i=>d (1+i)),show m+1=1+m by omega,value_split d 1 m]
    simp [value]

theorem full_of_real (r t n:Nat)(h:Realizes n (raw r t)):
    ∃ L d,Canonical n d L ∧ List.ofFn (fun i:Fin L=>columnSum d L i.val)=full r t:=by
  obtain ⟨L,d,hcan,hfold⟩:=h
  refine ⟨L,d,hcan,?_⟩
  have hp:=congrArg Word.pairs hfold
  have hc:=congrArg Word.center hfold
  have hm:L/2=(raw r t).pairs.length:=by simpa [foldPrefix] using congrArg List.length hp
  have hodd:L%2=1:=by
    change inputCenter L (columnSum d L)=some 18 at hc
    by_cases h:L%2=0
    · simp [inputCenter,h] at hc
    · omega
  have hcenter:columnSum d L (L/2)=18:=by simpa [foldPrefix,inputCenter,hodd,raw] using hc
  have hlen:L=2*(raw r t).pairs.length+1:=by omega
  have hfull:(full r t).length=L:=by simp [full];omega
  apply List.ext_getElem?
  intro i
  by_cases hi:i<L
  · rw [List.getElem?_ofFn,dif_pos hi]
    by_cases ho:i<L/2
    · have e:=congrArg (fun x:List Nat=>x[i]?) hp
      rw [foldPrefix] at e
      simp only [List.getElem?_ofFn,ho,dif_pos] at e
      unfold full
      rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by omega)]
      exact e
    · by_cases he:i=L/2
      · subst i
        unfold full
        rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega)]
        rw [show L/2-(raw r t).pairs.length=0 by omega,hcenter]
        rfl
      · have hi':L-1-i<L/2:=by omega
        have e:=congrArg (fun x:List Nat=>x[L-1-i]?) hp
        rw [foldPrefix] at e
        simp only [List.getElem?_ofFn,hi',dif_pos] at e
        rw [columnSum_symmetric d L i hi]
        unfold full
        rw [List.getElem?_append_right (by simp;omega),List.getElem?_reverse (by simp;omega)]
        have heq:(raw r t).pairs.length-1-(i-((raw r t).pairs++[18]).length)=L-1-i:=by simp;omega
        rw [heq]
        exact e
  · rw [List.getElem?_ofFn,dif_neg hi,List.getElem?_eq_none (by omega)]

theorem nine (r:Nat):lv (List.replicate r 9)+1=10^r:=by
  induction r with
  | zero=>simp [lv]
  | succ r ih=>simp only [List.replicate_succ,lv,Nat.pow_succ];omega

theorem eighteen (r:Nat):lv (List.replicate r 18)+2=2*10^r:=by
  induction r with
  | zero=>simp [lv]
  | succ r ih=>simp only [List.replicate_succ,lv,Nat.pow_succ];omega

theorem full_shape (r t:Nat):full r t=[10]++List.replicate r 9++[8]++List.replicate (2*t+1) 18++[8]++List.replicate r 9++[10]:=by
  simp only [full,raw,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_nil,List.append_assoc]
  rw [←List.replicate_one (a:=18)]
  simp only [←List.append_assoc, List.replicate_append_replicate]
  rw [show t+(1+t)=2*t+1 by omega]

theorem full_value (r t:Nat):
    lv (full r t)+11*10^(r+1)=11*10^(r+1)*10^(r+2*t+3):=by
  rw [full_shape]
  simp only [←List.append_assoc,lv_append,List.length_singleton,List.length_replicate,List.length_append,lv,Nat.mul_zero,Nat.add_zero]
  simp only [Nat.pow_add]
  have h9:=nine r
  have h18:=eighteen (2*t+1)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.pow_one] at ⊢
  simp only [←Nat.mul_assoc,Nat.reduceMul,Nat.reducePow,Nat.one_mul] at ⊢
  rw [Nat.mul_comm 2 t] at h18
  let A:=10^r
  let B:=10^(t*2)
  let X:=lv (List.replicate r 9)
  let Y:=lv (List.replicate (t*2+1) 18)
  change 10+10*X+80*A+100*A*Y+8000*A*B+10000*A*B*X+100000*A*A*B+10*A*11=10*A*A*B*11000
  have hx:X+1=A:=h9
  have hy:Y+2=20*B:=by
    change _=20*10^(t*2)
    rw [Nat.pow_succ] at h18
    rw [h18]
    change 2*(10^(t*2)*10)=(2*10)*10^(t*2)
    ac_rfl
  have hx2:=congrArg (fun z:Nat=>A*B*z) hx
  have hy2:=congrArg (fun z:Nat=>A*z) hy
  simp only [Nat.mul_add,Nat.mul_one] at hx2 hy2
  have hB:A*B*A=A*A*B:=by ac_rfl
  have hy3:A*2=2*A:=Nat.mul_comm _ _
  have hy4:A*(20*B)=20*(A*B):=by ac_rfl
  rw [hB] at hx2
  rw [hy3,hy4] at hy2
  rw [show 100*A*Y=100*(A*Y) by ac_rfl,
      show 8000*A*B=8000*(A*B) by ac_rfl,
      show 10000*A*B*X=10000*(A*B*X) by ac_rfl,
      show 100000*A*A*B=100000*(A*A*B) by ac_rfl,
      show 10*A*11=110*A by change 10*A*11=(10*11)*A; ac_rfl,
      show 10*A*A*B*11000=110000*(A*A*B) by change 10*A*A*B*11000=(10*11000)*(A*A*B); ac_rfl]
  omega

theorem alias_target (r t n:Nat)(h:Realizes n (raw r t)):
    step n=11*10^(r+1)*(10^(r+2*t+3)-1):=by
  obtain ⟨L,d,hd,hfull⟩:=full_of_real r t n h
  have hstep:step n=value (columnSum d L) L:=by
    rw [←hd.2.2.2,Lychrel196.step,reverse10_value d L hd.2.1 (Or.inr hd.2.2.1)]
    exact (value_add d (reflected d L) L).symm
  rw [←lv_ofFn,hfull] at hstep
  have hv:=full_value r t
  have hx:0<10^(r+2*t+3):=Nat.pow_pos (by decide)
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem actual_safe (r t:Nat)(hr:0<r)(n:Nat)(h:Realizes n (raw r t)):
    ¬Palindrome n∧¬Palindrome (step n):=by
  refine ⟨real_odd_not_palindrome _ _ h ⟨9,?_,by decide⟩,
    real_high_head_safe _ _ h ⟨10,by simp [raw],by decide⟩ (by simp [raw])⟩
  simp [raw,show r≠0 by omega]

def decode (g n:Nat):State:=⟨g,n/20,(n/10)%2,if g=0 then -1 else Int.ofNat (n%10),true⟩
theorem repeat_column (s:State)(a b n:Nat)(ht:Transition s a s)(he:emit s a s.high=b):
    Walk s s (List.replicate n a) (List.replicate n b):=by
  subst b
  induction n with
  | zero=>exact Walk.nil s
  | succ n ih=>exact Walk.cons ht ih
def targetRaw (r t:Nat):Word:=⟨[1,0]++List.replicate r 9++[18,17]++List.replicate t 18,none⟩

theorem true_growth (r t:Nat):CompleteStep (raw (r+1) t) (targetRaw r t):=by
  have hP:Walk (initial 1) (decode 1 29) [10,9] [1,0]:=
    Walk.cons (show Transition (initial 1) 10 (decode 1 20) by decide) (Walk.cons (show Transition (decode 1 20) 9 (decode 1 29) by decide) (Walk.nil _))
  have hR:Walk (decode 1 29) (decode 1 29) (List.replicate r 9) (List.replicate r 9):=
    repeat_column _ _ _ r (by decide) (by decide)
  have hM:Walk (decode 1 29) (decode 1 19) [8] [18]:=
    Walk.cons (by decide) (Walk.nil _)
  cases t with
  | zero=>
    refine ⟨1,decode 1 19,[1,0]++List.replicate r 9++[18],by decide,?_,?_,?_,?_⟩
    · simpa [raw,List.replicate_succ,List.append_assoc] using appendWalk (appendWalk hP hR) hM
    · change Terminal (decode 1 19) (some 18);decide
    · simp [raw,targetRaw,show terminalExtra (decode 1 19) (some 18)=some 17 by decide,List.append_assoc]
    · change terminalCenter (decode 1 19) (some 18)=none;decide
  | succ t=>
    have hA:Walk (decode 1 19) (decode 1 39) [18] [17]:=
      Walk.cons (by decide) (Walk.nil _)
    have hT:Walk (decode 1 39) (decode 1 39) (List.replicate t 18) (List.replicate t 18):=
      repeat_column _ _ _ t (by decide) (by decide)
    refine ⟨1,decode 1 39,[1,0]++List.replicate r 9++[18,17]++List.replicate t 18,by decide,?_,?_,?_,?_⟩
    · simpa [raw,List.replicate_succ,List.append_assoc] using appendWalk (appendWalk (appendWalk (appendWalk hP hR) hM) hA) hT
    · change Terminal (decode 1 39) (some 18);decide
    · simp [raw,targetRaw,show terminalExtra (decode 1 39) (some 18)=some 18 by decide,List.append_assoc,←List.replicate_succ']
    · change terminalCenter (decode 1 39) (some 18)=none;decide

theorem actual_birth (r t:Nat):
    ∃ n,0<n∧Realizes n (raw (r+1) t)∧Realizes (step n) (targetRaw r t)∧
      step n=11*10^(r+2)*(10^(r+1+2*t+3)-1)∧¬Palindrome n∧¬Palindrome (step n):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (true_growth r t)
  exact ⟨n,hn,h0,complete_numeric_step (true_growth r t) n h0,by simpa [show r+1+1=r+2 by omega] using alias_target _ _ n h0,
    (actual_safe _ _ (by omega) n h0).1,(actual_safe _ _ (by omega) n h0).2⟩

def priorRaw (r t:Nat):Word:=⟨List.replicate (r+1) 9++List.replicate (t+1) 18,none⟩

theorem prior_growth (r t:Nat):CompleteStep (priorRaw r t) (raw r t):=by
  have hP:Walk (initial 1) (decode 1 10) [9] [10]:=
    Walk.cons (show Transition (initial 1) 9 (decode 1 10) by decide) (Walk.nil _)
  have hR:Walk (decode 1 10) (decode 1 10) (List.replicate r 9) (List.replicate r 9):=
    repeat_column _ _ _ r (by decide) (by decide)
  have hM:Walk (decode 1 10) (decode 1 39) [18] [8]:=
    Walk.cons (show Transition (decode 1 10) 18 (decode 1 39) by decide) (Walk.nil _)
  have hT:Walk (decode 1 39) (decode 1 39) (List.replicate t 18) (List.replicate t 18):=
    repeat_column _ _ _ t (by decide) (by decide)
  refine ⟨1,decode 1 39,(raw r t).pairs,by decide,?_,?_,?_,?_⟩
  · simpa [raw,priorRaw,List.replicate_succ,List.append_assoc] using
      appendWalk (appendWalk (appendWalk hP hR) hM) hT
  · change Terminal (decode 1 39) none;decide
  · simp [show terminalExtra (decode 1 39) none=none by decide,raw,priorRaw]
  · change terminalCenter (decode 1 39) none=some 18;decide

theorem actual_two_growth (r t:Nat):
    ∃ n,0<n∧Realizes n (priorRaw (r+1) t)∧Realizes (step n) (raw (r+1) t)∧
      Realizes (step (step n)) (targetRaw r t)∧
      step (step n)=11*10^(r+2)*(10^(r+1+2*t+3)-1)∧
      ¬Palindrome n∧¬Palindrome (step n)∧¬Palindrome (step (step n)):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (prior_growth (r+1) t)
  have h1:=complete_numeric_step (prior_growth (r+1) t) n h0
  have h2:=complete_numeric_step (true_growth r t) _ h1
  refine ⟨n,hn,h0,h1,h2,by simpa [show r+1+1=r+2 by omega] using alias_target _ _ _ h1,?_,?_,?_⟩
  · exact real_odd_not_palindrome _ _ h0 ⟨9,by simp [priorRaw],by decide⟩
  · exact (actual_safe _ _ (by omega) _ h1).1
  · exact (actual_safe _ _ (by omega) _ h1).2

#print axioms prior_growth
#print axioms actual_two_growth
#print axioms true_growth
#print axioms actual_birth
#print axioms full_of_real
#print axioms full_shape
#print axioms full_value
#print axioms alias_target
#print axioms actual_safe
end Fusion196.FactorSkipRaw
