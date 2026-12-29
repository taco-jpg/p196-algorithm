exec(open('search-small.py').read().split('y1=cell')[0])
sels=[json.load(open('head13-d2.json'))['layers'][-1]['trans']]
for j in range(3):sels.append(json.load(open(f'adaptive-chosen-{j}.json'))['layers'][-1]['trans'])
for V in sels:T,A=augment(T,A,V,cap=1000)
K=len(T);print('adaptive final states',K); a=0;p=[]
for q in [10,3,15]:a=T[a][q];p.append(a)
# input q's exact native path from original row tables
print('witness input states',p,'final input',A[a][9])
out=f'''import CompactCandidate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate Fusion196.Forward
open ProductTest TerminalGraph DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def adaptiveTr : Array (Array Nat) := #[\n'''+',\n'.join('#['+','.join(map(str,row))+']' for row in T)+'''\n]
def adaptiveFinal : Array (Array Bool) := #[\n'''+',\n'.join('#['+','.join('true' if x else 'false' for x in row)+']' for row in A)+f'''\n]
def adaptive121 : DFA {K} := arrDFA (by decide) adaptiveTr adaptiveFinal 1
theorem adaptive_seed : adaptive121.accepts ⟨[7],some 18⟩ := rfl
theorem adaptive_alias : adaptive121.run adaptive121.start [10,3,15] = adaptive121.run adaptive121.start [15] := by decide +kernel
def qAdaptive (i : Nat) : Nat :=
  if i=0 ∨ i=6 then 10 else if i=1 ∨ i=5 then 3 else if i=2 ∨ i=4 then 15 else 16
theorem adaptive_adm : Admissible 7 qAdaptive := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have h : i=3 := by omega
    subst i
    decide
theorem adaptive_link : Link ⟨[10,3,15],some 16⟩ ⟨[1,4,9,13],none⟩ :=
  ⟨7,qAdaptive,adaptive_adm,by decide +kernel,by decide +kernel⟩
theorem adaptive_forbidden : ¬ learner54.accepts ⟨[1,4,9,13],none⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [1,4,9,13]) none = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem adaptive_clash : checkCounter adaptive121 adaptive121 ⟨[1,4,9,13],none⟩
    [.row 24 {p[0]},.row 17 {p[1]},.row 41 {p[2]},.extra] = true := by decide +kernel
theorem adaptive_no_closed : ¬ Closed adaptive121 := by
  intro hc
  have h := checkCounter_sound adaptive121 adaptive121 _ _ adaptive_clash
  exact h.2 ((image_inclusion adaptive121).2 ⟨hc,adaptive_seed⟩ _ h.1)
theorem adaptive_second_conflict {{N : Nat}} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) :
    M.run M.start [10,3,15] ≠ M.run M.start [15] := by
  intro he
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have h15 : M.accepts ⟨[15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hseed,seed_actual_link⟩))
  have hx : M.accepts ⟨[10,3,15],some 16⟩ := by
    change M.final (M.run M.start [10,3,15]) (some 16) = true
    rwa [he]
  have hv : M.accepts ⟨[1,4,9,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hx,adaptive_link⟩))
  exact adaptive_forbidden ((learner_maximal M).1 hs _ hv)
theorem adaptive_no_relabel (M : DFA {K}) (hstep : ∀ a q, M.step a q = adaptive121.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin {K}) (xs : List Nat) : M.run a xs = adaptive121.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := adaptive_second_conflict M h.1 h.2.2 h.2.1
    have hz : M.start = adaptive121.start := Fin.ext rfl
    rw [hrun,hrun,hz] at hn
    exact False.elim (hn adaptive_alias)
#print axioms adaptive_seed
#print axioms adaptive_alias
#print axioms adaptive_adm
#print axioms adaptive_link
#print axioms adaptive_forbidden
#print axioms adaptive_clash
#print axioms adaptive_no_closed
#print axioms adaptive_second_conflict
#print axioms adaptive_no_relabel
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
'''
Path('AdaptiveCandidate.lean').write_text(out)
