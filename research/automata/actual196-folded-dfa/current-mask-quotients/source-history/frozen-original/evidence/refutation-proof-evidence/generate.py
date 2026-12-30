from pathlib import Path
import re,json,hashlib
ROOT=Path('/tmp/p196-r532')
OUT=ROOT/'lean/P196/FoldedDFAMonitor'
EVID=ROOT/'refutation-proof-evidence'
SEARCH=ROOT/'native/search'

def word(s):
 return [ord(c)-97 for c in s[:-1]],None if s[-1]=='A' else 2*(ord(s[-1])-66)
def leanword(w):
 p,c=w
 return '⟨['+','.join(map(str,p))+'], '+('none' if c is None else 'some '+str(c))+'⟩'
def step(w):
 p,c=w
 a=p+([] if c is None else [c])+p[::-1]
 ds=[];carry=0
 for x in a:
  x+=carry;ds.append(x%10);carry=x//10
 if carry:ds.append(carry)
 k=len(ds)//2
 return [ds[i]+ds[-1-i] for i in range(k)],None if len(ds)%2==0 else 2*ds[k]
old=(OUT/'AdjacentCounts/Orbit95.lean').read_text().split('def to95 : List Word := [',1)[1].split('theorem to95_check',1)[0]
prior=[]
for ps,cs in re.findall(r'⟨\[(.*?)\], (none|some \d+)⟩',old):
 prior.append(([int(x) for x in ps.split(',') if x],None if cs=='none' else int(cs.split()[1])))
assert len(prior)==95
actual=[([7],18)]+prior
after=[]
while len(actual)<=126:
 after.append(step(actual[-1]));actual.append(after[-1])
core='''import P196.FoldedDFAMonitor.AdjacentCounts.Orbit95

/-! Literal transition-table exclusions for the new current-mask search.
The accepted arithmetic through time 95 is imported unchanged. Only the
new time-95 through time-126 continuation is checked here. -/
namespace CurrentMaskRefutations
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LocalCounts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def after95 : List Word := [
'''+',\n'.join('  '+leanword(w) for w in after)+''']

theorem after95_check : checkForwardChain '''+leanword(prior[-1])+''' after95 = true := by
  decide +kernel

def actualWords : List Word := (⟨[7], some 18⟩ :: to95) ++ after95

theorem actual_accepted {N : Nat} (M : DFA N) (I : Invariant M.accepts)
    (w : Word) (h : w ∈ actualWords) : M.accepts w := by
  have before := along I _ _ to95_check I.seed
  have later := along I _ _ after95_check (actual95 I)
  change w ∈ (⟨[7], some 18⟩ :: to95) ++ after95 at h
  rcases List.mem_append.mp h with h | h
  · exact before w h
  · exact later w (List.mem_cons_of_mem _ h)

def rowsCheck (N : Nat) (rows : List (List Nat)) : Bool :=
  (rows.length == N && rows.all (fun row => row.length == 19)) &&
    rows.all (fun row => row.all (fun q => decide (q < N)))

def tableModel {N : Nat} (positive : 0 < N) (rows : List (List Nat))
    (finals : Fin N → Option Nat → Bool) : DFA N where
  positive := positive
  step := fun s x => ⟨((rows.getD s.val []).getD x 0) % N, Nat.mod_lt _ positive⟩
  final := finals

private theorem all_getD {α : Type} (test : α → Bool) (fallback : α)
    (hf : test fallback = true) (xs : List α) (h : xs.all test = true) (i : Nat) :
    test (xs.getD i fallback) = true := by
  induction xs generalizing i with
  | nil => simpa using hf
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using ih h.2 i

theorem table_step_exact {N : Nat} (positive : 0 < N) (rows : List (List Nat))
    (finals : Fin N → Option Nat → Bool) (h : rowsCheck N rows = true)
    (s : Fin N) (x : Nat) :
    ((tableModel positive rows finals).step s x).val = (rows.getD s.val []).getD x 0 := by
  have hr := (Bool.and_eq_true.mp h).2
  have hrow := all_getD (fun row : List Nat => row.all (fun q => decide (q < N)))
    [] (by rfl) rows hr s.val
  have hv := all_getD (fun q => decide (q < N)) 0
    (by exact decide_eq_true positive) (rows.getD s.val []) hrow x
  exact Nat.mod_eq_of_lt (of_decide_eq_true hv)

/-- Agreement is required on exactly the original nineteen-symbol alphabet. -/
def TableAgrees {N : Nat} (M : DFA N) (rows : List (List Nat)) : Prop :=
  ∀ s x, x < 19 → (M.step s x).val = (rows.getD s.val []).getD x 0

theorem run_agrees {N : Nat} (M Q : DFA N)
    (h : ∀ s x, x < 19 → M.step s x = Q.step s x) (p : List Nat) :
    (∀ x ∈ p, x < 19) → ∀ s, M.run s p = Q.run s p := by
  induction p with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro hp s
    simp only [DFA.run_cons]
    rw [h s x (hp x (by simp))]
    exact ih (fun y hy => hp y (List.mem_cons_of_mem x hy)) _

theorem matching_run {N : Nat} (positive : 0 < N) (rows : List (List Nat))
    (hrows : rowsCheck N rows = true) (M : DFA N) (h : TableAgrees M rows)
    (p : List Nat) (hp : ∀ x ∈ p, x < 19) :
    M.run M.start p = (tableModel positive rows M.final).run
      (tableModel positive rows M.final).start p := by
  apply run_agrees M (tableModel positive rows M.final) _ p hp M.start
  intro s x hx
  apply Fin.ext
  exact (h s x hx).trans (table_step_exact positive rows M.final hrows s x).symm

theorem collision_rejected {N : Nat} (M : DFA N) (I : Invariant M.accepts)
    (actual bad : Word) (ha : actual ∈ actualWords)
    (hb : checkBadChain bad [] = true)
    (center : actual.center = bad.center)
    (collision : M.run M.start actual.pairs = M.run M.start bad.pairs) : False := by
  have accepted := actual_accepted M I actual ha
  have rejected : ¬ M.accepts bad := fun h => impossible I bad [] hb h
  apply rejected
  change M.final (M.run M.start bad.pairs) bad.center = true
  change M.final (M.run M.start actual.pairs) actual.center = true at accepted
  rw [← center, ← collision]
  exact accepted

theorem invariant_of_original {N : Nat} (M : DFA N) (hc : Closed M)
    (hs : Safe M) (seed : M.accepts ⟨[7], some 18⟩) : Invariant M.accepts :=
  ⟨seed, fun _ hr ha => ready_step_accepted M hc hr ha,
    fun _ hr ha hb => ready_bad_rejected M hs hr hb ha⟩

#print axioms after95_check
#print axioms table_step_exact
#print axioms collision_rejected
end CurrentMaskRefutations
'''
(OUT/'CurrentMaskRefutationsCore.lean').write_text(core)
manifest={'cases':[],'accepted_prefix_source_sha256':hashlib.sha256((OUT/'AdjacentCounts/Orbit95.lean').read_bytes()).hexdigest(),'new_arithmetic_interval':[95,126]}
for index in range(31):
 name=f'Round{index:03}'
 replay=SEARCH/'cegis'/('round000-replay.json' if index==0 else f'round{index:03}.replay.json')
 d=json.loads(replay.read_text())
 matrix=(SEARCH if index==0 else SEARCH/'cegis')/f'round{index:03}.saturated.dfa'
 assert hashlib.sha256(matrix.read_bytes()).hexdigest()==d['product_sha256']
 lines=matrix.read_text().splitlines();n=int(lines[0]);vals=[list(map(int,l.split())) for l in lines[1:]]
 assert len(vals)==n and all(len(r)==20 and 0<=r[0]<2048 and all(0<=v<n for v in r[1:]) for r in vals)
 rows=[r[1:] for r in vals]
 assert d['distance']==0 and len(d['path'])==1 and len(d['substitutions'])==1
 w=word(d['substitutions'][0]['from_word']);b=word(d['path'][0])
 assert w==actual[d['actual_index']]
 assert w[1]==b[1]
 def run(p):
  q=0
  for x in p:q=rows[q][x]
  return q
 assert run(w[0])==run(b[0])==d['substitutions'][0]['state']
 text='''import P196.FoldedDFAMonitor.CurrentMaskRefutationsCore

/-! Exact saved transition matrix; arbitrary terminal acceptance bits.
Native source SHA-256: '''+d['product_sha256']+'''
Actual orbit index: '''+str(d['actual_index'])+'''. Alias: '''+d['path'][0]+'''. -/
namespace CurrentMaskRefutations.'''+name+'''
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LocalCounts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def rows : List (List Nat) := [
'''+',\n'.join('  ['+','.join(map(str,r))+']' for r in rows)+''']

theorem rows_check : rowsCheck '''+str(n)+''' rows = true := by decide +kernel

def machine (finals : Fin '''+str(n)+''' → Option Nat → Bool) : DFA '''+str(n)+''' :=
  tableModel (by decide) rows finals

def actual : Word := '''+leanword(w)+'''
def bad : Word := '''+leanword(b)+'''

theorem actual_member : actual ∈ actualWords := by decide +kernel

theorem bad_check : checkBadChain bad [] = true := by decide +kernel

theorem run_collision :
    (machine (fun _ _ => false)).run (machine (fun _ _ => false)).start actual.pairs =
    (machine (fun _ _ => false)).run (machine (fun _ _ => false)).start bad.pairs := by
  decide +kernel

theorem no_agreeing_invariant (M : DFA '''+str(n)+''') (I : Invariant M.accepts)
    (h : TableAgrees M rows) : False := by
  have hp : ∀ x ∈ actual.pairs, x < 19 := by decide +kernel
  have hn : ∀ x ∈ bad.pairs, x < 19 := by decide +kernel
  have left := matching_run (by decide : 0 < '''+str(n)+''') rows rows_check M h actual.pairs hp
  have right := matching_run (by decide : 0 < '''+str(n)+''') rows rows_check M h bad.pairs hn
  have middle : (machine M.final).run (machine M.final).start actual.pairs =
      (machine M.final).run (machine M.final).start bad.pairs := run_collision
  exact collision_rejected M I actual bad actual_member bad_check
    (by decide +kernel) (left.trans (middle.trans right.symm))

theorem no_literal_closed_safe
    (finals : Fin '''+str(n)+''' → Option Nat → Bool)
    (hc : Closed (machine finals)) (hs : Safe (machine finals))
    (seed : (machine finals).accepts ⟨[7], some 18⟩) : False := by
  apply no_agreeing_invariant (machine finals) (invariant_of_original _ hc hs seed)
  intro s x _
  exact table_step_exact _ rows finals rows_check s x

theorem no_passing_boolean_certificate (B : BooleanDFA '''+str(n)+''')
    (raw : Fin '''+str(n)+''' → MonitorState → Bool)
    (rb : State → Fin '''+str(n)+''' → Fin '''+str(n)+''' → Bool)
    (h : TableAgrees B.toDFA rows) : checkBooleanCertificate196 B raw rb ≠ true := by
  intro pass
  exact no_agreeing_invariant B.toDFA (of_boolean B raw rb pass) h

#print axioms rows_check
#print axioms no_literal_closed_safe
#print axioms no_passing_boolean_certificate
end CurrentMaskRefutations.'''+name+'\n'
 module='CurrentMaskRefutations'+name+'.lean'
 (OUT/module).write_text(text)
 manifest['cases'].append({'round':index,'states':n,'actual_index':d['actual_index'],'actual':d['substitutions'][0]['from_word'],'alias':d['path'][0],'collision_state':run(w[0]),'matrix':str(matrix),'matrix_sha256':d['product_sha256'],'replay':str(replay),'replay_sha256':hashlib.sha256(replay.read_bytes()).hexdigest(),'lean_module':'P196.FoldedDFAMonitor.'+module[:-5],'lean_source_sha256':hashlib.sha256(text.encode()).hexdigest()})
(EVID/'generation.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'cases':len(manifest['cases']),'generated_core':str(OUT/'CurrentMaskRefutationsCore.lean'),'new_arithmetic':[95,126]}))
