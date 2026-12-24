"""Render original-edge Lean certificates from immutable saved families.
This generator performs only JSON/list/hash operations. It does not import or
call any transition, original model, solver, compiler or proof checker.
"""
from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent
ONCE=HERE.parent/'prefix17414_refinement_once'
OUT=HERE/'source/P196/N228RootPrefix17414'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
compact=lambda x:json.dumps(x,separators=(',',':'))
def save(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_text()==s
    else:p.write_text(s)
assert sha(ONCE/'result.json')=='24a0d754090b81c922d477b440b330551c42d315a00f238f908cc016215f1f7f'
assert sha(ONCE/'transition_journal.jsonl')=='ebf0bb62641f8e8c5c9180c6689ca32cf748d50fdf4ed69bd927725ac5989540'
r=json.loads((ONCE/'result.json').read_bytes())
assert r['status']=='ALL_ORIGINS_EMPTY' and r['completed_edges']==23
assert r['old_three_cell_transition_evaluations']==0 and r['fresh_four_cell_evaluations']==400
S=[[P for P,mask in layer] for layer in r['layers']]
assert S[0]==[[17,4,14,a] for a in range(19)]
journal=[json.loads(s) for s in (ONCE/'transition_journal.jsonl').read_text().splitlines()]
candidates={};fresh={};pending=None
for e in journal:
    if e['status']=='FRESH_FOUR_CELL_INTENT':
        assert pending is None
        pending=e
    elif e['status']=='FRESH_FOUR_CELL_COMPLETED':
        assert pending and pending['key']==e['key'] and pending['sequence']==e['sequence']
        pending=None
        t,P,b=e['key'];key=(t,tuple(P))
        fresh[(t,tuple(P),b)]=e['result']
        candidates.setdefault(key,set())
        if e['result']['kind']=='PREFIX':candidates[key].add(tuple(e['result']['prefix']))
        else:assert e['result']['kind']=='REJECTED'
    elif e['status'] in ('CACHED_RELATION_LOOKUP','SAVED_FAMILY_SUPERSET_REUSE'):
        assert pending is None
        key=(e['phase'],tuple(e['source']))
        assert key not in candidates
        candidates[key]=set(map(tuple,e['targets']))
    else:raise ValueError(e['status'])
assert pending is None and len(fresh)==400
for t in range(23):
    target=set().union(*(candidates[(t,tuple(P))] for P in S[t]))
    assert target==set(map(tuple,S[t+1]))
old=(ONCE/'known174132.lean.txt').read_text()
old21=json.loads(re.search(r'^def prefixes21 : List \(List Nat\) := (.*)$',old,re.M).group(1))
assert set(map(tuple,S[21]))<=set(map(tuple,old21))
NS='N228RootPrefix17414';MOD='P196.'+NS
header=f'''namespace {NS}
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''
files={}
files['Data']='import Init\n\nnamespace '+NS+'\n'+''.join(
    f'def prefixes{t} : List (List Nat) := {compact(rows)}\n' for t,rows in enumerate(S[:22]))+'end '+NS+'\n'
files['Support']=f'''import {MOD}.Data
import P196.N228IndexedPrefixCertificate.Basic
import P196.N76LiteralBridge.PeriodicAdapter

{header}/-- Candidate indices come only from saved transition rows. This definition
does not assert their validity: each proposed pair is checked below by the
unchanged kernel-checked indexed certificate interface. -/
def pickIndex (f : Frame) (D : List (List Nat)) (P : List Nat) (b : Nat) :
    List Nat → Nat
  | [] => 0
  | i::I =>
      if N228IndexedPrefixCertificate.choiceCheck f D P b i = true then i
      else pickIndex f D P b I

def proposalIndices (f : Frame) (D : List (List Nat)) :
    List (List Nat) → List (List Nat) → List (Nat × Nat)
  | P::S, J::C =>
      (pickIndex f D P 0 J, pickIndex f D P 1 J) :: proposalIndices f D S C
  | _, _ => []

end {NS}
'''
groups=[[0,1,2,3],[4,5,6],[7],[8],[9,10],[11,12],[13,14],[15,16,17],[18,19,20]]
assembly=[];endpoint_modules={};prev='Support'
for phases in groups:
    name='Phase'+str(phases[0]).zfill(2)
    body=f'import {MOD}.{prev}\n\n'+header
    for t in phases:
        size=8 if t==7 else 24
        chunks=[S[t][i:i+size] for i in range(0,len(S[t]),size)]
        names=[];proofs=[];rows_record=[]
        for ci,C in enumerate(chunks):
            source=f'source{t}_{ci}';prop=f'indices{t}_{ci}';checked=f'piece{t}_{ci}'
            names.append(source);proofs.append(checked)
            ds={tuple(P):j for j,P in enumerate(S[t+1])}
            J=[[ds[P] for P in sorted(candidates[(t,tuple(Q))])] for Q in C]
            for js in J:assert all(0<=i<len(S[t+1]) for i in js)
            body+=f'private def {source} : List (List Nat) := {compact(C)}\n\n'
            if t<7:
                I=[]
                for P in C:
                    pair=[]
                    for b in (0,1):
                        e=fresh[(t,tuple(P),b)]
                        pair.append(ds[tuple(e['prefix'])] if e['kind']=='PREFIX' else 0)
                    I.append(pair)
                pairs='['+','.join(f'({i},{j})' for i,j in I)+']'
                body+=f'private def {prop} : List (Nat × Nat) := {pairs}\n\n'
                proposal_kind='literal_indices_from_fresh_completed_journal'
            else:
                cname=f'candidates{t}_{ci}'
                body+=f'private def {cname} : List (List Nat) := {compact(J)}\n\n'
                body+=f'''private def {prop} : List (Nat × Nat) :=
  proposalIndices (tableFrame {t}) prefixes{t+1} {source} {cname}

'''
                proposal_kind='kernel_selection_within_saved_candidate_indices_no_transition_recomputation'
            body+=f'''private theorem indexed{t}_{ci} :
    N228IndexedPrefixCertificate.check (tableFrame {t}) prefixes{t+1}
      {source} {prop} = true := by
  decide +kernel

private theorem {checked} :
    stepCheck (tableFrame {t}) {source} prefixes{t+1} = true :=
  N228IndexedPrefixCertificate.sound (tableFrame {t})
    prefixes{t+1} {source} {prop} indexed{t}_{ci}

'''
            rows_record.append({'source':C,'candidate_indices':J,'proposal_kind':proposal_kind})
        concat=names[0];witness=proofs[0]
        for n,p in zip(names[1:],proofs[1:]):
            concat=f'({concat} ++ {n})';witness=f'(And.intro {witness} {p})'
        body+=f'theorem checked{t} : stepCheck (tableFrame {t}) prefixes{t} prefixes{t+1} = true := by\n'
        if len(chunks)==1:
            body+=f'  exact {proofs[0]}\n\n'
        else:
            body+=f'''  change stepCheck (tableFrame {t}) {concat} prefixes{t+1} = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using {witness}

'''
        body+=f'''theorem step{t} (Q Z : List Nat) (hE : Accept (tableFrame {t}) Q Z)
    (hp : HasPrefix prefixes{t} Q) : HasPrefix prefixes{t+1} Z :=
  transfer (tableFrame {t}) prefixes{t} prefixes{t+1} Q Z
    (by decide) (by decide) (by decide) checked{t} hp hE

'''
        endpoint_modules[f'{NS}.checked{t}']=f'{MOD}.{name}'
        assembly.append({'phase':t,'source_rows':len(S[t]),'target_rows':len(S[t+1]),'chunks':rows_record})
    body+=''.join(f'#print axioms checked{t}\n' for t in phases)
    files[name]=body+f'end {NS}\n';prev=name

basic=f'''import {MOD}.{prev}
import P196.N228RootPrefix174132.Basic

{header}theorem initial_mem (a : Fin 19) : [17,4,14,a.val] ∈ prefixes0 := by
  revert a
  decide +kernel

/-- This includes the actual right border, which a prefix relaxation omits. -/
theorem short_window_checked :
    frameWindow (tableFrame 0) [17,4,14] = [12,12,9,6] := by
  decide +kernel

theorem no_exact_three (Z : List Nat)
    (h : Accept (tableFrame 0) [17,4,14] Z) : False := by
  have hw := h.2.2.1
  rw [short_window_checked] at hw
  change [12,12,9,6] = Z ++ [5] at hw
  have hr := congrArg List.reverse hw
  rw [List.reverse_append] at hr
  have hh := congrArg (fun L : List Nat => L.headD 0) hr
  change (6 : Nat) = 5 at hh
  omega

theorem phase21_cover :
    prefixes21.all (fun P => decide (P ∈ N228RootPrefix174132.prefixes21)) = true := by
  decide +kernel

/-- The same actual phase21 word enters the already checked last two edges. -/
theorem no_literal_prefixes (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
'''
for t in range(21):
    basic+=f'  have h{t+1} := step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n'
basic+='''  have old21 : HasPrefix N228RootPrefix174132.prefixes21 (Q 21) := by
    obtain ⟨P,hP,T,hQ⟩ := h21
    exact ⟨P,of_decide_eq_true ((List.all_eq_true.mp phase21_cover) P hP),T,hQ⟩
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) old21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/-- Every finite suffix is covered; the exact three-cell word uses its full
outgoing border and a longer word uses its own bounded fourth coefficient. -/
theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,14] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  cases T with
  | nil =>
      have h0 := hE 0 (by decide)
      rw [hroot] at h0
      exact no_exact_three (Q 1) h0
  | cons a T =>
      have ha : a ≤ 18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      have hp : HasPrefix prefixes0 (Q 0) :=
        ⟨[17,4,14,a],initial_mem ⟨a,by omega⟩,T,hroot⟩
      exact no_literal_prefixes Q hp hE

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,14] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- The independent original roots0,76,152 need not have equal words. -/
theorem first228_no_prefix17414 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,14] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

'''
endpoints=['initial_mem','short_window_checked','no_exact_three','phase21_cover',
           'no_literal_prefixes','no_literal_twenty_three','no_original_twenty_three','first228_no_prefix17414']
for e in endpoints:
    endpoint_modules[NS+'.'+e]=MOD+'.Basic';basic+='#print axioms '+e+'\n'
files['Basic']=basic+'end '+NS+'\n'
for n,s in files.items():save(OUT/(n+'.lean'),s)
a={'schema':'p196-saved17414-candidate-certificate-v1','result_sha256':sha(ONCE/'result.json'),
   'journal_sha256':sha(ONCE/'transition_journal.jsonl'),'counts':r['counts'],
   'phases':assembly,'total_source_rows':1709,'kernel_checks':sum(len(x['chunks']) for x in assembly),
   'maximum_source_rows_per_check':24,'maximum_phase7_source_rows_per_check':8,
   'candidate_indices_from_saved_records_only':True,'Python_transition_evaluations':0,
   'kernel_choice_policy':'Select only among saved candidate indices, then run the unchanged indexed certificate and sound theorem. No trust is placed in the cache or selector.',
   'same_phase21_inclusion':{'own_rows':len(S[21]),'old_rows':len(old21),'module':'P196.N228RootPrefix174132.Basic','reused_edges':[21,22]},
   'append_association':'explicit left-parenthesized append and matching nested And'}
save(HERE/'assembly.json',json.dumps(a,indent=2,sort_keys=True)+'\n')
m={'schema':'p196-prepared-original-prefix-proof-v1','status':'PREPARED_NOT_COMPILED',
   'namespace':NS,'scope':'Every original First228 root0,76,152 independently excludes [17,4,14] with arbitrary finite tail, including the exact three-cell word. No width or equal-root premise.',
   'sources':[{'module':MOD+'.'+n,'path':str(OUT/(n+'.lean')),'sha256':sha(OUT/(n+'.lean')),'bytes':len(s.encode()),'imports':re.findall(r'^import (.*)$',s,re.M)} for n,s in files.items()],
   'endpoint_modules':endpoint_modules,'saved_result_sha256':sha(ONCE/'result.json'),
   'assembly_sha256':sha(HERE/'assembly.json'),'generator_sha256':sha(__file__),
   'discovery':{'new_four_cell_evaluations':400,'cached_row_lookups':1596,'old_three_cell_transition_evaluations':0,'original_queries':0},
   'source_generation_transition_evaluations':0,'Lean_launches':0,'P196_status':'UNRESOLVED'}
save(HERE/'prepared_manifest.json',json.dumps(m,indent=2,sort_keys=True)+'\n')
print(json.dumps({'directory':str(HERE),'manifest_sha256':sha(HERE/'prepared_manifest.json'),'source_count':len(files),
                  'kernel_checks':a['kernel_checks'],'audits':len(endpoint_modules),'result_sha256':m['saved_result_sha256']}))
