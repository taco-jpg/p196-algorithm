"""Compare saved literal sets and serialize conditional Lean membership covers.
This utility never evaluates an incoming formula, recurrence, edge, search,
feasibility classifier, Lean term, or compiler. Pending providers stay explicit.
"""
import collections, hashlib, json, re
from pathlib import Path

ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure/selected16_initial_provider')
EX=Path('/workspace/scratch/494839441414/frontier_selected16_early_graph_execution01')
FRESH=Path('/dev/shm/root_selected16_fresh_forest_source')
OUT=ROOT/'fresh_binding'; SRC=OUT/'source/P196/W20ScalarT240'
SRC.mkdir(parents=True,exist_ok=True)
BASE='P196.W20ScalarT240.'; STEM='Terminal22Selected16InitialFresh'
NS='W20ScalarT240.'+STEM; OLD='Terminal22Selected16InitialCoverage'
EAR='Terminal22Preimage171Earlier'; NEW='Terminal22Selected16Fresh'

def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def dump(p,v):p.write_text(json.dumps(v,indent=2)+'\n')
def row(q):return '['+','.join(map(str,q))+']'
def tree(qs):
 if not qs:return '.empty'
 m=len(qs)//2
 return '(.node '+tree(qs[:m])+' '+row(qs[m])+' '+tree(qs[m+1:])+')'
def chain(xs,op,empty):
 if not xs:return empty
 if len(xs)==1:return xs[0]
 return xs[0]+op+'('+chain(xs[1:],op,empty)+')'
def header(imports):
 return ''.join('import '+x+'\n' for x in dict.fromkeys(imports))+'\nnamespace '+NS+'\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen Terminal22Selected220IncomingCover\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
files=[];parts=[]
def emit(suffix,imports,body):
 module=BASE+STEM+suffix;path=SRC/(STEM+suffix+'.lean.txt')
 text=header(imports)+body+'end '+NS+'\n';path.write_text(text)
 files.append({'module':module,'path':str(path.relative_to(OUT)),'pin':pin(text),'imports':list(dict.fromkeys(imports)),
  'printed_declarations':[NS+'.'+x for x in re.findall(r'^#print axioms (\S+)',text,re.M)],'status':'SOURCE_ONLY_NOT_INVOKED'})
def theorem(name,typ,proof):return 'theorem '+name+' :\n    '+typ+' := by\n'+proof+'\n#print axioms '+name+'\n\n'

initial_index=read(ROOT/'generated/SOURCE_INDEX.json')
assert pin((ROOT/'generated/SOURCE_INDEX.json').read_bytes())['git_blob']=='dd5307db3e3fe33f508d53e6019b24d41f4d6557'
fresh_index=read(FRESH/'SOURCE_INDEX.json')
assert pin((FRESH/'SOURCE_INDEX.json').read_bytes())['git_blob']=='ffc90a47725287f7aa55881392c6af590395a8e9'
fr=next(x for x in fresh_index['records'] if x['module'].endswith('FreshForcedTrees22'))
ft=(FRESH/fr['path']).read_text();assert pin(ft)==fr['pin']
select=next(x for x in fresh_index['records'] if x['module'].endswith('FreshTrees'))
st=(FRESH/select['path']).read_text();assert pin(st)==select['pin']
fresh={}
for code in range(7):
 m=re.search(r'^def forced22_'+str(code)+r'Tree : PrefixTree :=\s*\n(.*?)(?=^def |^end )',ft,re.M|re.S)
 assert m is not None
 body=m.group(1);allowed=re.sub(r'\[\d+(?:,\d+)*\]|\s|\(|\)|\.node|\.empty','',body)
 assert not allowed,allowed[:100]
 qs=[tuple(map(int,x.split(','))) for x in re.findall(r'\[(\d+(?:,\d+)*)\]',body)]
 assert len(qs)==len(set(qs)) and all(len(q)==15 for q in qs)
 fresh[code]=set(qs)

cases={x['case']:x for x in read(ROOT/'generated/LITERAL_DATA.json')['cases']}
decisions=read(EX/'SELECTED_DECISIONS.json')
selections={x['selection_index']:{'case':x['saved_context']['same_context_id'],'code':x['remaining_forced_code_at22'],
 'preimage':x['saved_context']['preimage_id']} for x in decisions}
assert len(selections)==16
pending_two=collections.defaultdict(set);pending_third=collections.defaultdict(set);provenance=[]
for n,line in enumerate(open(EX/'EXTERNAL_OBLIGATIONS.jsonl'),1):
 x=json.loads(line)
 if x['origin']!='initial':continue
 code=selections[x['selection_index']]['code'];q=tuple(x['state']['prefix'])
 assert x['state']['phase']==22 and x['state']['remaining_forced_code']==code and len(q)==15
 label=x['label'];assert label in ['TWO_FORCED_NEGATIVE','THIRD_FORCED_NEGATIVE']
 (pending_two if label=='TWO_FORCED_NEGATIVE' else pending_third)[code].add(q[:14] if label=='TWO_FORCED_NEGATIVE' else q)
 provenance.append({'line':n,'selection':x['selection_index'],'code':code,'prefix':q,'label':label,
  'qualification':'Saved provider obligation only; no exclusion or acceptance inferred.'})
assert sum(map(len,pending_two.values()))==1234
assert sum(map(len,pending_third.values()))==1488

checks=[];count=0
for si,s in selections.items():
 i=s['case'];code=s['code'];rows=cases[i]['candidate_rows'];counts=collections.Counter()
 for q0 in rows:
  q=tuple(q0);ok=(q[:14] in pending_two[code]) or (q in fresh[code]) or (q in pending_third[code])
  assert ok,(si,code,q)
  labels=[]
  if q[:14] in pending_two[code]:labels.append('PENDING_TWO')
  if q in fresh[code]:labels.append('FRESH_LITERAL')
  if q in pending_third[code]:labels.append('PENDING_THIRD')
  counts['+'.join(labels)]+=1;count+=1
 checks.append({'selection':si,'case':i,'code':code,'all_candidate_rows_covered':True,'count':len(rows),'labels':dict(counts)})
assert count==78200

body='/-- These literal rows are unresolved formal providers. No negative\nlabel is used as a proof or promoted to an accepted original. -/\n'
for label,data in [('Two',pending_two),('Third',pending_third)]:
 for code in range(7):body+='def pending'+label+str(code)+' : PrefixTree :=\n  '+tree(sorted(data[code]))+'\n\n'
 body+='def pending'+label+'Tree : Nat → PrefixTree\n'+''.join('  | '+str(code)+' => pending'+label+str(code)+'\n' for code in range(7))+'  | _ => .empty\n\n'
body+='def candidateAccept (code : Nat) (q : List Nat) : Bool :=\n  contains (q.take 14) (pendingTwoTree code) ||\n    (contains q ('+NEW+'.forcedTree 22 code) || contains q (pendingThirdTree code))\n\n'
body+='def initialTwoForest (code : Nat) : Forest :=\n  .join '+EAR+'.twoTree22 (.leaf (pendingTwoTree code))\n\n'
body+='def initialThreeForest (residual : PrefixTree) (code : Nat) : Forest :=\n  .join (.leaf ('+NEW+'.forcedTree 22 code))\n    (.join (.leaf (pendingThirdTree code)) (.leaf residual))\n\n'
emit('Trees',[BASE+OLD+'Trees0',BASE+NEW+'Trees'],body)

body='''theorem lift_initial_membership (q : List Nat) (candidate residual : PrefixTree)
    (code : Nat)
    (hbase : q.take 13∈forestMembers Terminal22Preimage171Earlier.oneTree22 ∨
      q.take 14∈forestMembers Terminal22Preimage171Earlier.twoTree22 ∨
      q∈forestMembers (.join (.leaf candidate) (.leaf residual)))
    (hcover : ∀ r∈members candidate, candidateAccept code r=true) :
    q.take 13∈forestMembers Terminal22Preimage171Earlier.oneTree22 ∨
      q.take 14∈forestMembers (initialTwoForest code) ∨
      q∈forestMembers (initialThreeForest residual code) := by
  rcases hbase with hOne | hTwo | hThree
  · exact Or.inl hOne
  · right; left
    change q.take 14∈forestMembers Terminal22Preimage171Earlier.twoTree22 ++ members (pendingTwoTree code)
    exact List.mem_append.mpr (Or.inl hTwo)
  · change q∈members candidate ++ members residual at hThree
    rcases List.mem_append.mp hThree with hCandidate | hResidual
    · have cert := hcover q hCandidate
      cases hTwo : contains (q.take 14) (pendingTwoTree code) with
      | true =>
        right; left
        change q.take 14∈forestMembers Terminal22Preimage171Earlier.twoTree22 ++ members (pendingTwoTree code)
        exact List.mem_append.mpr (Or.inr (contains_mem _ _ hTwo))
      | false =>
        cases hFresh : contains q (Terminal22Selected16Fresh.forcedTree 22 code) with
        | true =>
          right; right
          change q∈members (Terminal22Selected16Fresh.forcedTree 22 code) ++
            (members (pendingThirdTree code) ++ members residual)
          exact List.mem_append.mpr (Or.inl (contains_mem _ _ hFresh))
        | false =>
          have hThird : contains q (pendingThirdTree code)=true := by
            simpa only [candidateAccept,hTwo,hFresh,Bool.false_or] using cert
          right; right
          change q∈members (Terminal22Selected16Fresh.forcedTree 22 code) ++
            (members (pendingThirdTree code) ++ members residual)
          exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (contains_mem _ _ hThird))))
    · right; right
      change q∈members (Terminal22Selected16Fresh.forcedTree 22 code) ++
        (members (pendingThirdTree code) ++ members residual)
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hResidual)))

#print axioms lift_initial_membership

'''
emit('Support',[BASE+STEM+'Trees'],body)

for i,c in cases.items():
 qs=c['candidate_rows'];chunks=[qs[j:j+64] for j in range(0,len(qs),64)];body=''
 names=[]
 for j,chunk in enumerate(chunks):
  name='candidateChunk_'+str(i)+'_'+str(j).zfill(3);names.append(name)
  body+='def '+name+' : List (List Nat) :=\n  ['+','.join(row(q) for q in chunk)+']\n\n'
 body+=theorem('candidate_chunks_'+str(i),OLD+'.candidateRows'+str(i)+'='+chain(names,'++','[]'),'  rfl\n')
 emit('Chunks'+str(i),[BASE+OLD+'Trees'+str(i)],body)
 for code in sorted({s['code'] for s in selections.values() if s['case']==i}):
  body='';proofnames=[]
  for j,chunk in enumerate(chunks):
   name='candidate_part_'+str(i)+'_'+str(code)+'_'+str(j).zfill(3);proofnames.append(name)
   typ='('+names[j]+'.all (candidateAccept '+str(code)+'))=true'
   body+=theorem(name,typ,'  decide +kernel\n')
   parts.append({'name':NS+'.'+name,'case':i,'code':code,'chunk':j,'row_count':len(chunk),'rows':chunk,'status':'NOT_EVALUATED'})
  name='candidate_cover_'+str(i)+'_'+str(code)
  prop=chain(['('+n+'.all (candidateAccept '+str(code)+'))=true' for n in names],' ∧ ','True')
  proof='  have combined : '+prop+' :=\n    '+chain(proofnames,', ','True.intro')+'\n'
  # A nested pair term has the same explicit right-associated shape as the proposition.
  def conj(ns):return ns[0] if len(ns)==1 else '⟨'+ns[0]+','+conj(ns[1:])+'⟩'
  proof='  have combined : '+prop+' :=\n    '+conj(proofnames)+'\n'
  proof+='  simpa only [candidate_chunks_'+str(i)+',List.all_append,Bool.and_eq_true] using combined\n'
  body+=theorem(name,'('+OLD+'.candidateRows'+str(i)+'.all (candidateAccept '+str(code)+'))=true',proof)
  mem='candidate_mem_'+str(i)+'_'+str(code)
  body+='theorem '+mem+' (q : List Nat) (hq : q∈members '+OLD+'.candidateTree'+str(i)+') :\n    candidateAccept '+str(code)+' q=true := by\n'
  body+='  exact List.all_eq_true.mp '+name+' q hq\n\n#print axioms '+mem+'\n\n'
  uni='universal_membership_'+str(i)+'_'+str(code)
  q='(partialRaw 21 (sourcePrefix ('+str(i)+':Fin 4)++[u.val,v.val,w.val]) eta.val)'
  typ='∀ u v w : Fin 19, ∀ eta : Fin 2,\n      (u.val+(v.val+(w.val+eta.val)/10)/10)/10=caseCarry ('+str(i)+':Fin 4) →\n      '+q+'.take 13∈forestMembers '+EAR+'.oneTree22 ∨\n      '+q+'.take 14∈forestMembers (initialTwoForest '+str(code)+') ∨\n      '+q+'∈forestMembers (initialThreeForest '+OLD+'.residualTree'+str(i)+' '+str(code)+')'
  proof='  intro u v w eta hlinked\n  exact lift_initial_membership _ '+OLD+'.candidateTree'+str(i)+' '+OLD+'.residualTree'+str(i)+' '+str(code)+'\n'
  proof+='    ('+OLD+'.incoming_membership_'+str(i)+' u v w eta hlinked) '+mem+'\n'
  body+=theorem(uni,typ,proof)
  actual='caps_initial_fresh_'+str(i)+'_'+str(code)
  body+='theorem '+actual+'\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n    (hcase : CaseFacts rows b ('+str(i)+':Fin 4)) :\n    (rows.getD (b+22) []).take 13∈forestMembers '+EAR+'.oneTree22 ∨\n      (rows.getD (b+22) []).take 14∈forestMembers (initialTwoForest '+str(code)+') ∨\n      (rows.getD (b+22) []).take 15∈forestMembers (initialThreeForest '+OLD+'.residualTree'+str(i)+' '+str(code)+') := by\n'
  body+='  exact Terminal22Selected220Early.caps_initial_triple_cover width rows hc b hb hw15\n    ('+str(i)+':Fin 4) hcase (forestMembers '+EAR+'.oneTree22)\n    (forestMembers (initialTwoForest '+str(code)+'))\n    (forestMembers (initialThreeForest '+OLD+'.residualTree'+str(i)+' '+str(code)+'))\n    '+uni+'\n\n#print axioms '+actual+'\n\n'
  emit('Case'+str(i)+'Code'+str(code),[BASE+STEM+'Support',BASE+STEM+'Chunks'+str(i),BASE+OLD+'Case'+str(i)],body)

emit('Finite',[x['module'] for x in files if re.search(r'Case\dCode\d$',x['module'])],
 '/-- This aggregate retains all residual rows and both pending provider\nforests. It asserts no exclusion or availability of those providers. -/\n')
counts={'sources':len(files),'closed_membership_parts':len(parts),'candidate_occurrences':count,
 'candidate_rows':sum(x['candidate_count'] for x in cases.values()),'residual_rows':sum(x['residual_count'] for x in cases.values()),
 'pending_two_code_prefix_pairs':sum(map(len,pending_two.values())),'pending_third_code_prefix_pairs':sum(map(len,pending_third.values())),
 'prints':sum(len(x['printed_declarations']) for x in files)}
assert counts['sources']==23 and counts['closed_membership_parts']==1232 and counts['residual_rows']==2740
dump(OUT/'PARTITIONS.json',{'schema':'p196-selected16-fresh-initial-membership-parts-v1','records':parts})
dump(OUT/'SAVED_LITERAL_BINDING.json',{'schema':'p196-selected16-fresh-initial-literal-binding-v1','checks':checks,
 'pending_two':{str(k):sorted(v) for k,v in pending_two.items()},'pending_third':{str(k):sorted(v) for k,v in pending_third.items()},
 'complete_original_provider_lineage':provenance,'qualification':'Literal membership only. Every saved negative provider remains an explicit proof obligation.'})
dump(OUT/'SOURCE_INDEX.json',{'schema':'p196-selected16-fresh-initial-source-index-v1','status':'SOURCE_ONLY_WITH_EXPLICIT_RESIDUAL_AND_PROVIDER_OBLIGATIONS',
 'namespace':NS,'generator':pin(Path(__file__).read_bytes()),'sources':files,'build_order':[x['module'] for x in files],'counts':counts,
 'initial_source_index':pin((ROOT/'generated/SOURCE_INDEX.json').read_bytes()),'fresh_source_index':pin((FRESH/'SOURCE_INDEX.json').read_bytes()),
 'exact_original_inputs':{n:pin((EX/n).read_bytes()) for n in ['RESULT.json','SELECTED_DECISIONS.json','INITIAL_CANDIDATES.jsonl','EXTERNAL_OBLIGATIONS.jsonl']},
 'literal_binding':pin((OUT/'SAVED_LITERAL_BINDING.json').read_bytes()),'partitions':pin((OUT/'PARTITIONS.json').read_bytes()),
 'actions':{'recurrence_evaluations':0,'image_enumerations':0,'feasibility_queries':0,'Lean_invocations':0}})
print(json.dumps(counts,indent=2))
