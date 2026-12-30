"""Static complete-source, literal-lineage and interface checks only.
The finite Lean terms are retained, not elaborated or evaluated.
"""
import gzip, hashlib, json, re, base64
from pathlib import Path
ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure/selected16_initial_provider')
OUT=ROOT/'generated'
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def dump(p,v):p.write_text(json.dumps(v,indent=2)+'\n')
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 if not b:raise ValueError(n)
idx=read(OUT/'SOURCE_INDEX.json');literal=read(OUT/'LITERAL_DATA.json');ds=[];texts={}
for r in idx['records']:
 t=(OUT/r['path']).read_text();texts[r['module']]=t
 ck('source_pin.'+r['module'],pin(t)==r['pin'])
 ck('imports.'+r['module'],re.findall(r'^import (\S+)',t,re.M)==r['imports'])
 ns=re.search(r'^namespace (\S+)',t,re.M).group(1)
 ck('namespace.'+r['module'],ns==idx['namespace'])
 ck('no_escape.'+r['module'],not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b',t))
 starts=list(re.finditer(r'^(def|theorem)\s+(\w+)\b',t,re.M))
 local=[]
 for j,m in enumerate(starts):
  end=starts[j+1].start() if j+1<len(starts) else len(t)
  stop=re.search(r'^(?:#print|end|/--)',t[m.start():end],re.M)
  if stop:end=m.start()+stop.start()
  full=t[m.start():end].rstrip();a=full.find(':=');ck('separator.'+m[2],a>=0)
  dtype=full[:a];sep=':=';body=full[a+2:]
  rec={'module':r['module'],'source_file':r['path'],'source_pin':r['pin'],'namespace':ns,'name':m[2],
       'qualified_name':ns+'.'+m[2],'kind':m[1],'full':full,'type':dtype,'separator':sep,'body':body,
       'start_byte':len(t[:m.start()].encode()),'end_byte':len(t[:m.start()+len(full)].encode()),
       'full_pin':pin(full),'type_pin':pin(dtype),'body_pin':pin(body)}
  ck('reconstruction.'+rec['name'],dtype+sep+body==full)
  local.append(rec);ds.append(rec)
 actual_prints=re.findall(r'^#print axioms (\S+)',t,re.M)
 ck('prints.'+r['module'],[ns+'.'+x for x in actual_prints]==r['printed_declarations'])
 ck('print_targets.'+r['module'],set(actual_prints)<={x['name'] for x in local})
by={r['name']:r for r in ds};ck('unique_names',len(by)==len(ds))
ck('source_count',len(idx['records'])==90)
ck('declaration_count',len(ds)==1570)
ck('print_count',sum(len(r['printed_declarations']) for r in idx['records'])==1541)

def tree_members(body):
 toks=re.findall(r'\.node|\.empty|\(|\)|\[[0-9,]*\]',body)
 ck('literal_token_coverage',''.join(toks)==re.sub(r'\s+','',body));at=0
 def parse():
  nonlocal at
  if toks[at]=='.empty':at+=1;return []
  ck('literal_node',toks[at:at+2]==['(','.node']);at+=2
  left=parse();q=json.loads(toks[at]);at+=1;right=parse();ck('literal_end',toks[at]==')');at+=1
  return left+[q]+right
 qs=parse();ck('literal_complete',at==len(toks));return qs
for c in literal['cases']:
 i=c['case'];tag=str(i)
 for prefix,key in [('candidate','candidate_rows'),('residual','residual_rows')]:
  qs=tree_members(by[prefix+'Tree'+tag]['body']);ck('exact_saved_rows.'+prefix+tag,qs==c[key])
  ck('strict_fixed_length_bst.'+prefix+tag,all(len(q)==15 for q in qs) and qs==sorted(qs) and len(qs)==len(set(map(tuple,qs))))
 ck('explicit_residual_join.'+tag,by['incomingForest'+tag]['body'].strip()=='.join (.leaf candidateTree'+tag+') (.leaf residualTree'+tag+')')
 for u in range(19):
  union=by['cover_'+tag+'_'+str(u).zfill(2)]
  ck('universal_v_w_eta.'+union['name'],'∀ v w : Fin 19, ∀ eta : Fin 2' in union['type'])
  ck('all_v_branches.'+union['name'],all(('using (cover_'+tag+'_'+str(u).zfill(2)+'_'+str(v).zfill(2)+' w eta)') in union['body'] for v in range(19)))
  for v in range(19):
   n='cover_'+tag+'_'+str(u).zfill(2)+'_'+str(v).zfill(2);r=by[n];tp=r['type']
   ck('remaining_w_eta_universal.'+n,'∀ w : Fin 19, ∀ eta : Fin 2' in tp)
   ck('same_linked_carry.'+n,'('+str(u)+'+('+str(v)+'+(w.val+eta.val)/10)/10)/10=caseCarry ('+tag+':Fin 4)' in tp)
   ck('same_source_prefix.'+n,'sourcePrefix ('+tag+':Fin 4)++['+str(u)+','+str(v)+',w.val]' in tp)
   ck('same_inlet.'+n,tp.count(' eta.val)')==3)
   ck('three_actual_projection_targets.'+n,'.take 13) Terminal22Preimage171Earlier.oneTree22' in tp and '.take 14) Terminal22Preimage171Earlier.twoTree22' in tp and 'incomingForest'+tag in tp)
   ck('closed_kernel_term_not_run.'+n,r['body'].strip()=='by\n  decide +kernel')
 cover=by['incoming_cover_'+tag]
 ck('all_u_branches.'+tag,all('using (cover_'+tag+'_'+str(u).zfill(2)+' v w eta)' in cover['body'] for u in range(19)))
 mem=by['incoming_membership_'+tag]
 ck('universal_membership.'+tag,'∀ u v w : Fin 19, ∀ eta : Fin 2' in mem['type'])
 ck('boolean_to_membership.'+tag,mem['body'].count('forest_contains_mem')==3)
 actual=by['caps_initial_cover_'+tag]
 ck('actual_scope.'+tag,all(s in actual['type'] for s in ['capsB width rows=true','b=0 ∨ b=80 ∨ b=160','15≤width','CaseFacts rows b ('+tag+':Fin 4)']))
 ck('reuse_actual_supplier.'+tag,'Terminal22Selected220Early.caps_initial_triple_cover width rows hc b hb hw15' in actual['body'])
 ck('actual_same_row.'+tag,actual['type'].count('(rows.getD (b+22) [])')==3)
 ck('no_unproved_membership_premise.'+tag,'hcover' not in actual['type'] and 'candidate' not in actual['type'])
for s,qs in literal['bound_shorter_rows'].items():
 r=by['coveredRows'+s];ck('bound_literal_rows.'+s,json.loads(r['body'].strip())==qs)
 ck('bound_membership_api.'+s,'List.all_eq_true.mp covered_rows_'+s+' q hq' in by['covered_rows_mem_'+s]['body'])
ck('residual_zero_only',literal['cases'][0]['residual_count']==0 and by['residual_zero_empty']['body'].strip()=='by\n  rfl')
ck('retained_residual_count',sum(c['residual_count'] for c in literal['cases'])==2740)
ck('retained_candidate_count',sum(c['candidate_count'] for c in literal['cases'])==19550)

dump(OUT/'DECLARATIONS.json',{'schema':'p196-selected16-initial-full-declarations-v1','source_index':pin((OUT/'SOURCE_INDEX.json').read_bytes()),'records':ds})
dump(OUT/'AUTHOR_COMPARISON.json',{'schema':'p196-selected16-initial-static-source-comparison-v1',
 'status':'STATIC_SOURCE_LITERAL_CHECKS_PASS_FINITE_KERNEL_OBLIGATIONS_UNINVOKED','checks':checks,
 'counts':{'checks':len(checks),'sources':len(idx['records']),'declarations':len(ds),'prints':1541,'fixed_source_pairs':1444},
 'remaining':['1444 closed finite kernel terms have not been elaborated or evaluated.','2740 residual incoming rows are not excluded.',
              'Unbound shorter memo stops require additional exact formal providers.'],
 'actions':{'model_evaluations':0,'query_calls':0,'incoming_enumerations':0,'Lean_invocations':0}})

logical=[ROOT/'SHORTER_PROVIDER_COMPARISON.jsonl',ROOT/'OMITTED_LITERAL_COMPARISON.jsonl',ROOT/'SOURCE_LITERAL_IDENTITY.json',
 ROOT/'UNBOUND_SHORTER_STATES.json',ROOT/'UNBOUND_OMITTED_TRIPLES.json',OUT/'LITERAL_DATA.json',OUT/'DECLARATIONS.json',OUT/'AUTHOR_COMPARISON.json']
trans=[]
for path in logical:
 raw=path.read_bytes();encoded=base64.b64encode(gzip.compress(raw,compresslevel=9,mtime=0)).decode();name=path.name.replace('.','_')
 dest=OUT/'transport'/name;dest.mkdir(parents=True,exist_ok=True);parts=[]
 for j,start in enumerate(range(0,len(encoded),300000)):
  text=encoded[start:start+300000]+'\n';part=dest/('PART_'+str(j).zfill(3)+'.gz.b64.txt');part.write_text(text)
  parts.append({'path':str(part.relative_to(OUT)),'pin':pin(text),'characters_without_newline':len(text)-1})
 d={'schema':'p196-lossless-text-transport-v1','logical_name':path.name,'raw':pin(raw),'codec':'ordered base64 concatenation after one trailing newline removal, then gzip',
    'gzip':pin(gzip.compress(raw,compresslevel=9,mtime=0)),'parts':parts}
 tp=dest/'TRANSPORT.json';dump(tp,d);trans.append({'logical_name':path.name,'raw':pin(raw),'transport':pin(tp.read_bytes()),'path':str(tp.relative_to(OUT))})
dump(OUT/'TRANSPORT_INDEX.json',{'schema':'p196-selected16-initial-logical-transport-index-v1','files':trans})
print(json.dumps({'checks':len(checks),'sources':len(idx['records']),'declarations':len(ds),'prints':1541,
 'source_index':pin((OUT/'SOURCE_INDEX.json').read_bytes()),'declarations':pin((OUT/'DECLARATIONS.json').read_bytes()),
 'comparison':pin((OUT/'AUTHOR_COMPARISON.json').read_bytes()),'transport_index':pin((OUT/'TRANSPORT_INDEX.json').read_bytes())},indent=2))
