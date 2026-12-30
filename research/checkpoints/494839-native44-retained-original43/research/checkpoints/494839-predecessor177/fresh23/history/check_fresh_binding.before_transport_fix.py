"""Static source, full API and literal checks only; no Lean or model action."""
import base64,gzip,hashlib,json,re
from pathlib import Path
ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure/selected16_initial_provider')
OUT=ROOT/'fresh_binding';FRESH=Path('/dev/shm/root_selected16_fresh_forest_source')
def pin(x):
 if isinstance(x,str):x=x.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def dump(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:raise ValueError(n)
def declarations(t,module,path):
 starts=list(re.finditer(r'^(?:(private) )?(theorem|lemma|def|abbrev) (\w+)\b',t,re.M));out=[]
 ns=re.search(r'^namespace (\S+)',t,re.M)[1]
 for j,m in enumerate(starts):
  end=starts[j+1].start() if j+1<len(starts) else len(t);tail=t[m.start():end]
  stop=re.search(r'^(?:/--|/-!|#print axioms |end )',tail,re.M)
  if stop:tail=tail[:stop.start()]
  full=tail.rstrip()+'\n';kind=m[2]
  if kind in ['def','abbrev'] and '\n  |' in full:a=full.index('\n  |');sep='\n'
  elif kind in ['theorem','lemma']:a=full.index(':= by\n');sep=':='
  else:a=full.index(':=');sep=':='
  typ=full[:a];body=full[a+len(sep):]
  ck('split.'+module+'.'+m[3],typ+sep+body==full)
  ck('interval.'+module+'.'+m[3],t[m.start():m.start()+len(full)]==full)
  out.append({'name':m[3],'kind':kind,'private':bool(m[1]),'module':module,'namespace':ns,'qualified_name':ns+'.'+m[3],
   'source_file':path,'source':pin(t),'start_byte':len(t[:m.start()].encode()),'end_byte':len(t[:m.start()+len(full)].encode()),
   'full':full,'type':typ,'separator':sep,'body':body,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)})
 return out
idx=read(OUT/'SOURCE_INDEX.json');ds=[]
for r in idx['sources']:
 t=(OUT/r['path']).read_text();local=declarations(t,r['module'],r['path']);ds+=local
 ck('pin.'+r['module'],pin(t)==r['pin'])
 ck('imports.'+r['module'],re.findall(r'^import (\S+)',t,re.M)==r['imports'])
 ps=re.findall(r'^#print axioms (\S+)',t,re.M)
 ck('prints.'+r['module'],[idx['namespace']+'.'+n for n in ps]==r['printed_declarations'])
 ck('print_targets.'+r['module'],set(ps)<={d['name'] for d in local})
 ck('no_escape.'+r['module'],not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b',t))
by={d['name']:d for d in ds};ck('unique_names',len(by)==len(ds));ck('sources',len(idx['sources'])==23)
parts=read(OUT/'PARTITIONS.json')['records'];literal=read(ROOT/'generated/LITERAL_DATA.json')
for p in parts:
 d=by[p['name'].split('.')[-1]];cn='candidateChunk_'+str(p['case'])+'_'+str(p['chunk']).zfill(3)
 ck('literal_rows.'+p['name'],json.loads(by[cn]['body'])==p['rows'])
 ck('predicate.'+p['name'],d['type'].endswith('('+cn+'.all (candidateAccept '+str(p['code'])+'))=true '))
 ck('kernel_source_only.'+p['name'],d['body'].strip()=='by\n  decide +kernel')
for c in literal['cases']:
 i=c['case'];cs=sorted([d for d in ds if d['name'].startswith('candidateChunk_'+str(i)+'_')],key=lambda d:d['name'])
 ck('exact_complete_candidates.'+str(i),sum((json.loads(d['body']) for d in cs),[])==c['candidate_rows'])
 for code in sorted({p['code'] for p in parts if p['case']==i}):
  tag=str(i)+'_'+str(code);u=by['universal_membership_'+tag];a=by['caps_initial_fresh_'+tag]
  ck('same_linked_carry.'+tag,'(u.val+(v.val+(w.val+eta.val)/10)/10)/10=caseCarry ('+str(i)+':Fin 4)' in u['type'])
  ck('all_actual_inputs.'+tag,'∀ u v w : Fin 19, ∀ eta : Fin 2' in u['type'])
  ck('unchanged_incoming_supplier.'+tag,'Terminal22Selected16InitialCoverage.incoming_membership_'+str(i)+' u v w eta hlinked' in u['body'])
  ck('retained_residual.'+tag,('initialThreeForest Terminal22Selected16InitialCoverage.residualTree'+str(i)+' '+str(code)+')') in a['type'])
  ck('same_actual_row.'+tag,a['type'].count('(rows.getD (b+22) [])')==3)
  ck('same_actual_scope.'+tag,all(s in a['type'] for s in ['capsB width rows=true','b=0 ∨ b=80 ∨ b=160','15≤width','CaseFacts rows b ('+str(i)+':Fin 4)']))
  ck('actual_supplier.'+tag,'Terminal22Selected220Early.caps_initial_triple_cover width rows hc b hb hw15' in a['body'])
  ck('explicit_association.'+tag,'List.all_append,Bool.and_eq_true' in by['candidate_cover_'+tag]['body'])
ck('parts',len(parts)==1232);ck('prints',sum(len(r['printed_declarations']) for r in idx['sources'])==1301)
dump(OUT/'DECLARATIONS.json',{'schema':'p196-selected16-fresh-initial-full-api-v1','source_index':pin((OUT/'SOURCE_INDEX.json').read_bytes()),'records':ds})
dump(OUT/'AUTHOR_COMPARISON.json',{'schema':'p196-selected16-fresh-initial-static-checks-v1','status':'PASS_SOURCE_ONLY',
 'counts':dict(idx['counts'],declarations=len(ds),checks=len(checks)),'checks':checks,
 'remaining':['All finite terms remain uninvoked.','2740 omitted rows remain residuals.','1234 pending two/code and1488 pending third/code rows require formal providers.'],
 'actions':{'Lean_invocations':0,'recurrence_evaluations':0,'incoming_enumerations':0,'queries':0}})
trans=[]
for path in [OUT/n for n in ['DECLARATIONS.json','PARTITIONS.json','SAVED_LITERAL_BINDING.json','AUTHOR_COMPARISON.json']]:
 raw=path.read_bytes();gz=gzip.compress(raw,9,mtime=0);encoded=base64.b64encode(gz).decode();dest=OUT/'transport'/path.stem;dest.mkdir(parents=True,exist_ok=True);pieces=[]
 for j,start in enumerate(range(0,len(encoded),300000)):
  p=dest/('PART_'+str(j).zfill(3)+'.gz.b64.txt');t=encoded[start:start+300000]+'\n';p.write_text(t)
  pieces.append({'path':str(p.relative_to(OUT)),'pin':pin(t),'characters_without_newline':len(t)-1})
 assert gzip.decompress(base64.b64decode(''.join((OUT[p['path']]).read_text()[:-1] for p in pieces)))==raw
 desc={'schema':'p196-lossless-text-transport-v1','logical_name':path.name,'raw':pin(raw),'gzip':pin(gz),
 'codec':'concatenate ordered parts after removing one final newline; base64 decode; bounded gzip decode','parts':pieces}
 p=dest/'TRANSPORT.json';dump(p,desc);trans.append({'logical_name':path.name,'raw':pin(raw),'transport':pin(p.read_bytes()),'path':str(p.relative_to(OUT))})
dump(OUT/'TRANSPORT_INDEX.json',{'schema':'p196-selected16-fresh-initial-transports-v1','files':trans})
print(json.dumps({'counts':dict(idx['counts'],declarations=len(ds),checks=len(checks)),
 'source_index':pin((OUT/'SOURCE_INDEX.json').read_bytes()),'transport_index':pin((OUT/'TRANSPORT_INDEX.json').read_bytes())},indent=2))
