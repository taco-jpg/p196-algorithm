from pathlib import Path
import base64,gzip,hashlib,json,re

ROOT=Path('/workspace/scratch/494839441414/semantic_terminal79_finite_preparation')
G=ROOT/'generated_attempt01'
P=ROOT.parent/'semantic_terminal79_preparation'
def pin_bytes(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def pin(p):return pin_bytes(Path(p).read_bytes())
def load(p):return json.loads(Path(p).read_text())
def write(name,obj,pretty=True):
 p=G/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,ensure_ascii=False,indent=2 if pretty else None)+'\n');return {'path':name,**pin(p)}
def ref(name):return {'path':name,**pin(G/name)}

index=load(G/'SOURCE_INDEX.json');decls=load(G/'DECLARATIONS.json');prior=load(P/'IMPORTS_AND_QUALIFICATIONS.json');api=load(P/'COMPLETE_API.json')
checks=[]
def check(label,actual,expected):
 assert actual==expected,label
 checks.append({'name':label,'actual':actual,'expected':expected,'pass':True})

sources={}
for f in index['files']:
 b=(G/f['path']).read_bytes();s=b.decode();sources[f['module']]=b
 check('full source pin '+f['module'],pin_bytes(b),{k:f[k] for k in ['git_blob','bytes','sha256']})
 check('physical imports '+f['module'],re.findall(r'^import (\S+)',s,re.M),f['imports'])
 check('shared actual namespace '+f['module'],re.findall(r'^namespace (\S+)',s,re.M),[index['namespace']])
 raw=re.findall(r'^#print axioms (.+)',s,re.M)
 check('full print names '+f['module'],[index['namespace']+'.'+x for x in raw],f['printed_declarations'])
 check('source print commands '+f['module'],['#print axioms '+x for x in raw],f['print_commands'])
 check('no proof escape '+f['module'],bool(re.search(r'\b(?:sorry|admit|unsafe|native_decide)\b|^axiom\s',s,re.M)),False)
 check('source remains pending '+f['module'],f['prior_status'],'NOT_INVOKED')
for d in decls['records']:
 b=sources[d['module']];full=b[d['start_byte']:d['end_byte']].decode()
 check('full interval '+d['qualified_name'],full,d['full'])
 check('complete type/body join '+d['qualified_name'],d['type']+d['delimiter']+d['body'],d['full'])
 for field in ['type','body','full']:check(field+' pin '+d['qualified_name'],pin_bytes(d[field].encode()),d[field+'_pin'])
 check('declaration namespace '+d['name'],d['qualified_name'],index['namespace']+'.'+d['name'])

imports=dict(prior['imports'])
for f in index['files']:
 assert f['module'] not in imports
 imports[f['module']]=f['imports']
seen=set();visiting=set()
def visit(m):
 if m in seen:return
 assert m not in visiting,('cycle',m)
 assert m in imports,('missing project source',m)
 visiting.add(m)
 for n in imports[m]:
  if n.startswith('P196.'):visit(n)
 visiting.remove(m);seen.add(m)
visit('P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual')
check('all184 modules reachable',len(seen),184)
check('no extra unused graph node',len(imports),184)
check('complete declaration count',decls['count'],1659)
check('all declared records',len(decls['records']),1659)
check('exact new sources',len(index['files']),126)
check('exact new prints',sum(len(f['printed_declarations']) for f in index['files']),1020)

write('AUTHOR_SOURCE_COMPARISON.json',{'schema':'p196-terminal79-author-source-metadata-comparison-v1','status':'STATIC_SOURCE_METADATA_ONLY',
 'checks':checks,'check_count':len(checks),'source_files':126,'declarations':1659,'prints':1020,'query_invocations':0,'Lean_invocations':0},False)
write('CALLED_API.json',{'schema':'p196-terminal79-finite-actual-complete-called-api-v1','source_authority':{'git_blob':pin(P/'COMPLETE_API.json')['git_blob'],**pin(P/'COMPLETE_API.json')},
 'own_conditional_dependencies':api['own'],'existing_called_dependencies':api['called'],'source_files':api['source_files'],
 'macro_scope':api['macro_scope'],'type_split_qualification':api['type_split_qualification'],
 'qualification':'All full existing declaration intervals are inherited from the already reviewed exact preparation API. Generated finite proofs and their actual wrappers have not been compiled.'})
write('COMPLETE_IMPORT_GRAPH.json',{'schema':'p196-terminal79-complete-source-import-projection-v1','status':'SOURCE_ONLY_NO_NATIVE_SCOPE_FREEZE',
 'root_module':'P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual','nodes':184,'imports':imports,'external':prior['external'],
 'prior_graph':pin(P/'IMPORTS_AND_QUALIFICATIONS.json'),'exact55_original_records':prior['original_records'],
 'prior_conditional_subjects':prior['subjects'],'LateForward_source':prior['lateforward'],'LateForward_original_history':prior['lateforward_history'],
 'new126_sources':index['files'],'new_source_order':index['build_order'],'shared_namespace':index['namespace'],
 'pending_new_conditional_and_generated_sources':128,'new_source_prints':1020,'prior_conditional_prints':5,
 'qualification':'Native103 original invocation/outcome remains UNKNOWN. Native65 was separately activated; no individual source outcome is inferred here. The graph is an exact source projection only, not a restoration or native cohort activation.'})
write('GENERATOR_BOUNDARY.json',{'schema':'p196-terminal79-source-generator-boundary-v1','status':'TEXT_GENERATION_COMPLETED_NO_QUERY_REPLAY',
 'generator':pin(ROOT/'generate_terminal79_certificate.js'),'materializer':pin(ROOT/'materialize_saved_result.cjs'),
 'section_assembly':pin(ROOT/'SECTION_ASSEMBLY.json'),'original_provenance':index['provenance'],
 'source_index':ref('SOURCE_INDEX.json'),'fixed_chunk_rows':32,'fixed_parts_per_group':8,'fixed_coverage_cells':361,'finite_z_values_per_cell':19,
 'proof_contracts':['14 complete dead-state treeStepClaim certificates','members(deadTree79)=[]','all6859 initial prefixes covered by dead65 or live65','same actual-row conditional consumer'],
 'source_status':'NOT_INVOKED','generator_calls':1,'new_query_calls':0,'Lean_invocations':0})

transports=[]
for name in ['DEAD_OBLIGATIONS.json','DECLARATIONS.json','PHASE_ROWS.json','PARTITIONS.json','SAVED_RECORD_COMPARISON.json','AUTHOR_SOURCE_COMPARISON.json']:
 b=(G/name).read_bytes();compressed=gzip.compress(b,compresslevel=9,mtime=0)
 assert gzip.decompress(compressed)==b
 encoded=base64.b64encode(compressed).decode('ascii')+'\n';stem=name.replace('.json','');parts=[]
 for i,start in enumerate(range(0,len(encoded),500000)):
  partname='transport/'+stem+'.part'+str(i+1).zfill(3)+'.b64.txt';part=encoded[start:start+500000]
  p=G/partname;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(part)
  parts.append({'path':partname,**pin(p)})
 assembled=''.join((G/p['path']).read_text() for p in parts)
 assert gzip.decompress(base64.b64decode(assembled))==b
 t={'schema':'p196-lossless-gzip-base64-transport-v1','logical_path':name,'original':pin_bytes(b),'gzip':pin_bytes(compressed),
  'encoding':'concatenate ordered UTF-8 parts, base64-decode, gzip-decompress','parts':parts,'full_original_roundtrip_verified':True,
  'qualification':'Lossless storage of existing text bytes only; no transition, finite decision, query, or Lean invocation.'}
 tr=write('transport/'+stem+'.TRANSPORT.json',t);transports.append({'logical_path':name,'original':t['original'],'transport':tr})
write('TRANSPORT_INDEX.json',{'schema':'p196-terminal79-complete-large-metadata-transport-index-v1','records':transports,'count':len(transports),
 'logical_original_bytes':sum(x['original']['bytes'] for x in transports),'qualification':'The original raw JSON files remain complete locally. The indexed ordered parts preserve every byte remotely without claiming an uncreated raw Git blob.'})
print(json.dumps({'checks':len(checks),'nodes':184,'sources':126,'declarations':1659,'transports':len(transports),
 'transport_files':len(list((G/'transport').glob('*'))),'transport_index':pin(G/'TRANSPORT_INDEX.json'),'comparison':pin(G/'AUTHOR_SOURCE_COMPARISON.json')}))
