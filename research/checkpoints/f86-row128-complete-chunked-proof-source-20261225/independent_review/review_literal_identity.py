import pathlib,json,re,zipfile,hashlib
P=pathlib.Path('/workspace/scratch/f86b97150128/row128_proof_source_0001/packet');D=pathlib.Path('/home/agent/f86_row128_independent_source_review_0001');D.mkdir(exist_ok=True)
manifest=json.loads((P/'source_manifest.json').read_text());files=[]
for rel,r in manifest['files'].items():
 b=(P/rel).read_bytes();assert len(b)==r['bytes'] and hashlib.sha256(b).hexdigest()==r['sha256'],rel
 files.append({'path':rel,**r,'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
base=P/'sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2';text=(base/'Row128/ReadData.lean.txt').read_text()
defs=re.findall(r'def (\w+) : ReadTree SparseEntry (\d+) :=\s*(.*?)(?=\n\ndef |\nend )',text,re.S);nodes={};children={};sizes={}
for name,n,body in defs:
 n=int(n);body=body.strip();sizes[name]=n
 if body.startswith('.leaf'):
  m=re.fullmatch(r'\.leaf #\[(.*)\]',body,re.S);assert m,name
  pairs=[tuple(map(int,x)) for x in re.findall(r'⟨(\d+),(\d+)⟩',m.group(1))]
  assert not re.sub(r'⟨\d+,\d+⟩','',m.group(1)).strip(' \t\r\n,'),name
  assert len(pairs)==n and n<=32,name;nodes[name]=pairs;children[name]=[]
 else:
  m=re.fullmatch(r'ReadTree.join \(m:=(\d+)\) \(n:=(\d+)\) (\w+) (\w+)',body)
  if m:
   a,b,x,y=m.groups();assert int(a)==sizes[x] and int(b)==sizes[y] and n==int(a)+int(b),name
   nodes[name]=nodes[x]+nodes[y];children[name]=[x,y]
  else:
   assert re.fullmatch(r'\w+',body) and body in nodes,name;nodes[name]=nodes[body];children[name]=[body]
 assert len(nodes[name])==n,name
archive=pathlib.Path('/workspace/scratch/f86b97150128/full684_original_sources_recovery_0001/P196_Full684_Emitted_Lean_Sources_UNCOMPILED_2026-12-24.zip')
assert archive.stat().st_size==25201353 and hashlib.sha256(archive.read_bytes()).hexdigest()=='38e33ebad9767113859d0610a0c543baa3c4f704385b53bac3b557bb9115c58a'
member='cut2/emitted/sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/Phase128.lean.txt';old=zipfile.ZipFile(archive).read(member);assert old==(P/'prior/Phase128.original.lean.txt').read_bytes()
pairs=[tuple(map(int,t)) for t in re.findall(r'⟨\s*(\d+)\s*,\s*(\d+)\s*⟩',old.decode())];assert len(pairs)==2123 and nodes['sourceTree']==pairs
leaves=sorted(k for k in nodes if k.startswith('leaf_'));assert leaves==[f'leaf_{i:03d}' for i in range(67)] and [sizes[x] for x in leaves]==[32]*66+[11]
assert sum((nodes[x] for x in leaves),[])==pairs
assert [len(nodes[f'chunk_{i:03d}']) for i in range(9)]==[256]*8+[75]
assert sum((nodes[f'chunk_{i:03d}'] for i in range(9)),[])==pairs
facts={'status':'PASS_READ_ONLY_LITERAL_AND_TREE_IDENTITY','files':files,'manifest_rows':len(files),'ordered_pairs_exact':2123,'leaf_count':67,'leaf_sizes':[sizes[x] for x in leaves],'children':children,'sizes':sizes,'chunk_entries':[256]*8+[75],'original_source':{'member':member,'bytes':len(old),'sha256':hashlib.sha256(old).hexdigest()},'native_or_Lean_execution':False,'predicate_evaluation':False}
p=D/'LITERAL_FACTS.json';p.write_text(json.dumps(facts,indent=2,sort_keys=True)+'\n');print(json.dumps({'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size,'manifest_rows':len(files),'ordered_pairs_exact':2123,'read_leaves':67,'tree_joins':len([k for k in children if k.startswith('node_')])}))
