"""Package source and existing diagnostic data; no query or transition rerun."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
out=root.parent/'p196_thirteenth_original_prefix_pending_v1';out.mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def write(n,s):
 p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def dump(n,x):write(n,json.dumps(x,indent=2,sort_keys=True)+'\n')
def copy(n,p):
 b=p.read_bytes();q=out/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return {'path':n,'bytes':len(b),'sha256':sha(b)}
modules=[]
for name in ['BDeltaOneThirteenthProfiles','BDeltaOneThirteenthClock','BThirteenthPrefixDefs']:
 p=root/(name+'.lean.txt');s=p.read_text();ns=re.search(r'^namespace (\S+)',s,re.M).group(1)
 module='P196Research13.'+name
 opens='\n'.join(re.findall(r'^open .+',s,re.M)).replace(
  'open BDeltaOneThirteenthProfiles','open P196Research13.BDeltaOneThirteenthProfiles')
 audit=f'import {module}\n\n{opens}\nopen {ns}\nset_option autoImplicit false\nset_option Elab.async false\n\n'
 endpoints=[]
 for m in re.finditer(r'^theorem (\w+)([\s\S]*?)\s*:= by',s,re.M):
  statement=m.group(2);dep=0;stop=None
  for i,c in enumerate(statement):
   if c=='(':dep+=1
   if c==')':dep-=1
   if c==':' and dep==0:stop=i;break
  assert stop is not None
  header=statement[:stop];args=[];i=0
  while i<len(header):
   if header[i]!='(':i+=1;continue
   start=i;dep=1;i+=1
   while dep:
    if header[i]=='(':dep+=1
    if header[i]==')':dep-=1
    i+=1
   args.extend(header[start+1:i-1].split(':',1)[0].split())
  endpoint=ns+'.'+m.group(1);endpoints.append(endpoint)
  audit+='example'+statement+' :=\n  '+endpoint+(' '+' '.join(args) if args else '')+'\n\n'
 audit+='\n'.join('#print axioms '+n for n in endpoints)+'\n'
 source=copy('sources/P196Research13/'+name+'.lean.txt',p)
 an='audits/'+name+'.ImportAudit.lean.txt';write(an,audit)
 assert audit.count('example')==len(endpoints)
 assert not re.search(r'\b(sorry|admit|native_decide)\b|^axiom\s',s+'\n'+audit,re.M)
 modules.append({'module':module,'source':source,'imports':re.findall(r'^import (\S+)',s,re.M),'audit':an,'endpoints':endpoints,'status':'NATIVE_PENDING'})
assert [len(x['endpoints']) for x in modules]==[4,1,2]
original=['fixed_thirteenth_growth_queries.py','queries.json','query_receipt.json','queries.stderr.txt','explore_thirteenth_prefix_four.py','four_column_actual_stdout.json','four_column_actual_stderr.txt','thirteen_prefix_diagnostic/layers.json','thirteen_prefix_diagnostic/edges.json','thirteen_prefix_diagnostic/report.json']
preserved=[copy('original_diagnostics/'+n,root/n) for n in original]
for n in ['extract_thirteenth_control.py','thirteenth_control_extraction_receipt.json','prepare_thirteenth_packet.py']:copy('preparation/'+n,root/n)
dump('ENDPOINTS.json',{'new_modules':3,'new_endpoints':7,'module_order':modules,'native_processes':0})
dump('review/source_api_review.json',{
 'status':'AUTHOR_SOURCE_API_REVIEW_COMPLETE_NATIVE_PENDING','source_hashes':[m['source']['sha256'] for m in modules],
 'classification':'Complete original inverse gives singleton [5,14,2/3/7/8]. Original symmetry and accepted bounded carry transition at index0 force carry0. All four oldW3 lookups survive.',
 'actual_binding':'previous_columns applies to supplied e12 at t-12. Same e13 is retained in the canonical statement, all prefix arguments, carry, width and full successor-column join.',
 'time_width':'t>=113 gives t-13>=100; 2m+5>=3; carry0 and nextWidth give K=2m+5. No m premise or pending TwelfthClock import is needed.',
 'physical_control':'Saved parent path only: inputs[5,14,3,13], outputs[11,11,0,0], indices[0,0,1,4,0]. Lean PhysicalStep uses original initial states and their leading-positivity conditions.',
 'counts':'Closed pending Lean statement for layer counts[1,8,16,32,136] and saved endpoint.',
 'api':[{'module':'P196Research13.BDeltaOneTenthProfiles','source_sha256':'27f9c5c49452756942a8f4db91388e9a55dafabf2a309604894df0efdf9b65b3'},{'path':'lean/P196/Direct196Overflow/ZeroGapASecondActual.lean','commit':'b22aec9e3fb24a372f956535e3ce1804ea1648ae','git_blob':'0627fd8413ed702cf77112898a4be969d1be6e7b','name':'Direct196Overflow.ZeroGapASecondActual.previous_columns'},{'module':'DeltaOneTripleOverflowDefs','source_sha256':'82c4e5777bb54f19e6ca0d01aa29ed2ed60bca2e87447cb921686602f0623d2a'}],
 'native_processes':0,'original_queries_rerun':False,'physical_transitions_recomputed':0,
 'limitations':'No prefix exclusion, full canonical control, centre closure or original196 realization is claimed by the finite-control module.'})
dump('review/original_diagnostic_preservation.json',{'status':'EXACT_EXISTING_BYTES_COPIED','files':preserved,'native_processes':0,'queries_rerun':False,'physical_transitions_rerun':False})
write('README.md','''# Thirteenth original predecessor: pending source checkpoint

Four recorded original inverse queries force the predecessor of a twelfth-growth prefix to be nongrowing, with prefix [5,14,2], [5,14,3], [5,14,7] or [5,14,8].

The actual consumer retains the supplied canonical row at t-12, width2m+5. For t>=113 it returns its original predecessor at t-13, same width, carry0, one of those prefixes, and the full nextColumns join to that same row. It does not import the pending twelfth-clock theorem.

The saved thirteen-clock four-column diagnostic survives. Its Lean version records a fixed original PhysicalStep control [5,14,3,13] -> [11,11,0,0], exact finite layer counts, and a surviving endpoint. It establishes no prefix impossibility or full-word existence.

All three modules and seven endpoints are pending strict compile, official same-object replay, and separate imported type/axiom audits. Complete-type audit harnesses are included. All Lean files are .lean.txt outside the verified build. Original scripts/results are preserved byte-identically; only an existing parent path was extracted. No query, graph transition, native process, workflow or ref was rerun or changed.
''')
files=[]
for p in sorted(out.rglob('*')):
 if p.is_file() and p.name!='MANIFEST.json':
  b=p.read_bytes();files.append({'path':str(p.relative_to(out)),'bytes':len(b),'sha256':sha(b),'git_blob_sha':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
dump('MANIFEST.json',{'status':'SOURCE_ONLY_NATIVE_PENDING','new_modules':3,'new_endpoints':7,'files':files})
print(json.dumps({'packet':str(out),'files':len(files)+1,'sources':[m['source'] for m in modules],'manifest_sha256':sha((out/'MANIFEST.json').read_bytes()),'native_processes':0}))
