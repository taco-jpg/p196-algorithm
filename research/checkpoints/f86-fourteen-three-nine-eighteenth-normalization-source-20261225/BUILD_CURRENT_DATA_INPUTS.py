#!/usr/bin/env python3
"""Build current author copy records and a bounded text-only reproduction recipe."""
import hashlib,json,pathlib,re,sys
P=pathlib.Path(sys.argv[1]).resolve()
S='OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport.lean.txt'
DS='OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt'
NAMES={'future_prefix_zero','future_zero_pair','future_sixteenth_nine','incoming_nine_bound'}
def fp(value):
 b=value.encode() if isinstance(value,str) else value
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(name,value):
 (P/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def decls(s):
 matches=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)',s));out={}
 for i,m in enumerate(matches):
  end=matches[i+1].start() if i+1<len(matches) else len(s)
  body=s[m.start():end].rstrip('\n')
  out[m.group(1)]={'start':len(s[:m.start()].encode()),'end':len(s[:m.start()].encode())+len(body.encode()),'text':body}
 return out
s=(P/S).read_text();sd=decls(s)
old=(P/'provider_seventeenth/prior/FailedSource.lean.txt').read_text();od=decls(old)
new=(P/'provider_seventeenth'/DS).read_text();nd=decls(new)
historical=json.loads((P/'original/EXACT_COPIES.json').read_text())
rows=[]
for h in historical['copies']:
 name=h['name'];a=sd[name];b=(nd if name in NAMES else od)[name]
 assert a['text']==b['text'],name
 rows.append({'name':name,'current_start_utf8':a['start'],'current_end_utf8':a['end'],
              'identity':fp(a['text']),'uses_repaired_provider':name in NAMES,
              'provider_file':'provider_seventeenth/'+(DS if name in NAMES else 'prior/FailedSource.lean.txt'),
              'provider_start_utf8':b['start'],'provider_end_utf8':b['end'],
              'qualification':'Private proof text copied into the current module; no public API or native admission is inferred.'})
write('CURRENT_COPY_BINDINGS.json',{'schema':1,'source':fp(s),'historical_original_copy_record':'original/EXACT_COPIES.json',
                                 'original_copies':30,'unchanged_original_copies':26,'repaired_private_bodies':4,'rows':rows,
                                 'fifth_operation':'future_eighteenth_filter is a local Eighteenth helper, not one of the30 copied declarations; see REPAIR_OPERATIONS.json.'})
excluded={'AUTHOR_DATA_INPUTS.json','AUTHOR_DATA_CHECKS.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json'}
data=[]
for f in sorted(P.rglob('*')):
 if not f.is_file():continue
 name=f.relative_to(P).as_posix()
 if name in excluded or '__pycache__' in f.parts:continue
 if f.name=='TRANSFER_PRIVATE.json':raise ValueError('private transfer path excluded')
 data.append({'file':name,**fp(f.read_bytes())})
write('AUTHOR_DATA_INPUTS.json',{'schema':1,'status':'AUTHOR_DATA_INPUT_RECIPE_NOT_INDEPENDENT_REVIEW',
                              'entrypoint':'python3 AUTHOR_DATA_CHECKER.py PACKET REPORT.json','rows':data,
                              'excluded_self_and_outputs':sorted(excluded),
                              'original_materialization':'31 original bodies are supplied in this bounded recipe. All120 identities and the earlier complete readback are retained;89 other original bodies are not required to be fetched again.',
                              'provider_materialization':'All15 d83 source/provider/actual-failure bodies are required in full.',
                              'execution':'Only this new author DATA checker runs; historical project, proof, model, native, controller and helper files are read as data only.'})
print(json.dumps({'recipe_bodies':len(data),'bytes':sum(r['bytes'] for r in data),'copy_rows':len(rows),'repaired_copies':sum(r['uses_repaired_provider'] for r in rows)}))
