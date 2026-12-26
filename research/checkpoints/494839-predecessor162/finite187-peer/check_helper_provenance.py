#!/usr/bin/env python3
"""Read-only completion checks. No Lean, model, recurrence, generator or extractor call."""
import hashlib,json,pathlib,re
ROOT=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
AUTHOR=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate')
def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(pathlib.Path(p).read_text())
checks=[]
def ck(name,actual,expected=True):
    ok=actual==expected
    checks.append({'name':name,'actual':actual,'expected':expected,'pass':ok})
    if not ok: raise AssertionError(name)
ctx=read(ROOT/'HELPER_PROVENANCE_CONTEXT.json')
tr=read(ROOT/'EXTRACTION_TRANSPORT_CONTEXT.json')
idx=read(AUTHOR/'generated/SOURCE_INDEX.json')
ck('source-index exact bytes',pin((AUTHOR/'generated/SOURCE_INDEX.json').read_bytes()),ctx['source_index'])
pub=ctx['publication']; bymod={f['module']:f for f in idx['files']}
ck('185 publication modules',len(pub['files']),185)
ck('publication index pin',pub['source_index'],ctx['source_index'])
ck('publication source bytes',pub['all_source_bytes'],sum(f['pin']['bytes'] for f in idx['files']))
ck('publication full readbacks',pub['full_readback_count'],185)
ck('publication zero queries',pub['new_mathematical_queries'],0)
ck('publication zero Lean',pub['Lean_invocations'],0)
for row in pub['files']:
    f=bymod[row['module']]
    ck('published path '+row['module'],row['path'],f['path'])
    ck('published pin '+row['module'],row['pin'],f['pin'])
    ck('published created '+row['module'],row['created'])
    ck('published full readback '+row['module'],row['readback'])
ck('both publication transport events retained',len(pub['preserved_transport_events']),2)
ck('65 actual external bindings',len(ctx['external_bindings']),65)
for x in ctx['external_bindings']:
    ext=x['external']; old=x['prior']; m=ext['module']
    if old is None:
        ck('only generic helper outside old mixed index',m,'P196.W20ScalarT240.PrefixTreeThreeDepth')
        source=next(s for s in ctx['helper_sources'] if s['module']==m)
        ck('helper external pin',ext['pin'],source['pin'])
    else:
        ck('old source module '+m,old['module'],m)
        ck('old source exact pin '+m,ext['pin'],old['pin'])
        ck('old source still uninvoked '+m,old['prior_status'],'NOT_INVOKED')
        ck('old direct imports retained '+m,isinstance(old['imports'],list))
sources={s['module']:s for s in ctx['helper_sources']}
for m,s in sources.items():
    ck('full helper source '+m,pin(s['text']),s['pin'])
for r in ctx['helper_api']:
    s=sources[r['module']]['text']
    ck('helper declaration interval '+r['name'],s[r['source_offset']:r['source_offset']+len(r['full'])],r['full'])
    ck('helper whole split '+r['name'],r['type']+r['separator']+r['body'],r['full'])
    for key in ('full','type','body'):
        ck('helper '+key+' fingerprint '+r['name'],pin(r[key]),r[key+'_pin'])
    if r['name'] in ('members','contains','forestMembers','forestContains'):
        ck('equation-style complete type '+r['name'],'\n  |' not in r['type'])
        ck('equation-style complete branches '+r['name'],r['body'].startswith('\n  |'))
api={r['name']:r for r in ctx['helper_api']}
ck('from old projected tree exact body',api['from_projected_tree_step']['body'],'h')
ck('old projected destination is exact leaf','oneDst (.leaf twoDst)' in api['from_projected_tree_step']['type'])
for n in ('forestStepClaim','projectedForestStepClaim','tripleTreeStepClaim'):
    b=api[n]['body']
    ck('all actual carry bits quantified '+n,'∀ c : Fin 2' in b)
    ck('physical partial edge retained '+n,'partialEdgeB s q' in b)
    ck('original guard retained '+n,('guard ' if n=='forestStepClaim' else 'guardOne ') in b)
    ck('all source rows quantified '+n,'srcs.all' in b)
ck('trimLast exact body',api['trimLast']['body'],'q.take (q.length-1)')
ck('old guard source pin',pin(ctx['old_guard']['text']),ctx['old_guard']['pin'])
ck('old guard exact extended guard alias','Terminal22TenOneEightEighteenNextColumn.extendedGuard s q' in ctx['old_guard']['text'])
ck('old terminal tree source pin',pin(ctx['old_tree53']['text']),ctx['old_tree53']['pin'])
ck('old empty terminal two tree','def twoTree53 : PrefixTree :=\n  .empty' in ctx['old_tree53']['text'])
ck('old empty terminal one new tree','def aTree53 : PrefixTree :=\n  .empty' in ctx['old_tree53']['text'])
ck('106 complete actual author API checks',len(ctx['actual_author_api_checks']),106)
for r in ctx['actual_author_api_checks']:
    ck('actual author API '+r['name'],r['pass'])
extract_index=ctx['extraction_index']
ck('25 extraction original paths',len(extract_index['files']),25)
ef={r['path']:r for r in extract_index['files']}
for path,row in ef.items():
    if path.startswith('data_parts/'): continue
    if path=='DATA_TRANSPORT.json': actual=tr['transport']['text'].encode()
    elif path=='READBACK_LIMITATION.json': actual=tr['limitation']['text'].encode()
    elif path.startswith('execution/'): actual=(AUTHOR/'extraction_attempt01'/path.split('/',1)[1]).read_bytes()
    else: actual=(AUTHOR/path).read_bytes()
    ck('full original extraction bytes '+path,pin(actual),row['pin'])
    ck('original extraction readback qualification '+path,row['full_readback'])
t=tr['transport']['value']; lim=tr['limitation']['value']
ck('11 data parts',len(t['parts']),11)
ck('whole data pin retained',t['whole'],extract_index['whole_data'])
ck('whole remote readback not claimed',t['whole_blob_full_readback'],False)
ck('whole remote fetch failures preserved',lim['subsequent_whole_fetches'],0)
ck('readback limitation resolves to parts',lim['resolution'],tr['transport']['pin'])
offset=0
with (AUTHOR/'extraction_attempt01/RESULT_DATA.json').open('rb') as f:
    for i,p in enumerate(t['parts']):
        ck('part index '+str(i),p['index'],i)
        ck('part offset '+str(i),p['offset'],offset)
        b=f.read(p['pin']['bytes'])
        ck('exact local part bytes '+str(i),pin(b),p['pin'])
        ck('part indexed identity '+str(i),p['pin'],ef['data_parts/part%02d.txt'%i]['pin'])
        ck('author bounded part readback '+str(i),p['readback'])
        b.decode('utf-8')
        offset+=len(b)
    ck('whole part coverage',offset,t['whole']['bytes'])
    ck('no trailing data',f.read()==b'')
bind=read(AUTHOR/'EXTRACTION_BINDINGS.json')
bound=read(AUTHOR/'EXTRACTION_BOUNDARY.json')
receipt=read(AUTHOR/'extraction_attempt01/EXECUTION_RECEIPT.json')
auth=read(AUTHOR/'extraction_attempt01/INPUT_AUTHENTICATION.json')
ck('receipt exact original input records',receipt['inputs'],bound['inputs'])
ck('authentication exact original input records',auth['inputs'],bound['inputs'])
ck('eleven original inputs',len(receipt['inputs']),11)
for name,p in receipt['control'].items():
    ck('exact recorded control '+name,p,ef[name]['pin'])
for name,p in receipt['artifacts'].items():
    if name=='RESULT_DATA.json': ck('original result exact identity',p,t['whole'])
    else: ck('original artifact '+name,p,ef['execution/'+name]['pin'])
ck('original extraction success',receipt['returncode'],0)
ck('original extraction no kill',receipt['kill_reason'],None)
ck('original resource limits unchanged',receipt['limits'],bound['resources'])
ck('original within wall bound',receipt['wall_seconds']<=receipt['limits']['wall_seconds'])
ck('original within RSS bound',receipt['peak_rss_or_hwm_bytes']<=receipt['limits']['rss_bytes'])
for name in ('query_invocations','original_query_replays','Lean_invocations'):
    ck('original zero '+name,receipt[name],0)
gen=read(AUTHOR/'generated/GENERATION_RECEIPT.json')
for field,file in [('source_index','SOURCE_INDEX.json'),('public_api','PUBLIC_API.json'),('declarations','DECLARATIONS.json'),('partitions','PARTITIONS.json'),('imports','IMPORTS_AND_PRINTS.json')]:
    ck('generation exact '+field,pin((AUTHOR/'generated'/file).read_bytes()),gen[field])
ck('generation data exact',gen['data'],t['whole'])
ck('generation source exact',pin((AUTHOR/'generate_three_depth_sources.js').read_bytes()),gen['generator'])
ck('generation source-only status',gen['status'],'SOURCE_GENERATION_COMPLETE_ALL_NOT_INVOKED')
ck('generation zero query',gen['query_calls'],0)
ck('generation zero Lean',gen['native_invocations'],0)
out={'schema':'p196-sparse-four-helper-provenance-comparison-v1','status':'PASS_SOURCE_METADATA_ONLY','checks':checks,'check_count':len(checks),'inputs':{'context':pin((ROOT/'HELPER_PROVENANCE_CONTEXT.json').read_bytes()),'transport_context':pin((ROOT/'EXTRACTION_TRANSPORT_CONTEXT.json').read_bytes())},'qualification':'Existing helper proofs are reused with exact full types and bodies. Original extraction is observed history; this reviewer did not invoke it. All finite and actual subjects remain NOT_INVOKED. Whole data full remote readback limitation remains explicit; all eleven part pins match the exact local original bytes.','reviewer_invocations':{'Lean':0,'model':0,'query':0,'generator':0,'extractor':0}}
(ROOT/'HELPER_PROVENANCE_COMPARISON.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'check_count':len(checks),'status':out['status'],'comparison':pin((ROOT/'HELPER_PROVENANCE_COMPARISON.json').read_bytes())}))
