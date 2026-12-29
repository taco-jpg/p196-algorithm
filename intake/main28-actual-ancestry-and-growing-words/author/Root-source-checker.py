import hashlib,json,posixpath,re,sys
sys.path.insert(0,'/workspace/p196-root301-work')
from p196_io import ROOT,identity,exact,encode,save
from git_objects import git,list_tree
base=ROOT/'Main28';checks=[]
def ck(name,value):
    checks.append({'name':name,'passed':bool(value)})
    if not value:raise AssertionError(name)
def tree_raw(rows):
    names=[r['path'] for r in rows];ck('raw tree unique safe names',len(names)==len(set(names)) and all('/' not in n and n not in ('','.','..') for n in names))
    ordered=sorted(rows,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode())
    return b''.join(r['mode'].lstrip('0').encode()+b' '+r['path'].encode()+b'\0'+bytes.fromhex(r['sha']) for r in ordered)
def tree_hash(raw):return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
s=json.loads((base/'SOURCE.json').read_bytes());manifest=json.loads((base/'records/MANIFEST.json').read_bytes());ops=json.loads((base/'records/operation-domain.json').read_bytes());overlay=json.loads((base/'external/prospective-complete-raw-overlay.json').read_bytes())
ck('source identity',identity((base/'SOURCE.json').read_bytes())=={'git_blob':'60f64682e43f3c8778068e1c375af1c368d94d4c','bytes':1247572,'sha256':'47009e9d6b86b6953ec6d49f07bdbe2918fbce510860163086c767d3d9f2ffc6'})
for r in s['records']:ck('inline '+r['path'],exact(identity((base/'records'/r['path']).read_bytes()),r['identity']))
for r in s['required_external_records']:ck('external '+r['path'],exact(identity((base/'external'/r['path']).read_bytes()),r['identity']))
ck('record counts',len(s['records'])==19 and len(s['required_external_records'])==13)
ck('exact parents',manifest['required_ordered_parents']==['519f1ffb5a9a4868c71b824c4a32bb43157fd259','24312e308a8bac32b6d3105f1531c98e688690c3'])
ck('same operations',ops['operations']==overlay['operations'])
pairs={p['path']:p for p in overlay['complete_raw_node_pairs']};ck('133 raw pairs',len(pairs)==133)
for path,p in pairs.items():
    for phase in ('before','after'):
        rows=p[phase+'_entries'];sha=p[phase+'_sha']
        if sha is None:ck(path+' absent preimage',rows==[]);continue
        ck(path+' '+phase+' raw identity',tree_hash(tree_raw(rows))==sha)
        if path:
            parent=posixpath.dirname(path);name=posixpath.basename(path);up=pairs[parent]
            matches=[r for r in up[phase+'_entries'] if r['path']==name]
            ck(path+' '+phase+' parent linkage',len(matches)==1 and matches[0]['type']=='tree' and matches[0]['sha']==sha)
actualroot=git(['cat-file','tree','018c02a9838fca4323db63120d76270a2e1e3cdc'])
ck('actual base raw root',tree_raw(pairs['']['before_entries'])==actualroot)
ck('target raw root',pairs['']['after_sha']==overlay['computed_tree']=='8c082da31a23b4cd79e202d2f8ff1927e86a9754')
before=list_tree('519f1ffb5a9a4868c71b824c4a32bb43157fd259');after=dict(before)
def slim(x):return None if x is None else {k:x[k] for k in ('mode','type','sha')}
for op in ops['operations']:
    path=op['path'];ck('operation preimage '+path,before.get(path)==slim(op['before']))
    ck('research-only operation '+path,path.startswith('research/orbit196/nongrowth-windows/source-history/'))
    ck('ordinary file mode '+path,op['after']['mode']=='100644' and op['after']['type']=='blob')
    ck('operation body identity '+path,op['after']['sha']==op['identity']['git_blob'] and op['after']['size']==op['identity']['bytes'])
    after[path]=slim(op['after'])
ck('exact operation counts',len(ops['operations'])==924 and sum(x['operation']=='ADD' for x in ops['operations'])==923 and sum(x['operation']=='MODIFY' for x in ops['operations'])==1)
ck('derived baseline counts',len(before)==38093 and len(after)==39016)
ck('all prior files retained',set(before)<=set(after))
ck('all12 nonresearch roots literal',[(r['path'],r['mode'],r['sha']) for r in pairs['']['before_entries'] if r['path']!='research']==[(r['path'],r['mode'],r['sha']) for r in pairs['']['after_entries'] if r['path']!='research'])
origin=json.loads((base/'external/proposed/research/orbit196/nongrowth-windows/source-history/actual-ancestry-and-growing-word-restrictions/ORIGIN_MAP.json').read_bytes())
rows=origin['rows'];ck('all923 unique origin identities',len(rows)==len({r['identity']['git_blob'] for r in rows})==923)
ck('921 new literal +2reuses',sum(not r['reuse'] for r in rows)==921 and sum(bool(r['reuse']) for r in rows)==2)
for i,r in enumerate(rows):
    ck('origin canonical tuple '+str(i),after[r['canonical_path']]=={'mode':r['mode'],'type':'blob','sha':r['identity']['git_blob']})
    ck('origin accounting index '+str(i),r['index']==i and bool(r['original_occurrences']))
    for occurrence in r['original_occurrences']:ck('original exact identity '+str(i),occurrence['identity']==r['identity'] and occurrence['mode']==r['mode'])
contexts=origin['original_contexts'];ck('sixteen contexts',len(contexts)==16);memberships=0
for context in contexts:
    seen=set()
    for i,j in context['memberships']:
        occurrence=rows[i]['original_occurrences'][j]
        ck('exact context membership',context['commit'] in occurrence['contexts'] and occurrence['path'] not in seen)
        seen.add(occurrence['path']);memberships+=1
ck('8160 memberships',memberships==8160)
for r in origin['prior_context_reuses']:ck('prior exact retained tuple',after[r['canonical_path']]=={'mode':r['mode'],'type':'blob','sha':r['identity']['git_blob']})
ck('52 prior references',len(origin['prior_context_reuses'])==52)
pair=json.loads((base/'records/correspondence/parent-guide.json').read_bytes())
for phase in ('before','after'):ck('parent guide whole '+phase,exact(identity(pair[phase]['complete_utf8'].encode()),pair[phase]['identity']))
def apply(raw,spans):
    for e in spans:
        n=e['offset_utf8'];old=e['remove'].encode();new=e['insert'].encode();ck('parent guide exact edit',raw[n:n+len(old)]==old);raw=raw[:n]+new+raw[n+len(old):]
    return raw
ck('parent guide forward',apply(pair['before']['complete_utf8'].encode(),pair['forward'])==pair['after']['complete_utf8'].encode())
ck('parent guide inverse',apply(pair['after']['complete_utf8'].encode(),pair['inverse'])==pair['before']['complete_utf8'].encode())
guidepath='research/orbit196/nongrowth-windows/source-history/actual-ancestry-and-growing-word-restrictions/README.md'
guide=(base/'records/proposed'/guidepath).read_text()
for url in re.findall(r'\[[^\]]*\]\(([^)]+)\)',guide):
    target=posixpath.normpath(posixpath.join(posixpath.dirname(guidepath),url.split('#',1)[0]))
    ck('guide target '+url,target in after or any(n.startswith(target.rstrip('/')+'/') for n in after))
ck('status distinctions present',all(v in guide for v in ['remain open','no fresh canonical compilation','UNKNOWN_UNRECOVERED','855 selected SHA256 values remain','current global obligation ledger']))
out={'schema':'p196.root301.Main28.source-review.v1','status':'PASS_FIXED_INTAKE_SOURCE_AND_EXACT_PHYSICAL_OVERLAY','source':identity((base/'SOURCE.json').read_bytes()),'index':identity((base/'INDEX.json').read_bytes()),'checks':len(checks),'evidence':identity(encode(checks)),'canonical_base':s['scope']['canonical_base'],'prospective_tree':overlay['computed_tree'],'ordered_parents':manifest['required_ordered_parents'],'changes':{'add':923,'modify':1,'delete':0},'derived_files':39016,'new_native_verification':False,'native_source_unchanged':True,'whole_133MB_payload_SHA256_reexecuted':False,'actual_commit':None,'main_updated':False}
save('Main28/Root-source-evidence.json',encode(checks));save('Main28/Root-source-review.json',encode(out))
save('Main28/API-tree-entries.json',encode([{'path':r['path'],**slim(r['after'])} for r in ops['operations']]))
print(json.dumps({**out,'review_identity':identity(encode(out))},sort_keys=True),flush=True)
