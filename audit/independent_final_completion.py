#!/usr/bin/env python3
"""Independent task-local audit; execute only after the explicit catalog freeze.

Adapts the other review agent's prepared, unexecuted audit. Reads no catalog or
checker implementation and imports no repository code. Writes only its JSON
report outside the repository. No Lean compilation or new proof is claimed.
"""
import argparse
from contextlib import redirect_stdout
from datetime import datetime, timezone
import io
import json
import os
from pathlib import Path
import time
import csv
csv.field_size_limit(128 * 1024 * 1024)


def _independent_lean_imports(raw):
 import re
 """Read only the Lean header; skip nested block and line comments."""
 result=[];depth=0
 for line in raw.decode().splitlines():
  clean='';i=0
  while i<len(line):
   if depth:
    op=line.find('/-',i);cl=line.find('-/',i)
    if op<0 and cl<0:break
    if op>=0 and (cl<0 or op<cl):depth+=1;i=op+2
    else:depth-=1;i=cl+2
   else:
    if line.startswith('--',i):break
    if line.startswith('/-',i):depth=1;i+=2
    else:clean+=line[i];i+=1
  clean=clean.strip()
  if not clean or clean=='prelude':continue
  if clean=='import':raise AssertionError('Unsupported bare multiline import header')
  if not clean.startswith('import '):break
  tokens=clean.split()[1:]
  assert tokens and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*",t) for t in tokens),clean
  result.extend(tokens)
 return result


def reuse_archive_crosscheck(root,paths,table,blobs,receipt_path,manifest_path):
    """Reuse all38 published container payload audits under exact current identities."""
    return _reuse_archive_38_crosscheck(root,paths,table,blobs,receipt_path,manifest_path)


def check_archives(root, paths, table, restrict_archives=None):
    """Stream real containers independently; preserve order and duplicate names."""
    import collections,csv,gzip,hashlib,json,stat,tarfile,zipfile
    def need(condition,message):
        if not condition: raise AssertionError(message)
    def content(stream):
        h=hashlib.sha256();size=0
        while True:
            block=stream.read(1024*1024)
            if not block:break
            h.update(block);size+=len(block)
        return size,h.hexdigest()
    with gzip.open(root/'docs/catalog/archives.csv.gz','rt',newline='') as stream:
        rows=[r for r in csv.DictReader(stream) if restrict_archives is None or r['archive'] in restrict_archives]
    indexed={}
    for row in rows:
        identity=json.loads(row['member_id'])
        need(isinstance(identity,list) and len(identity)==2 and isinstance(identity[1],int),'invalid archive member ID')
        key=tuple(identity);need(key not in indexed,'duplicate archive ordinal identity')
        indexed[key]=row
    archive_paths={p for p in paths if p.endswith(('.zip','.tar','.tar.gz','.tgz','.gz')) and table[p]['kind']!='generated-index'}
    if restrict_archives is not None:archive_paths &= set(restrict_archives)
    need(archive_paths=={r['archive'] for r in rows},'archive container universe mismatch')
    seen=set();types=collections.Counter();duplicate_names=0;source_members=0;payload_bytes=0
    def compare(archive,ordinal,name,occurrence,kind,size,digest,link=''):
        nonlocal source_members,payload_bytes,duplicate_names
        key=(archive,ordinal);need(key in indexed,f'uncataloged archive member {key}')
        row=indexed[key];seen.add(key);types[kind]+=1
        need(row['archive']==archive and row['container']==archive,'unexpected nested container; cannot silently skip')
        need(row['archive_sha256']==table[archive]['sha256'],'archive container hash is stale')
        need((row['member'],int(row['occurrence']),row['entry_type'],int(row['bytes']),row['sha256'],row['link_target'])==(name,occurrence,kind,size,digest,link),f'archive member metadata/hash mismatch: {key} {name}')
        if occurrence>1:duplicate_names+=1
        expected_matches={p for p,r in table.items() if r['sha256']==digest} if kind=='file' else set()
        need(set(filter(None,row['identical_active_files'].split(';')))==expected_matches,'archive/current associations are incomplete')
        if not name.endswith('.lean'):need(not row['imports'],'non-Lean member has fabricated imports')
        if kind=='file':
            payload_bytes+=size
            if name.endswith('.lean'):source_members+=1
            for path in filter(None,row['identical_active_files'].split(';')):
                need(path in table and table[path]['sha256']==digest,'incorrect archive/current duplicate association')
    for archive in sorted(archive_paths):
        path=root/archive;occurrences=collections.Counter()
        if archive.endswith('.zip'):
            with zipfile.ZipFile(path) as handle:
                for ordinal,info in enumerate(handle.infolist(),1):
                    name=info.filename;occurrences[name]+=1
                    if info.is_dir():kind,size,digest,link='directory',0,'',''
                    elif stat.S_ISLNK(info.external_attr>>16):
                        kind,size,digest,link='symlink',0,'',handle.read(info).decode('utf-8')
                    else:
                        kind,link='file',''
                        with handle.open(info) as member:size,digest=content(member)
                        need(size==info.file_size,'ZIP declared size mismatch')
                    compare(archive,ordinal,name,occurrences[name],kind,size,digest,link)
        elif archive.endswith(('.tar','.tar.gz','.tgz')):
            with (gzip.open(path,'rb') if archive.endswith(('.tar.gz','.tgz')) else path.open('rb')) as decoded:
                with tarfile.open(fileobj=decoded,mode='r|') as handle:
                    for ordinal,info in enumerate(handle,1):
                        name=info.name;occurrences[name]+=1
                        if info.isdir():kind,size,digest,link='directory',0,'',''
                        elif info.issym() or info.islnk():kind,size,digest,link='symlink' if info.issym() else 'hardlink',0,'',info.linkname
                        else:
                            need(info.isfile(),'unsupported archive special member')
                            kind,link='file',''
                            with handle.extractfile(info) as member:size,digest=content(member)
                            need(size==info.size,'TAR declared size mismatch')
                        compare(archive,ordinal,name,occurrences[name],kind,size,digest,link)
                    while decoded.read(1024*1024):pass
        else:
            need(archive.endswith('.gz'),'unrecognized archive format')
            with gzip.open(path,'rb') as handle:size,digest=content(handle)
            compare(archive,1,path.name[:-3],1,'file',size,digest)
    need(seen==set(indexed),'catalog contains absent archive ordinals')
    if restrict_archives is None:
        need(len(archive_paths)==35 and types=={'file':41954,'directory':112},'unexpected current archive inventory')
        need(source_members==34867,'historical Lean member count differs')
    return {'archives':len(archive_paths),'members_including_directories':len(rows),'entry_types':dict(types),'duplicate_name_occurrences':duplicate_names,'lean_members':source_members,'payload_bytes_hashed':payload_bytes}



def _reuse_archive_38_crosscheck(root,paths,table,blobs,receipt_path,manifest_path):
    """Reuse the actual prior payload audit only after exact input identity checks."""
    import collections,csv,gzip,hashlib,io,json,subprocess
    def need(value,message):
        if not value:raise AssertionError(message)
    raw=receipt_path.read_bytes();receipt_sha=hashlib.sha256(raw).hexdigest()
    need(receipt_sha=='6e2ec63cb883122534795b5a0de8faa362c7c277de407db0d29fee970b7b7e25','prior independent archive audit is not the known passed receipt')
    receipt=json.loads(raw);manifest=json.loads(manifest_path.read_text())
    need(receipt['status']=='passed' and not receipt['errors'],'prior independent audit did not pass')
    need(manifest['expected_tree_sha']==receipt['counts']['expected_git_tree'],'prior audit/tree-manifest mismatch')
    old={}
    for row in subprocess.check_output(['git','-C',str(root),'ls-tree','-rz','--full-tree',manifest['base_commit']]).split(b'\0'):
        if not row:continue
        meta,path=row.split(b'\t',1);mode,kind,digest=meta.decode().split();need(kind=='blob','nonblob prior tree');old[path.decode()]=(mode,digest)
    for row in manifest['tree_elements']:
        need(row['type']=='blob','unexpected prior tree element')
        if row['sha'] is None:old.pop(row['path'])
        else:old[row['path']]=(row['mode'],row['sha'])
    nodes={}
    for path,value in old.items():
        node=nodes;parts=path.split('/')
        for part in parts[:-1]:node=node.setdefault(part,{})
        node[parts[-1]]=value
    def tree(node):
        body=[]
        for name,value in sorted(node.items(),key=lambda p:p[0].encode()+(b'/' if isinstance(p[1],dict) else b'')):
            mode,digest=('40000',tree(value)) if isinstance(value,dict) else value
            body.append(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(digest))
        data=b''.join(body);return hashlib.sha1(b'tree '+str(len(data)).encode()+b'\0'+data).hexdigest()
    need(tree(nodes)==manifest['expected_tree_sha'],'prior audited Git tree does not reconstruct')
    ledger='docs/catalog/archives.csv.gz'
    suffixes=('.zip','.tar','.tar.gz','.tgz','.gz')
    old_archives={p for p in old if p.endswith(suffixes) and p!=ledger}
    current_archives={p for p in paths if p.endswith(suffixes) and table[p]['kind']!='generated-index'}
    need(old_archives==current_archives and len(current_archives)==38,'archive universe changed; prior audit cannot be reused')
    for p in current_archives:need(blobs[p]==old[p][1],'archive bytes changed; prior audit cannot be reused: '+p)
    prior_ledger=subprocess.check_output(['git','-C',str(root),'cat-file','blob',old[ledger][1]])
    need(hashlib.sha1(b'blob '+str(len(prior_ledger)).encode()+b'\0'+prior_ledger).hexdigest()==old[ledger][1],'prior member ledger Git identity differs')
    prior_rows={}
    with gzip.open(io.BytesIO(prior_ledger),'rt',newline='') as f:
        for row in csv.DictReader(f):
            key=tuple(json.loads(row['member_id']));need(key not in prior_rows,'duplicate prior archive ordinal');prior_rows[key]=row
    by_hash=collections.defaultdict(set)
    for path,row in table.items():
        if row['sha256']:by_hash[row['sha256']].add(path)
    types=collections.Counter();seen=set();lean=0;payload=0;duplicate_names=0;changed_associations=0
    with gzip.open(root/ledger,'rt',newline='') as f:
        for row in csv.DictReader(f):
            need(row['archive'] in current_archives,'archive ledger names a container outside the exact current universe')
            key=tuple(json.loads(row['member_id']));need(key not in seen,'duplicate archive ordinal');seen.add(key)
            need(key in prior_rows,'archive member identity was added or changed')
            old_row=prior_rows.pop(key)
            need(set(row)==set(old_row),'archive member-ledger schema changed')
            need(all(row[k]==old_row[k] for k in row if k!='identical_active_files'),'immutable archive member metadata changed: '+str(key))
            expected_links=by_hash[row['sha256']] if row['entry_type']=='file' else set()
            need(set(filter(None,row['identical_active_files'].split(';')))==expected_links,'archive/current duplicate associations are incomplete or stale')
            changed_associations+=row['identical_active_files']!=old_row['identical_active_files']
            need(row['archive'] in current_archives and row['archive_sha256']==table[row['archive']]['sha256'],'archive container digest association changed')
            types[row['entry_type']]+=1
            if int(row['occurrence'])>1:duplicate_names+=1
            if row['entry_type']=='file':
                payload+=int(row['bytes']);lean+=row['member'].endswith('.lean')
                for p in filter(None,row['identical_active_files'].split(';')):need(p in table and table[p]['sha256']==row['sha256'],'reused archive/current duplicate association is stale')
    need(not prior_rows,'archive member identities were removed')
    previous=receipt['counts']['archive_crosscheck']
    need((len(seen),dict(types),lean,payload,duplicate_names)==(previous['members_including_directories'],previous['entry_types'],previous['lean_members'],previous['payload_bytes_previously_hashed']+previous['payload_bytes_hashed_this_run'],previous['duplicate_name_occurrences']),'reused member-ledger counts differ')
    return {'validation':'exact container and immutable member-field identity reuse of passed independent payload audit; current-file associations recomputed','prior_audit_sha256':receipt_sha,'prior_audited_tree':manifest['expected_tree_sha'],'archives':len(current_archives),'members_including_directories':len(seen),'entry_types':dict(types),'duplicate_name_occurrences':duplicate_names,'lean_members':lean,'payload_bytes_previously_hashed':payload,'payload_bytes_hashed_this_run':0,'container_bytes_rehashed_by_current_file_audit':sum(int(table[p]['bytes']) for p in current_archives),'member_ledger_git_blob':blobs[ledger],'prior_member_ledger_git_blob':old[ledger][1],'immutable_member_fields_identical':True,'changed_current_file_association_rows':changed_associations,'container_git_blobs':{p:blobs[p] for p in sorted(current_archives)}}



def expected_git_tree(root,paths,blobs):
    import hashlib,stat,subprocess
    staged={}
    for row in subprocess.check_output(['git','-C',str(root),'ls-files','--stage','-z']).split(b'\0'):
        if not row:continue
        meta,path=row.split(b'\t',1);mode,digest,stage=meta.decode().split()
        if stage!='0':raise AssertionError('unresolved index conflict')
        staged[path.decode()]=mode
    nodes={}
    for path in paths:
        info=(root/path).lstat()
        if not stat.S_ISREG(info.st_mode):raise AssertionError('unexpected nonregular Git file: '+path)
        mode='100755' if info.st_mode&0o111 else '100644'
        if path in staged and mode!=staged[path]:raise AssertionError('index/filesystem executable mode differs: '+path)
        node=nodes;parts=path.split('/')
        for part in parts[:-1]:node=node.setdefault(part,{})
        node[parts[-1]]=(mode,blobs[path])
    def tree(node):
        body=[]
        for name,value in sorted(node.items(),key=lambda pair:pair[0].encode()+ (b'/' if isinstance(pair[1],dict) else b'')):
            mode,sha=('40000',tree(value)) if isinstance(value,dict) else value
            body.append(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha))
        raw=b''.join(body)
        return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    return tree(nodes)




def check_active_evidence(root,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit=None):
    """Reuse the published6825 audit under exact identities and independently check33 added modules and their combined canonical gate."""
    import hashlib,json,re,subprocess,os,zipfile
    from pathlib import Path
    def need(v,m):
        if not v:raise AssertionError(m)
    def digest(raw):return hashlib.sha256(raw).hexdigest()
    def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
    def mathematical(p):return p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}
    def snapshot(ref):
        result={}
        for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
            if row:
                meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split()
                need(kind=='blob','nonblob source snapshot');result[p.decode()]=h
        return result
    parent='acf9249cd35f436167b9431e5bf6e112cf6c20d3';upstream='696a4dd23f2105cf35316b542ea4966293a0efa6';baseline_source='e4b55a89c9b44d6113286f0e20449848e0c7d1a0'
    old={p:h for p,h in snapshot(baseline_source).items() if mathematical(p)}
    current={p:blobs[p] for p in paths if mathematical(p)}
    need(set(old)<=set(current) and all(current[p]==h for p,h in old.items()),'published6825 mathematical source changed')
    added=set(current)-set(old);lean_added={p for p in added if p.endswith('.lean')}
    groups=set(["PeriodicCapDynamics","PeriodicCapLeftFiveHeadArithmetic","PeriodicCapRootRestrictions","PeriodicCapWidth","UniformLeftRootPairElevenPhaseThree","UniformLeftRootPairPhaseThree"])
    need(len(lean_added)==33 and added-lean_added=={'lean/registry.d/'+p+'.json' for p in groups},'unexpected final mathematical intake')
    parent_tree=snapshot(parent)
    need({p:h for p,h in parent_tree.items() if mathematical(p)}==old,'published baseline mathematical inputs differ')
    need(git('rev-parse',parent+'^{tree}').decode().strip()=='de5272d78115ffacd217090f22be53f75525d57c','published baseline tree differs')
    need(git('rev-list','--parents','-n','1',parent).decode().split()[1:]==[baseline_source,'eb90017abc7db62f586e9ebce63af518119a95e3'],'published baseline parents differ')
    prior_audit_raw=Path(__file__).with_name('independent_final_audit_acf9.json').read_bytes()
    need(digest(prior_audit_raw)=='6e2ec63cb883122534795b5a0de8faa362c7c277de407db0d29fee970b7b7e25','published baseline audit receipt differs')
    prior_audit=json.loads(prior_audit_raw)
    need(prior_audit['status']=='passed' and not prior_audit['errors'] and prior_audit['expected_tree']=='de5272d78115ffacd217090f22be53f75525d57c' and prior_audit['hosted_run_id']==51595270442,'published baseline audit identity or status differs')
    previous=prior_audit['counts']['active_evidence_binding']
    need((previous['covered_current_modules'],previous['covered_current_groups'],previous['covered_endpoint_registrations'],previous['pending_current_modules'])==(6825,554,12179,0),'published baseline proof coverage differs')
    mutable_receipts={'docs/audit/preservation_changes.json','docs/audit/reference_audit.json','docs/audit/external_links.tsv','docs/audit/checkpoint_inventory.tsv','docs/audit/checkpoint_audit.json','docs/audit/frozen_source_map.tsv'}
    for p,h in parent_tree.items():
        if p.startswith('tools/') or (p.startswith('docs/audit/') and p not in mutable_receipts):
            need(blobs.get(p)==h,'published verification tooling or historical evidence changed: '+p)
    prior_raw=(root/'docs/audit/publication_tail_binding.json').read_bytes();prior=json.loads(prior_raw)
    need(digest(prior_raw)=='885df398224b362b4cec9c91854f0cc420a1f780dc2e54ed379a2a346e470456' and blobs['docs/audit/publication_tail_binding.json']=='0a37979aa55ea7fbb6ef6f1931b6a914f1191916','published completed baseline receipt changed')
    need(previous['composition_receipt_sha256']==digest(prior_raw),'published audit/binding association differs')
    raw=(root/'docs/audit/concurrent_publication_binding.json').read_bytes();binding=json.loads(raw)
    need(binding['status']=='passed' and not binding['pending_modules'] and not binding['pending_endpoint_registrations'] and binding['no_new_compilation_claimed'] is True,'final source binding incomplete')
    need(binding['current_upstream_commit']==upstream and binding['organization_parent_commit']==parent,'frozen final parents differ')
    need(binding['verified_baseline']=={'binding_path':'docs/audit/publication_tail_binding.json','binding_sha256':digest(prior_raw),'binding_git_blob':'0a37979aa55ea7fbb6ef6f1931b6a914f1191916','source_commit':baseline_source,'published_commit':parent,'last_published_organization_commit':parent,'scope':prior['current_scope']},'baseline pointer differs')
    need(binding['metadata_only_exception'] is None and binding['historical_metadata_only_exception']==prior['historical_metadata_only_exception'],'historical metadata exception changed')
    pinned={p:h for p,h in snapshot(upstream).items() if mathematical(p)}
    need(pinned==current,'current proofs/configuration/registries differ from frozen upstream')
    need(digest(json.dumps(current,sort_keys=True,separators=(',',':')).encode())==binding['current_mathematical_input_fingerprint_sha256'] and len(current)==binding['current_mathematical_input_count'],'current final input fingerprint differs')
    for p,h in binding['verification_tools_sha256'].items():need(digest((root/p).read_bytes())==h,'verification tool changed')
    sources={p[5:-5].replace('/','.'):digest((root/p).read_bytes()) for p in current if p.startswith('lean/P196/') and p.endswith('.lean')}
    merged=json.loads((root/'lean/registry.json').read_text());merged['projects']=registry
    registry_sha=digest(json.dumps(merged,sort_keys=True).encode());toolchain=(root/'lean/lean-toolchain').read_text().strip()
    fingerprint=digest(json.dumps({'modules':sources,'registry':registry_sha,'toolchain':toolchain},sort_keys=True).encode())
    need((registry_sha,fingerprint,toolchain)==(binding['current_registry_sha256'],binding['current_source_tree_sha256'],binding['toolchain']),'current final registry/source fingerprint differs')
    actual=(len(sources),len(registry),sum(len(p['endpoints']) for p in registry.values()),len({e for p in registry.values() for e in p['endpoints']}))
    need(actual==(6858,560,12213,11616)==tuple(binding['current_scope'][k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'current final scope differs')
    need(binding['current_scope']['missing_modules']==binding['current_scope']['missing_project_contracts']==[],'missing scope entries')
    need((binding['added_module_count'],binding['added_endpoint_registrations'])==(33,34),'new scope counts differ')
    need(binding['added_registry_contracts']=={p:registry[p] for p in sorted(groups)},'new registry contracts differ')
    declared={r['path']:r for r in binding['added_sources']}
    need(set(declared)==lean_added and all(declared[p]['git_blob']==blobs[p] and declared[p]['sha256']==digest((root/p).read_bytes()) for p in lean_added),'new source identity ledger differs')
    graph={m:_independent_lean_imports((root/('lean/'+m.replace('.','/')+'.lean')).read_bytes()) for m in sources}
    policy={'Classical.choice','Quot.sound','propext'}
    gates=binding['completed_current_gates'];need(len(gates)==1,'final gate count differs')
    expected=json.loads(r'''[{"project":"F86CapStructuralRepair2","projects":["Actual196AnchorNormalForm","Actual196AnchorNormalFormN","CanonicalBooleanCertificateCompleteness","NativeEncodingClosureCompleteness","NativeEncodingSafetyCompleteness","PeriodicCapDynamics","PeriodicCapLeftFiveHeadArithmetic","PeriodicCapRootRestrictions","PeriodicCapWidth","UniformLeftRootPairElevenPhaseThree","UniformLeftRootPairPhaseThree"],"added_projects":["PeriodicCapDynamics","PeriodicCapLeftFiveHeadArithmetic","PeriodicCapRootRestrictions","PeriodicCapWidth","UniformLeftRootPairElevenPhaseThree","UniformLeftRootPairPhaseThree"],"role":"current","report_path":"reports/research/F86CapStructuralRepair2/verification.json","report_git_blob":"1e55f4f832bf0f108925eec74482f35d3bcdcad9","report_sha256":"3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b","artifact_report_member":"round_0001/verification.json","artifact_source_receipt_member":"round_0001/source_receipt.json","artifact_source_receipt_sha256":"3568d9fa343d6d13dea3320028f310b519e80fd3c54ba94d7bf932c32459be70","artifact_publication_receipt_member":"round_0001/publication_receipt.json","artifact_publication_receipt_sha256":"64c1db9d80a0ea74b74f0c1c94c9c75587b4187cddf778372d372bb1ec3121f5","source_commit":"696a4dd23f2105cf35316b542ea4966293a0efa6","controller_commit":"9d3a12caec9eacc3d1dc7ab1a2e8d1edff3edce8","run_id":51594031307,"job_id":159466137004,"artifact_id":17771502676,"artifact_zip_sha256":"09aed9bd492e1a63d8d79276434eb798bc2cc3195089b9c5a88971b6b56fb11e","modules":43,"endpoints":75,"fresh_replays":43,"accepted_keys":0,"added_modules":33,"added_endpoints":34,"expected_workflow_conclusion":"success","expected_gate_step":"Reconcile and verify exact source before publishing","changed_base":"1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86"}]''')
    evidence_dir=Path(os.environ['RUNNER_TEMP'])/'proof-receipts'
    replay_keys={};covered=set();runs=[]
    def at(tree,p):
        h=tree[p]
        raw=(root/p).read_bytes() if blobs.get(p)==h else git('cat-file','blob',h)
        need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h,'verified Git blob identity differs')
        return raw

    for gate,spec in zip(gates,expected):
        need(all(gate[k]==v for k,v in spec.items()),'concurrent hosted gate identity differs')
        project,role,run,count,endpoints,fresh,cached=[spec[k] for k in ['project','role','run_id','modules','endpoints','fresh_replays','accepted_keys']]
        report_path=gate['report_path']
        need(not gate.get('report_commit'),'unapproved historical report substitution')
        report_raw=(root/report_path).read_bytes();report_blob=blobs[report_path]
        need((digest(report_raw),report_blob,len(report_raw))==(gate['report_sha256'],gate['report_git_blob'],gate['report_bytes']),'retained report identity differs')
        report=json.loads(report_raw)
        need(report['status']=='passed' and report['errors']==[] and report['mode']=='changed','final canonical report failed')
        need(report['source_commit']==gate['source_commit'] and report['base']==spec['changed_base'] and report['toolchain']==toolchain and set(report['allowed_axioms'])==policy,'canonical report source/toolchain/axiom policy differs')
        need(report['verification_script_sha256']==binding['verification_tools_sha256']['tools/verify.py'],'canonical verifier fingerprint differs')
        for name,h in report['verification_support_sha256'].items():need(binding['verification_tools_sha256']['tools/'+name]==h,'canonical verifier support differs')
        tree=snapshot(gate['source_commit'])
        for p,h in binding['verification_tools_sha256'].items():need(digest(at(tree,p))==h,'verified source tool differs')
        for p in ['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json']:need(tree[p]==blobs[p],'verified configuration differs')
        source_registry=json.loads(at(tree,'lean/registry.json'))
        for p in sorted(tree):
            if p.startswith('lean/registry.d/') and p.endswith('.json'):
                part=json.loads(at(tree,p));need(not(set(part)&set(source_registry['projects'])),'verified registry duplicate');source_registry['projects'].update(part)
        srcmap={}
        for p,h in tree.items():
            if p.startswith('lean/P196/') and p.endswith('.lean'):
                module=p[5:-5].replace('/','.')
                srcmap[module]=sources[module] if blobs.get(p)==h else digest(at(tree,p))
        source_registry_hash=digest(json.dumps(source_registry,sort_keys=True).encode())
        need(srcmap==report['source_modules_sha256'] and source_registry_hash==report['registry_sha256']==gate['registry_sha256'],'verified complete source/registry universe differs')
        need(report['source_tree_sha256']==gate['source_tree_sha256']==digest(json.dumps({'modules':srcmap,'registry':source_registry_hash,'toolchain':toolchain},sort_keys=True).encode()),'verified source fingerprint differs')
        need(report['registered_projects']==len(source_registry['projects']) and report['registered_endpoint_entries']==sum(len(v['endpoints']) for v in source_registry['projects'].values()),'verified global counts differ')
        need(all(source_registry['projects'][p]==registry[p] for p in spec['projects']),'selected current registry contracts differ')
        for phase in ['rules','build','kernel_replay','axioms']:need(report['phases'][phase]['status']=='passed' and not report['phases'][phase].get('errors',[]),'canonical phase incomplete')
        selected=report['requested_build_modules'];selected_projects=spec['projects']
        expected_modules={m for p in selected_projects for m in registry[p]['modules']}
        need(set(selected)==expected_modules and len(selected)==len(set(selected))==count,'canonical selected modules differ')
        need(report['requested_audit_projects']==selected_projects and report['phases']['build']['returncode']==0 and report['phases']['build']['selected_module_count']==count,'canonical build/project coverage differs')
        replay=report['phases']['kernel_replay'];keys=replay['accepted_module_keys']
        need((replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(count,fresh,cached,0),'canonical replay coverage differs')
        need(set(keys)==set(selected) and all(re.fullmatch('[0-9a-f]{64}',h) for h in keys.values()),'canonical accepted key set differs')
        replay_keys[(project,role)]=keys
        need(set(report['endpoint_audits'])==set(selected_projects),'selected endpoint project identities differ')
        checked_entries=0
        for name in selected_projects:
            entry=registry[name];observed=report['endpoint_audits'][name]
            need(observed['requested']==entry['endpoints'] and len(entry['endpoints'])==len(set(entry['endpoints'])),'selected endpoint identities differ: '+name)
            need(set(observed['observed_axioms'])==set(entry['endpoints']) and all(set(v)<=policy for v in observed['observed_axioms'].values()),'endpoint axiom policy differs: '+name)
            owners=entry.get('endpoint_modules',{})
            need(set(owners)==set(entry['endpoints']) and set(owners.values())<=set(entry['modules']),'explicit endpoint ownership differs: '+name)
            checked_entries+=len(entry['endpoints'])
        need(checked_entries==endpoints==report['phases']['axioms']['endpoint_entries_checked'],'endpoint audit total differs')
        closure=set();todo=list(selected)
        while todo:
            module=todo.pop()
            if module in closure:continue
            need(module in sources and sources[module]==srcmap.get(module),'current verified dependency differs: '+module)
            closure.add(module);todo.extend(dep for dep in graph[module] if dep.startswith('P196.'))
        need(len(closure)==gate['dependency_closure_modules'] and gate['artifact_report_members'] and re.fullmatch('[0-9a-f]{64}',gate['artifact_zip_sha256']),'artifact/dependency evidence incomplete')
        need(gate['expected_workflow_conclusion']==spec['expected_workflow_conclusion'],'hosted completion boundary differs')
        if spec['expected_workflow_conclusion']=='failure':need(gate['expected_failed_step']==spec['expected_failed_step'],'source-pass/later-failure boundary differs')
        payload=(evidence_dir/(str(spec['artifact_id'])+'.zip')).read_bytes()
        need(digest(payload)==spec['artifact_zip_sha256'],'independently read artifact ZIP differs')
        metadata=json.loads((evidence_dir/(str(run)+'-metadata.json')).read_text())
        mr,mj,ma=[metadata[k] for k in ['run','job','artifact']]
        need(mr['id']==run and mr['status']=='completed' and mr['head_sha']==spec['controller_commit'] and mr['conclusion']==spec['expected_workflow_conclusion'],'artifact run provenance differs')
        need(mj['id']==spec['job_id'] and mj['run_id']==run and mj['conclusion']==spec['expected_workflow_conclusion'],'artifact job provenance differs')
        need(any(v['name']==spec['expected_gate_step'] and v['conclusion']=='success' for v in mj['steps']),'source verification step did not pass')
        if spec['expected_workflow_conclusion']=='failure':need([v['name'] for v in mj['steps'] if v['conclusion']=='failure']==[spec['expected_failed_step']],'retained failure boundary differs')
        need(ma['id']==spec['artifact_id'] and ma['digest']=='sha256:'+digest(payload) and not ma['expired'],'artifact identity differs')
        with zipfile.ZipFile(evidence_dir/(str(spec['artifact_id'])+'.zip')) as z:
            matches=[n for n in z.namelist() if n.endswith('.json') and z.read(n)==report_raw]
            need(matches==[spec['artifact_report_member']],'unique canonical artifact report differs')
            source_receipt_raw=z.read(spec['artifact_source_receipt_member'])
            publication_receipt_raw=z.read(spec['artifact_publication_receipt_member'])
            need(z.namelist().count(spec['artifact_source_receipt_member'])==z.namelist().count(spec['artifact_publication_receipt_member'])==1,'source/publication artifact receipt duplicated or missing')
            need(digest(source_receipt_raw)==spec['artifact_source_receipt_sha256'] and digest(publication_receipt_raw)==spec['artifact_publication_receipt_sha256'],'source/publication artifact receipt hashes differ')
            source_receipt=json.loads(source_receipt_raw);publication_receipt=json.loads(publication_receipt_raw)
            need(source_receipt['commit']==upstream and source_receipt['bootstrap']==spec['controller_commit'] and source_receipt['base']==spec['changed_base'] and source_receipt['main_before_gate']==baseline_source,'canonical source preparation association differs')
            need(source_receipt['tree']==git('rev-parse',upstream+'^{tree}').decode().strip() and source_receipt['parents']==[spec['controller_commit'],baseline_source] and source_receipt['status']=='SOURCE_PREPARED_GATE_NOT_YET_RUN','canonical source preparation identity/history differs')
            need(publication_receipt['status']=='PUSH_SUCCEEDED_READBACK_MATCH' and publication_receipt['commit']==publication_receipt['readback']==upstream and publication_receipt['expected_previous']==baseline_source and publication_receipt['force'] is False and publication_receipt['report_sha256']==digest(report_raw),'canonical source publication association differs')
        need(matches==gate['artifact_report_members'] and matches,'artifact does not contain exact declared report bytes')
        if role=='current':covered.update(selected)
        runs.append(run)
    need(gates[0]['project']=='F86CapStructuralRepair2' and set(gates[0]['added_projects'])==groups and gates[0]['role']=='current' and gates[0]['fresh_replays']==gates[0]['modules']==43 and gates[0]['accepted_keys']==0,'combined current gate must independently replay all43 selected modules')
    added_modules={p[5:-5].replace('/','.') for p in lean_added}
    old_modules={p[5:-5].replace('/','.') for p in old if p.startswith('lean/P196/') and p.endswith('.lean')}
    need(added_modules<=covered and len(covered-added_modules)==10 and covered-added_modules<=old_modules,'combined current gate must cover all33 new modules and exactly10 previously accepted modules')
    need(sum(len(registry[p]['endpoints']) for p in groups)==34,'new endpoint registration count differs')
    need(binding['dependency_review']=={'all_existing_sources_and_contracts_unchanged':True,'selected_dependency_closures_current':True,'previous_binding_remains_immutable':True,'new_group_accepted_keys_match_fresh_replay':True,'current_gate_independently_fresh':True},'dependency summary differs')
    if published_commit:
        need(git('rev-parse','HEAD').decode().strip()==published_commit,'frozen checkout differs')
        need(git('rev-list','--parents','-n','1',published_commit).decode().split()[1:]==[upstream,parent],'final integration parents differ')
    return {'validation':'The published6825-module proof union and passed independent audit are reused only under exact source, contract, verifier and historical-receipt identity. All33 new structural-cap modules are independently bound to one available current canonical artifact containing43 selected fresh kernel replays across11 groups and75 endpoint audits. The selection also contains10 previously covered modules; the exact new contribution is six groups and34 endpoint registrations. Prior unavailable historical sources remain nonparticipating history.','proof_coverage_status':'passed','composition_receipt_sha256':digest(raw),'mathematical_inputs':len(current),'source_tree_sha256':fingerprint,'registry_sha256':registry_sha,'published_baseline_modules':6825,'published_baseline_commit':parent,'published_baseline_audit_sha256':digest(prior_audit_raw),'full_baseline_modules':6458,'current_modules':actual[0],'current_groups':actual[1],'covered_current_modules':actual[0],'covered_current_groups':actual[1],'covered_endpoint_registrations':actual[2],'pending_current_modules':0,'pending_current_groups':0,'pending_endpoint_registrations':0,'ci_runs':previous['ci_runs']+runs,'corroborating_full_verifier':previous['corroborating_full_verifier'],'modified_widthfour_reverse_importers':268,'nonparticipating_historical_source_commits':previous.get('nonparticipating_historical_source_commits',[]),'no_new_compilation_claimed':True}

def audit(root,full_report_path,ci_metadata_path,archive_receipt_path=None,archive_manifest_path=None,published_commit=None):
    from pathlib import Path
    import ast, collections, csv, hashlib, json, subprocess
    ROOT=root
    BASE='83dc1c40f76e8377d287d416f95efc83adcfbbb8'
    def git(*args): return subprocess.check_output(['git','-C',str(ROOT),*args])
    def readj(name): return json.loads((ROOT/name).read_text())
    def rows(name, delimiter=','):
     with (ROOT/name).open(newline='') as f: return list(csv.DictReader(f,delimiter=delimiter))
    def must(condition, message):
     if not condition: raise AssertionError(message)
    outputs={r['path'] for r in rows('docs/catalog/files.csv') if r['kind']=='generated-index'}
    core_outputs={'docs/catalog/projects.json', 'docs/RESEARCH_INDEX.md', 'docs/FILE_INDEX.md', 'docs/catalog/files.csv', 'docs/catalog/sources.json', 'docs/catalog/duplicates.json', 'docs/catalog/endpoints.csv', 'docs/ARCHIVE_CONTENTS.md', 'docs/catalog/summary.json', 'docs/FORMALIZATION_BACKLOG.md', 'docs/catalog/audits.json', 'docs/DRAFT_INDEX.md', 'docs/COMPUTATION_INDEX.md'}
    archive_outputs=outputs&{'docs/catalog/archives.csv','docs/catalog/archives.csv.gz'}
    must(archive_outputs=={'docs/catalog/archives.csv.gz'} and outputs==core_outputs|archive_outputs,'unexpected or duplicate generated catalog outputs')
    must(not (ROOT/'docs/catalog/archives.csv').exists(),'obsolete uncompressed archive catalog retained')
    paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
    must(all((ROOT/p).is_file() for p in paths),'Git-listed current file is absent')
    files=rows('docs/catalog/files.csv'); table={r['path']:r for r in files}
    must(len(table)==len(files),'duplicate current-file catalog rows')
    must(paths==set(table),f'file universe mismatch: missing={sorted(paths-set(table))}, extra={sorted(set(table)-paths)}')
    summary=readj('docs/catalog/summary.json')
    must(summary['all_accounted_files']==len(paths),'summary current-file count')
    source_tree=hashlib.sha256(); source_bytes=0; blobs={}
    for p in sorted(paths):
     r=table[p]; data=(ROOT/p).read_bytes()
     blobs[p]=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
     if p in outputs:
      must(r['sha256']==r['bytes']=='',f'self-hash in generated output {p}')
     else:
      digest=hashlib.sha256(data).hexdigest()
      must(int(r['bytes'])==len(data),f'size mismatch {p}'); must(r['sha256']==digest,f'hash mismatch {p}')
      source_tree.update((p+'\0'+digest+'\0').encode()); source_bytes+=len(data)
     for context in filter(None,r['context_documents'].split(';')):
      must(context in paths,f'missing context {p}: {context}')
    must(source_tree.hexdigest()==summary['source_tree_fingerprint'],'source fingerprint mismatch')
    print(f'PASS all {len(paths)} current files: exact path coverage, content sizes/hashes, source context, aggregate fingerprint; {source_bytes:,} source bytes',flush=True)
    registry=readj('lean/registry.json')['projects']; origins={k:'lean/registry.json' for k in registry}
    for p in sorted((ROOT/'lean/registry.d').glob('*.json')):
     part=json.loads(p.read_text()); must(not(set(part)&set(registry)),f'duplicate registry project {p}')
     registry.update(part); origins.update({k:p.relative_to(ROOT).as_posix() for k in part})
    projects=readj('docs/catalog/projects.json'); catalog={p['name']:p for p in projects}
    must(len(catalog)==len(projects) and set(catalog)==set(registry),'registry group mismatch')
    owners=collections.defaultdict(set); endpoints=collections.defaultdict(set)
    def mp(m): return 'lean/'+m.replace('.','/')+'.lean'
    for name,entry in registry.items():
     p=catalog[name]
     for key in ['scope','roots','modules','endpoints']:
      must(p[key]==entry[key],f'altered registry {name}.{key}')
     for key in ['claims','endpoint_modules','origin']:
      must(p[key]==entry.get(key,[] if key=='claims' else {}),f'altered registry {name}.{key}')
     must(p['registry']==origins[name],f'registry location {name}')
     for m in entry['modules']:
      must(mp(m) in paths,f'missing module {m}'); owners[mp(m)].add(name)
     for m in entry['roots']: must(mp(m) in paths,f'missing root {m}')
     for e in entry['endpoints']: endpoints[e].add(name)
     for d in p['source_documents']: must(d in paths,f'missing source document {d}')
    active={p for p in paths if p.endswith('.lean')}
    must(active==set(owners),'active Lean ownership universe')
    for p in active: must(set(table[p]['registered_projects'].split(';'))==owners[p],f'incomplete Lean ownership {p}')
    eprows=rows('docs/catalog/endpoints.csv'); epidx={r['endpoint']:r for r in eprows}
    must(len(epidx)==len(eprows) and set(epidx)==set(endpoints),'endpoint universe')
    for e,names in endpoints.items():
     r=epidx[e]; must(set(r['registered_projects'].split(';'))==names,f'endpoint owners {e}')
     expected={m for name in names for m in registry[name]['roots']}
     must(set(filter(None,r['entry_modules'].split(';')))==expected,f'endpoint entry modules {e}')
     expected={registry[name]['endpoint_modules'][e] for name in names if e in registry[name].get('endpoint_modules',{})}
     must(set(filter(None,r['declared_definition_modules'].split(';')))==expected,f'endpoint definition modules {e}')
     must(set(r['registries'].split(';'))=={origins[name] for name in names},f'endpoint registries {e}')
    current_counts=readj('docs/audit/concurrent_publication_binding.json')['current_scope']
    must((len(active),len(registry),sum(len(p['endpoints']) for p in registry.values()),len(endpoints))==tuple(current_counts[k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names']),'active registry counts differ from source-bound current CI evidence')
    print(f'PASS all {len(registry)} registry groups, {len(active)} Lean files, {len(endpoints)} unique endpoints; exact roots/modules/scopes/owners preserved',flush=True)
    sources=readj('docs/catalog/sources.json'); src={r['path']:r for r in sources}
    expected={p for p in paths-outputs if Path(p).suffix.lower() in {'.md','.rst','.tex','.pdf','.txt'}}
    must(len(src)==len(sources) and set(src)==expected,'source-document accounting')
    status_paths={p for p,r in table.items() if r['evidence_status']=='source-status-in-sources-json'}
    document_redirects={r['alias'] for r in readj('docs/consolidation.json')['aliases'] if r['kind']=='document-redirect'}
    must(status_paths|document_redirects==set(src),'file/source status pointer mismatch outside explicit document redirects')
    must(not(status_paths&document_redirects),'document redirect incorrectly marked as ordinary source pointer')
    for alias in document_redirects:
     must(table[alias]['evidence_status']=='compatibility-alias-to-canonical-source',f'wrong document redirect classification: {alias}')
    must(dict(collections.Counter(r['status'] for r in sources))==summary['source_status_counts'],'source status summary mismatch')
    for p,r in src.items():
     must(r['source_sha256']==table[p]['sha256'],f'source-record raw byte hash mismatch {p}')
     must(r['status'] and r['classification_basis'],f'unexplained status {p}')
     must(set(r['candidate_projects'])<=set(registry),f'unknown candidate {p}')
     for group in r['origin_mappings']: must(p in catalog[group['project']]['origin_sources'],f'origin mapping {p}')
     if Path(p).suffix!='.pdf':
      text=(ROOT/p).read_text(errors='replace').splitlines()
      for passage in r['scope_and_open_passages']+r['failure_and_correction_passages']:
       must(0<passage['line']<=len(text),f'passage outside file {p}')
    audits=readj('docs/catalog/audits.json'); aid={r['id']:r for r in audits}
    must(len(aid)==len(audits),'duplicate audit ids')
    for r in audits:
     raw=(ROOT/r['audit']).read_text().splitlines()[r['line']-1]
     must(raw.startswith('| '),f'audit row lost {r["id"]}')
     must(r['id']==f'{r["audit"]}:{r["line"]}',f'audit id mismatch {r["id"]}')
     must('registry.d/' not in r['source_label'] and 'registry.json' not in r['source_label'],f'registry inventory misclassified as paper statement: {r["id"]}')
     for p in r['sources']: must(p in src,f'audit unknown source {p}')
    for p,r in src.items():
     for a in r['audit_rows']: must(a['id'] in aid,f'unknown audit row {p}: {a["id"]}')
    for p in ['results/AgentN10UniversalPumpLemma.md','reports/AgentN10UniversalPumpLemma.md']:
     must(src[p]['status']=='documented-formalized-subset',f'N10 overclaim {p}')
    print(f'PASS all {len(sources)} paper/report/checkpoint/guide sources and {len(audits)} statement-audit rows accounted for; N10 scope remains partial',flush=True)
    baseline=rows('docs/audit/original-tree.tsv','\t'); baseidx={r['original_path']:r for r in baseline}
    actual={}
    for item in git('ls-tree','-rz','--full-tree',BASE).split(b'\0'):
     if not item: continue
     meta,name=item.split(b'\t',1); mode,kind,oid=meta.decode().split(); must(kind=='blob','nonfile baseline entry')
     actual[name.decode()]=(mode,oid)
    must(len(baseidx)==len(baseline) and set(baseidx)==set(actual),'baseline file universe')
    for p,r in baseidx.items(): must((r['git_mode'],r['git_blob_sha1'])==actual[p],f'baseline identity {p}')
    object_ids=sorted({oid for mode,oid in actual.values()})
    object_checks=subprocess.check_output(['git','-C',str(ROOT),'cat-file','--batch-check=%(objectname) %(objecttype) %(objectsize)'],input=('\n'.join(object_ids)+'\n').encode()).decode().splitlines()
    must(len(object_checks)==len(object_ids),'original object availability count')
    for oid,line in zip(object_ids,object_checks):
     fields=line.split();must(len(fields)==3 and fields[:2]==[oid,'blob'],f'original Git blob unavailable: {oid}')
    receipt=readj('docs/audit/preservation_changes.json'); edits={r['path']:r for r in receipt['changes']}; changed=set(); moved=0
    must({m['original_prefix']:m['current_prefix'] for m in receipt['path_mappings']}=={'chain_hunt_2026-11-11/':'calculation/chain_hunt_2026-11-11/'},'unexpected explicit move map')
    mapped_targets=set()
    for p,r in baseidx.items():
     q=p
     for mapping in receipt['path_mappings']:
      if p.startswith(mapping['original_prefix']):
       q=mapping['current_prefix']+p[len(mapping['original_prefix']):]; moved+=1
       must(p not in paths,f'moved source duplicated {p}')
     must(q not in mapped_targets,f'original mapping is not one-to-one: {q}');mapped_targets.add(q)
     must(q in paths,f'original missing {q}')
     raw=(ROOT/q).read_bytes(); blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
     if blob!=r['git_blob_sha1']:
      changed.add(p); must(p in edits,f'unreviewed change {p}')
      must(edits[p]['current_sha256']==hashlib.sha256(raw).hexdigest(),f'changed source receipt mismatch {p}')
      must(edits[p]['original_git_blob']==r['git_blob_sha1'],f'changed source original mismatch {p}')
      must(edits[p]['current_path']==q and edits[p]['reason'],f'change provenance {p}')
    must(changed==set(edits),'stale change receipts')
    must(len(baseline)==13375 and moved==91,'expected 13375 original paths and 91 one-to-one moves')
    must(receipt['baseline_commit']==BASE,'unexpected preservation baseline')
    must(hashlib.sha256((ROOT/'docs/audit/original-tree.tsv').read_bytes()).hexdigest()==receipt['baseline_manifest_sha256'],'original manifest hash mismatch')
    canonicalized=receipt.get('canonicalized_duplicates',[])
    must(len(canonicalized)==25,'expected 25 canonicalized duplicate compatibility paths')
    aliases={r['alias']:r for r in readj('docs/consolidation.json')['aliases']}
    must({d['redirect'] for d in canonicalized}==set(aliases),'duplicate preservation/consolidation manifests differ')
    for d in canonicalized:
     must(table[d['canonical']]['sha256']==d['original_sha256'],'canonical duplicate payload changed')
     must(d['redirect'] in paths,'canonical duplicate redirect absent')
     a=aliases[d['redirect']]
     must(a['canonical']==d['canonical'] and a['original_sha256']==d['original_sha256'] and a['kind']==d['kind'],'canonical duplicate manifest association mismatch')
     must(table[d['redirect']]['canonical_alias']==d['canonical'],'file catalog canonical alias differs')
    preserved=receipt.get('preserved_originals',[])
    must(len({r['original_path'] for r in preserved})==len(preserved),'duplicate preserved-original records')
    for r in preserved:
     original=r['original_path']; target=r['preserved_at']; blob=r['original_git_blob']
     must(original in baseidx and blob==baseidx[original]['git_blob_sha1'],'preserved original does not match baseline Git identity')
     must(target in paths,'preserved-original bytes absent')
     raw=(ROOT/target).read_bytes()
     must(raw==git('cat-file','blob',blob),'preserved original is not byte-identical to its Git object')
     must(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==blob,'preserved original Git hash differs')
    print(f'PASS {len(baseline)} baseline Git identities, {moved} exact rename mappings, {len(changed)} reviewed edits; no original research omitted',flush=True)
    active_evidence=check_active_evidence(ROOT,paths,blobs,registry,full_report_path,ci_metadata_path,published_commit)
    print(f'PASS exact current proof-coverage boundary: {active_evidence["covered_current_modules"]} completed modules, {active_evidence.get("pending_current_modules", 0)} modules pending; {active_evidence["mathematical_inputs"]} inputs identified',flush=True)
    archive_evidence=reuse_archive_crosscheck(ROOT,paths,table,blobs,archive_receipt_path,archive_manifest_path) if archive_receipt_path else check_archives(ROOT,paths,table)
    print(f'PASS independent archive integrity coverage: {archive_evidence["archives"]} archives, {archive_evidence["members_including_directories"]} storage entries; {archive_evidence.get("validation","freshly streamed payload hashes")}',flush=True)
    py=[p for p in sorted(paths) if p.endswith('.py')]
    for p in py: ast.parse((ROOT/p).read_bytes(),filename=p)
    print(f'PASS Python syntax for all {len(py)} current Python sources',flush=True)
    must(not(ROOT/'tools/audit_references.py').exists(),'duplicate reference CLI')
    must(not(ROOT/'docs/research').exists(),'duplicate draft catalog installed')
    print('PASS one canonical catalog and one canonical reference CLI',flush=True)
    final_paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
    must(final_paths==paths,'file universe changed during independent audit')
    for p in sorted(paths):
     data=(ROOT/p).read_bytes()
     must(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==blobs[p],f'file bytes changed during independent audit: {p}')
    final_tree=expected_git_tree(ROOT,paths,blobs)
    if published_commit:must(final_tree==git('rev-parse',published_commit+'^{tree}').decode().strip(),'working bytes differ from the immutable published tree')
    print(f'PASS independent Git tree reconstruction: {final_tree}',flush=True)
    return {'files':len(paths),'nongenerated_hashes_checked':len(paths-outputs),'sources':len(sources),'source_raw_hashes_checked':len(sources),'lean':len(active),'groups':len(registry),'endpoint_registrations':sum(len(p['endpoints']) for p in registry.values()),'unique_endpoints':len(endpoints),'audit_rows':len(audits),'baseline_files':len(baseline),'moves':moved,'reviewed_edits':len(changed),'python_sources':len(py),'source_bytes':source_bytes,'generated_indexes':len(outputs),'preserved_originals':len(preserved),'canonicalized_duplicates':len(canonicalized),'document_redirect_sources':len(document_redirects),'active_evidence_binding':active_evidence,'archive_crosscheck':archive_evidence,'expected_git_tree':final_tree,'source_tree_fingerprint':source_tree.hexdigest()}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=Path('/tmp/p196_integrate_7c962da3eee9'))
    parser.add_argument('--output',type=Path,default=Path('/tmp/p196_recovery_audit_7c962da3eee9/independent_final_audit.json'))
    parser.add_argument('--full-ci-report',type=Path,default=Path('/tmp/p196_f022_active_verification.json'))
    parser.add_argument('--catalog-frozen',action='store_true',required=True)
    parser.add_argument('--ci-metadata',type=Path,default=Path('/tmp/p196_recovery_audit_7c962da3eee9/latest_ci_meta.json'))
    parser.add_argument('--reuse-archive-audit',type=Path)
    parser.add_argument('--reuse-archive-manifest',type=Path)
    parser.add_argument('--published-commit',help='Exact immutable publication commit; require checkout, parent, proof-input identity and full reconstructed tree equality.')
    parser.add_argument('--frozen-local-commit',help='Exact unpushed local snapshot; validate identity without claiming remote publication.')
    args=parser.parse_args()
    if bool(args.reuse_archive_audit)!=bool(args.reuse_archive_manifest): parser.error('Both archive reuse files are required together')
    root,output=args.root.resolve(),args.output.resolve()
    if output==root or output.is_relative_to(root):
        parser.error('The report must stay outside the repository')
    started=datetime.now(timezone.utc).isoformat()
    clock=time.monotonic()
    log=io.StringIO()
    counts=None
    errors=[]
    with redirect_stdout(log):
        try:
            counts=audit(root,args.full_ci_report.resolve(),args.ci_metadata.resolve(),args.reuse_archive_audit.resolve() if args.reuse_archive_audit else None,args.reuse_archive_manifest.resolve() if args.reuse_archive_manifest else None,args.published_commit or args.frozen_local_commit)
        except Exception as error:
            errors.append({'type':type(error).__name__,'message':str(error)})
    report={'status':'failed' if errors else 'passed','root':str(root),'published_commit':args.published_commit,'frozen_local_commit':args.frozen_local_commit,'started_utc':started,
        'finished_utc':datetime.now(timezone.utc).isoformat(),'elapsed_seconds':round(time.monotonic()-clock,3),
        'independence':'Raw Git metadata, registry JSON, catalog data and working bytes; no repository implementation imported.',
        'scope':'Whole file/registry/source/preservation reconciliation, independent archive payload hashes or exact immutable-input reuse of the pinned passed payload audit, completed-CI input binding with independently reconciled exact-source additions, and Git tree reconstruction; Python syntax only; no Lean execution or new proof verification.',
        'counts':counts,'completed_phase_messages':log.getvalue().splitlines(),'errors':errors}
    output.parent.mkdir(parents=True,exist_ok=True)
    tmp=output.with_suffix(output.suffix+'.tmp')
    tmp.write_text(json.dumps(report,indent=2)+'\n')
    os.replace(tmp,output)
    print(json.dumps({'status':report['status'],'counts':counts,'errors':errors,'report':str(output)},indent=2))
    return 1 if errors else 0


if __name__=='__main__':
    raise SystemExit(main())
