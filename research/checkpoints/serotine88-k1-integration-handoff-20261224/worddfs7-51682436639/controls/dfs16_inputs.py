"""Bind the actual accepted DFS16 carrier; never rebuild or replay this dependency."""
from pathlib import Path
import json,re,zipfile,shutil
from runtime_inputs import check
from word40_final_inputs import need,h
from word_reuse import axioms,ALLOWED,FLAGS
MODULE='P196.K1WindowRetention.DFS'
ARCHIVE_SHA='22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe'
SOURCE_SHA='257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21'
OBJECT_SHA='14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d'
def require_binding(config):
    s=config['dfs16'];p=config['archives']['dfs16']
    need(s['status']=='ACTUAL_ACCEPTED_DFS16_CARRIER','DFS16 acceptance is not bound')
    need(s['source_sha256']==SOURCE_SHA and s['object_sha256']==OBJECT_SHA,'Wrong accepted DFS16 pair')
    need(p['kind']=='artifact' and p['format']=='zip' and p['artifact_id']==17804753805 and p['run_id']==51677622413 and p['source_commit']=='333b8fefd1a37f79904b29818e2e9badc1c08b88' and p['sha256']==ARCHIVE_SHA,'Wrong accepted DFS16 provider')
    return s
def inspect_dfs16(archive,config,prior):
    s=require_binding(config);archive=Path(archive);check(archive,ARCHIVE_SHA)
    need(archive.stat().st_size==5832980,'DFS16 archive size differs')
    with zipfile.ZipFile(archive) as z:
        need(len(z.namelist())==64 and len(set(z.namelist()))==64,'DFS16 original member inventory differs')
        for n,want in s['evidence_hashes'].items():need(h(z.read(n))==want,'DFS16 original evidence differs: '+n)
        r=json.loads(z.read('target/strict-object-verification.json'))
        need(r['status']=='passed' and r['module']==MODULE and r['source_commit']=='333b8fefd1a37f79904b29818e2e9badc1c08b88','DFS16 acceptance identity differs')
        need(r['source_sha256']==SOURCE_SHA and r['object_sha256']==r['replayed_object_sha256']==OBJECT_SHA and r['object_bytes']==509440,'DFS16 same-object binding differs')
        need(r['compiler_sha256']==config['runtime']['lean_sha256'] and r['checker_sha256']==config['runtime']['checker_sha256'],'DFS16 original compiler/checker differs')
        need(r['accepted_imports']==6 and r['accepted_dependency_compilations']==r['accepted_dependency_replays']==0,'DFS16 original dependency scope differs')
        need(all(r[k] is True for k in ['same_object_replayed','source_unchanged','audit_unchanged','accepted_imports_unchanged']),'DFS16 final integrity did not pass')
        need(r['import_pairs_before']==r['import_pairs_after'],'DFS16 original six-pair context changed')
        for m,pair in r['import_pairs_before'].items():
            need(m in prior['sources'] and pair['source_sha256']==prior['sources'][m] and pair['object_sha256']==prior['objects'][m],'DFS16 context is incompatible with Word40: '+m)
            stem=m.replace('.','/');a=z.read('payload/sources/'+stem+'.lean');b=z.read('payload/lib/'+stem+'.olean')
            need(h(a)==pair['source_sha256'] and h(b)==pair['object_sha256'] and len(a)==pair['source_bytes'] and len(b)==pair['object_bytes'],'DFS16 original dependency bytes differ')
        stem=MODULE.replace('.','/');source=z.read('payload/sources/'+stem+'.lean');object_bytes=z.read('payload/lib/'+stem+'.olean')
        need(h(source)==SOURCE_SHA and h(object_bytes)==OBJECT_SHA and len(object_bytes)==509440,'Accepted DFS16 payload differs')
        need(re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.decode())==['P196.K1WindowRetention.Horizon','Init.Data.UInt.Lemmas'],'DFS16 imports differ')
        audit=z.read('target/AuditTarget.lean').decode()
        need(h(audit.encode())==r['audit_sha256']=='f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a','Actual DFS16 full expected-type audit differs')
        expected=s['endpoints']
        need(len(expected)==16 and r['endpoints']==expected and r['endpoint_count']==16 and len(re.findall(r'(?m)^example\b',audit))==16,'DFS16 full contract count differs')
        need(re.findall(r'(?m)^#print axioms\s+(\S+)',audit)==expected,'DFS16 exact axiom requests differ')
        labels=['strict-compile','official-same-object-replay','imported-types-and-axioms']
        need([x['label'] for x in r['actions']]==labels,'DFS16 original three-stage order differs')
        for a,label in zip(r['actions'],labels):
            need(json.loads(z.read('target/'+label+'.json'))==a,'DFS16 action receipt differs')
            need(a['status']=='passed' and a['passed'] is True and a['exit_code']==0 and a['wall_timeout'] is False,'An original DFS16 stage failed')
            need(a['command']==s['original_commands'][label],'DFS16 original command changed')
            need(a['address_space_bytes']==4*1024**3 and a['wall_seconds_limit']==1200 and a['stack_bytes']==64*1024**2 and len(a['cpu_affinity'])==1 and a['LEAN_NUM_THREADS']=='1','DFS16 original resource record changed')
            raw=z.read('target/'+label+'.log').decode()
            need(h(raw.encode())==a['log_sha256'] and not re.search(r'\b(?:warning|error):',raw),'DFS16 original log differs')
            if label!='official-same-object-replay':
                need(a['command'][1:1+len(FLAGS)]==FLAGS,'DFS16 strict flags differ')
                observed=axioms(raw)
                need(set(observed)==set(expected) and all(set(v)<=ALLOWED for v in observed.values()),'DFS16 sixteen axiom reports differ')
                need(observed==r['compile_axioms' if label=='strict-compile' else 'imported_axioms'],'DFS16 axiom record mismatch')
            else:need(a['command'][-1]==MODULE and len(a['command'])==2,'DFS16 original official replay command differs')
        need(r['norm_original_warning_as_error'] is False and r['p196_resolution_claim'] is False,'Historical qualification or scope changed')
        return {'status':'ACTUAL_ACCEPTED_DFS16_VALIDATED_NO_NATIVE','module':MODULE,'source_sha256':SOURCE_SHA,'object_sha256':OBJECT_SHA,'original_import_pairs':r['import_pairs_before'],'original_receipt_sha256':h(z.read('target/strict-object-verification.json')),'dependency_compilations':0,'dependency_replays':0,'original_resource_policy':'Four GiB / 1200 seconds; retained as historical evidence, not substituted for the new target policy'}
def install_dfs16(inputs,config,prior,work,out):
    s=require_binding(config);archive=inputs.archive('dfs16');report=inspect_dfs16(archive,config,prior)
    origin=out/'accepted-dfs16';origin.mkdir(exist_ok=False);shutil.copyfile(archive,origin/'original_artifact.zip')
    with zipfile.ZipFile(archive) as z:
        stem=MODULE.replace('.','/')
        for suffix,member in [('.lean','payload/sources/'+stem+'.lean'),('.olean','payload/lib/'+stem+'.olean')]:
            raw=z.read(member)
            for dst in [work/(stem+suffix),out/('sources' if suffix=='.lean' else 'objects')/(stem+('.lean.txt' if suffix=='.lean' else suffix))]:
                dst.parent.mkdir(parents=True,exist_ok=True)
                with dst.open('xb') as stream:stream.write(raw)
        for n in s['evidence_hashes']:
            dst=origin/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(z.read(n))
    (out/'dfs16-dependency-bindings.json').write_text(json.dumps(report,indent=2)+'\n');return report
