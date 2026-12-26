"""Package existing successful certificates and all original attempts; no execution."""
from pathlib import Path
import base64
import gzip
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'packet'

def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def jb(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False)+'\n').encode()

def save(name, raw):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
    return pin(raw)

def declarations(text):
    heads = list(re.finditer(r'(?m)^(?:(private) )?(def|theorem) ([A-Za-z0-9_]+)', text))
    result = []
    for i, head in enumerate(heads):
        end = heads[i+1].start() if i+1 < len(heads) else len(text)
        full = text[head.start():end]
        full = re.split(r'(?m)^#print|^end ', full)[0].rstrip()+'\n'
        split = full.index(':=')
        statement = full[:split].rstrip()+'\n'
        body = full[split:]
        result.append({'name': head.group(3), 'kind': head.group(2),
            'private': bool(head.group(1)), 'full_declaration': pin(full.encode()),
            'statement': pin(statement.encode()), 'body': pin(body.encode())})
    return result

def main():
    if OUT.exists():
        raise RuntimeError('Completed packet already exists; do not overwrite')
    names = ['Terminal29N12BadElevenStep'+str(s) for s in range(29,36)]
    names += ['Terminal29N12BadElevenPhase36Support']
    selected = {}
    for name in names:
        passed = []
        for path in ROOT.glob(name+'.attempt-*.run.json'):
            row = json.loads(path.read_bytes())
            if row['exit_code'] == 0:
                passed.append((path,row))
        if len(passed) != 1:
            raise RuntimeError('Exactly one successful original required: '+name)
        selected[name] = passed[0]
    OUT.mkdir()
    data_path = ROOT.parent/'cp99_root/N12_EXTRA_BAD_VK_LEVELS.json'
    data = json.loads(data_path.read_bytes())
    save('SAVED_LEVELS.json',data_path.read_bytes())
    identities, executions, objects, partition_checks, endpoints = {}, {}, {}, [], []
    for name, (run_path,row) in selected.items():
        source = ROOT/'src/P196/W20ScalarT240'/(name+'.lean')
        raw = source.read_bytes()
        if pin(raw) != row['source_before'] or row['source_before'] != row['source_after']:
            raise RuntimeError('Current source differs from successful original')
        save('sources/'+name+'.lean.txt',raw)
        text=raw.decode(); decls=declarations(text)
        identities[name]={'source':pin(raw),'declarations':decls}
        for d in decls:
            if d['kind']=='theorem' and not d['private']:
                endpoints.append({'module':'P196.W20ScalarT240.'+name,**d})
        log = ROOT/(run_path.name.removesuffix('.run.json')+'.stdout')
        logtext=log.read_text()
        if 'sorryAx' in logtext or 'error:' in logtext:
            raise RuntimeError('Successful evidence contains an error or sorryAx')
        if name.endswith('Support'):
            expected_parts=0
        else:
            s=int(name[-2:])
            pieces=[json.loads(m.group(1)) for m in re.finditer(r'(?m)^private def piece\d+ : List \(List Nat\) := (\[.*\])$',text)]
            flattened=[q for part in pieces for q in part]
            if flattened != data['levels'][str(s)] or any(len(part)>8 for part in pieces):
                raise RuntimeError('Saved complete list partition differs')
            expected_parts=len(pieces)
            if logtext.count('does not depend on any axioms') != expected_parts:
                raise RuntimeError('Finite axiom log count differs')
            partition_checks.append({'phase':s,'complete_saved_list_exact':True,
                'states':len(flattened),'pieces':expected_parts,'all_chunks_at_most8':True})
        executions[name]={'record':pin(run_path.read_bytes()),'record_path':'execution/'+run_path.name,
            'elapsed_seconds':row['elapsed_seconds'],'source':row['source_before'],
            'stdout':row['stdout'],'stderr':row['stderr'],'object':row['object'],
            'finite_piece_axioms':[],'public_observed_axioms':['propext'],
            'qualification':row['distribution_provenance']}
        obj=Path(row['object_path']).read_bytes()
        if pin(obj)!=row['object']:
            raise RuntimeError('Original object bytes differ')
        compressed=gzip.compress(obj,mtime=0)
        if gzip.decompress(compressed)!=obj:
            raise RuntimeError('Object transport round trip differs')
        gz_name='objects/'+name+'.olean.gz'
        gz_pin=save(gz_name,compressed)
        envelope={'schema':'p196-original-lean-object-gzip-envelope-v1','module':row['module'],
            'source':row['source_before'],'original_object':row['object'],'gzip':gz_pin,
            'encoding':'base64-gzip','content':base64.b64encode(compressed).decode(),
            'run':pin(run_path.read_bytes()),'qualification':row['distribution_provenance'],
            'official_acceptance':False,'ledger_adoption':False}
        en_name='objects/'+name+'.olean.gz.base64.json'
        en_pin=save(en_name,jb(envelope))
        objects[name]={'original':row['object'],'gzip':{'path':gz_name,**gz_pin},
            'envelope':{'path':en_name,**en_pin},'raw_original_local_path':row['object_path']}
    for path in sorted(ROOT.glob('*.attempt-*')):
        if not path.is_file():continue
        relative='execution/'+path.name+('.txt' if path.suffix=='.lean' else '')
        save(relative,path.read_bytes())
    for folder in ['history','phase29-attempt02-progress']:
        for path in sorted((ROOT/folder).rglob('*')):
            if path.is_file():save(path.relative_to(ROOT).as_posix(),path.read_bytes())
    for name in ['SOURCE_CONSTRUCTION.json','APPEND_ASSOCIATION_CORRECTION.json',
                 'PHASE29_PROGRESS_DIAGNOSTIC.json','IMPORT_SCOPE_RECOVERY.json',
                 'PROGRESS_HANDOFF.json','prepare_sources.py','run_new_module.py',
                 'run_import_scope.py','package_completed.py']:
        path=ROOT/name
        if not path.is_file():raise RuntimeError('Missing original record '+name)
        save('history/'+name,path.read_bytes())
    save('HELPER_IDENTITY.json',jb({'schema':'p196-tree-certificate-complete-identities-v1',
        'normalization':'Each complete top-level def/theorem through its last body line; print commands excluded; one trailing LF.',
        'modules':identities,'complete_saved_partition_checks':partition_checks,
        'new_state_enumerations':0,'copied_old_proofs':0}))
    save('EXECUTIONS.json',jb({'schema':'p196-tree-certificate-retained-executions-v1',
        'successful_originals':executions,'objects':objects,'successful_target_repeats':0,
        'dependency_compiles':0,'old_foundation_replays':0,'official_acceptance':False,
        'unresolved_import_only_diagnostic':'UNKNOWN_NO_RETRY; all saved records retained',
        'phase29_original_failures':['SIG9; cause UNESTABLISHED','All28 finite pieces passed; final append association failed']}))
    save('REGISTRY.preview.json',jb({'schema':'p196-source-only-registry-preview-v1',
        'public_endpoints':endpoints,'canonical_registry_changed':False}))
    save('ARGUMENT.md',('''# Exact saved N12 tree transitions, phases29 through35

Status: QUALIFIED_LOCAL_PASS; independent source review pending; official replay pending.

Each phase uses the complete original saved source list, partitioned into contiguous pieces of at most8 states. Every piece proves the exact treeStepClaim by `unfold treeStepClaim; decide +kernel`. The original retained balanced-tree definitions and append_step theorem are reused unchanged. No new state enumeration or dependency compilation occurs.

The final phase35 certificate has the original phase36 target guard and empty destination tree. These transition certificates alone are conditional local implications; the separate parent-owned actual-row bridge supplies original caps, actual membership, and later guards.

The initial phase29 invocation ended with signal9 and no object; its cause is unestablished. The separate import-only diagnostic remains UNKNOWN and was not retried. A materially instrumented preparation checked all28 finite pieces, then exposed a left-versus-right append association error. The exact final proof-expression correction is retained for all seven prepared files. Statements, state lists, finite proof bodies, and limits are unchanged. All original failures and progress files are included.

All seven phase modules and the new aggregate have one successful original invocation each. Individual finite pieces report no axioms; public assembly reports only propext. The reported Lean4.19 distribution remains unauthenticated, and these qualified local results do not constitute official acceptance, ledger adoption, or replay.
''').encode())
    files={p.relative_to(OUT).as_posix():pin(p.read_bytes()) for p in sorted(OUT.rglob('*')) if p.is_file()}
    manifest={'schema':'p196-n12-bad-eleven-late-half-packet-v1',
        'status':'QUALIFIED_LOCAL_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING',
        'modules':{k:v['source'] for k,v in identities.items()},'public_endpoint_count':len(endpoints),
        'finite_piece_count':sum(x['pieces'] for x in partition_checks),
        'saved_data':pin(data_path.read_bytes()),'files':files,'original_objects':objects,
        'independent_source_review':None,'official_acceptance':False,'ledger_adoption':False,
        'publication':'LOCAL_FROZEN; remote creation/readback must be recorded separately'}
    mp=save('MANIFEST.json',jb(manifest))
    index={'schema':'p196-local-complete-packet-index-v1','manifest':mp,
        'files':{**files,'MANIFEST.json':mp},'local_root':str(OUT),'remote_publication_claimed':False}
    ip=save('PACKAGE_INDEX.json',jb(index))
    print(json.dumps({'manifest':mp,'index':ip,'files':len(files),'public_endpoints':len(endpoints),
        'finite_pieces':manifest['finite_piece_count'],'objects':len(objects),'local_root':str(OUT)}))

if __name__=='__main__':
    main()
