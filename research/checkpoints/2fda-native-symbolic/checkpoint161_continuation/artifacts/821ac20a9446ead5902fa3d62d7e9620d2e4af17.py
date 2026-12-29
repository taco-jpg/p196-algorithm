#!/usr/bin/env python3
"""Restore exactly eleven already-accepted source/object pairs; execute no proof."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,re,stat,traceback,zipfile

ROOT=Path('/dev/shm/p196-orbit-ninezero-recovery161')
CONFIG=ROOT/'controls/configuration.json'
REPORT=ROOT/'parent-materialization-attempt001.json'
PARENTS=ROOT/'parents'
def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def file_pin(p):
    n=p.stat().st_size
    a=hashlib.sha1(b'blob '+str(n).encode()+b'\0');b=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(1048576),b''):a.update(chunk);b.update(chunk)
    return {'blob':a.hexdigest(),'sha256':b.hexdigest(),'bytes':n}
def save(state):
    REPORT.write_text(json.dumps(state,indent=2)+'\n')
def read_exact(path,expected):
    p=Path(path)
    assert p.is_file() and not p.is_symlink(),str(p)
    b=p.read_bytes()
    assert pin(b)==expected,{'path':str(p),'expected':expected,'observed':pin(b)}
    return b
def write_exact(path,b,expected):
    assert pin(b)==expected
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:f.write(b)
    path.chmod(0o444)
    assert pin(path.read_bytes())==expected
def main():
    assert not REPORT.exists() and not PARENTS.exists(), 'Immutable materialization attempt already exists.'
    cfg=json.loads(CONFIG.read_bytes())
    assert cfg['root']==str(ROOT)
    assert len(cfg['parent_rows'])==11
    modules=[r['module'] for r in cfg['parent_rows']]
    assert len(set(modules))==11 and cfg['candidate']['module'] not in modules
    state={'schema':'p196.orbit.ninezero-cache-recovery.parent-materialization.v1',
           'status':'RUNNING','configuration':pin(CONFIG.read_bytes()),
           'materializer':pin(Path(__file__).read_bytes()),
           'parent_map':cfg['parent_map'],'candidate':cfg['candidate'],
           'rows':[],'archive_identities':{},'opaque_restore_ledger':[],
           'operations':{'exact_raw_file_copies':0,'zip_stored_raw_copies':0,
                         'existing_opaque_restores':0,'source_copies':0,
                         'provider_compilations':0,'provider_replays':0,
                         'new_object_encodings':0,'target_compilations':0},
           'new_mathematical_credit':0,
           'execution_boundary':'Target cache recovery remains unstarted and requires Root reserved slot.'}
    save(state)
    try:
        PARENTS.mkdir()
        done=set()
        for r in cfg['parent_rows']:
            assert all(n in done or n=='Std' for n in r['imports'])
            src=read_exact(r['source_provider']['path'],r['source'])
            imports=re.findall(r'^import\s+(\S+)\s*$',src.decode('utf-8'),re.M)
            assert imports==r['imports'],{'module':r['module'],'imports':imports}
            prov=r['object_provider']
            origin={'kind':prov['kind']}
            if prov['kind']=='EXACT_RAW_FILE_COPY':
                raw=read_exact(prov['path'],r['object'])
                origin['path']=prov['path']
                state['operations']['exact_raw_file_copies']+=1
            elif prov['kind']=='ZIP_STORED_RAW_COPY':
                ap=Path(prov['archive'])
                if str(ap) not in state['archive_identities']:
                    state['archive_identities'][str(ap)]=file_pin(ap)
                with zipfile.ZipFile(ap) as z:
                    item=z.getinfo(prov['member'])
                    assert item.compress_type==zipfile.ZIP_STORED
                    assert item.file_size==r['object']['bytes']
                    raw=z.read(item)
                    assert pin(raw)==r['object']
                    origin.update({'archive':str(ap),'archive_identity':state['archive_identities'][str(ap)],
                                   'member':prov['member'],'compression_method':'ZIP_STORED',
                                   'crc32':item.CRC,'object_codec_invocations':0})
                state['operations']['zip_stored_raw_copies']+=1
            elif prov['kind']=='EXISTING_OPAQUE_RESTORE':
                wire=read_exact(prov['path'],prov['transport'])
                assert wire.endswith(b'\n') and b'\n' not in wire[:-1] and b'\r' not in wire
                ledger={'module':r['module'],'transport':prov['transport'],
                        'manifest':prov['manifest'],'expected_object':r['object'],
                        'state':'RESERVED_BEFORE_EXISTING_TRANSPORT_DECODE','decode_invocations':0}
                state['opaque_restore_ledger'].append(ledger);save(state)
                compressed=base64.b64decode(wire[:-1],validate=True)
                assert compressed[:2]==b'\x1f\x8b' and compressed[4:8]==b'\0\0\0\0'
                ledger['decode_invocations']=1;save(state)
                with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as z:
                    raw=z.read(r['object']['bytes']+1)
                    assert len(raw)==r['object']['bytes'] and z.read(1)==b''
                assert pin(raw)==r['object']
                ledger.update({'state':'PASS_EXACT_EXISTING_OBJECT_RESTORED',
                               'observed_object':pin(raw),'compressed_bytes':len(compressed)})
                state['operations']['existing_opaque_restores']+=1
                origin.update({'path':prov['path'],'transport':prov['transport'],
                               'manifest':prov['manifest'],'codec':'base64 ASCII plus LF then gzip',
                               'decode_invocations':1,'object_encoding_invocations':0})
                save(state)
            else:
                raise AssertionError(prov['kind'])
            assert pin(raw)==r['object']
            rel=r['module'].replace('.','/')
            sp=PARENTS/'sources'/(rel+'.lean');op=PARENTS/'lib'/(rel+'.olean')
            write_exact(sp,src,r['source']);write_exact(op,raw,r['object'])
            state['operations']['source_copies']+=1
            state['rows'].append({'module':r['module'],'imports':imports,
                                  'source':r['source'],'object':r['object'],
                                  'source_path':str(sp),'object_path':str(op),
                                  'source_origin':r['source_provider'],'object_origin':origin,
                                  'source_mode':'0444','object_mode':'0444'})
            done.add(r['module']);save(state)
        assert len(state['rows'])==11
        project=[[r['module'],n] for r in state['rows'] for n in r['imports'] if n!='Std']
        standard=[[r['module'],n] for r in state['rows'] for n in r['imports'] if n=='Std']
        assert project==cfg['project_edges'] and standard==cfg['standard_edges']
        assert len(project)==10 and len(standard)==1
        expected_sources={Path(r['source_path']) for r in state['rows']}
        expected_objects={Path(r['object_path']) for r in state['rows']}
        assert set((PARENTS/'sources').rglob('*.lean'))==expected_sources
        assert set((PARENTS/'lib').rglob('*.olean'))==expected_objects
        raw=read_exact(cfg['candidate']['source_path'],cfg['candidate']['source'])
        ci=re.findall(r'^import\s+(\S+)\s*$',raw.decode('utf-8'),re.M)
        assert ci==['P196.Actual196OneGrowthFirstHitNineNinePredecessors']
        assert all(n in done for n in ci)
        assert state['operations']=={'exact_raw_file_copies':4,'zip_stored_raw_copies':5,
              'existing_opaque_restores':2,'source_copies':11,'provider_compilations':0,
              'provider_replays':0,'new_object_encodings':0,'target_compilations':0}
        for p in sorted(PARENTS.rglob('*'),key=lambda p:len(p.parts),reverse=True):
            if p.is_dir():p.chmod(0o555)
        PARENTS.chmod(0o555)
        state.update({'status':'PASS_EXACT_ELEVEN_PARENT_MATERIALIZATION_ZERO_TARGET_INVOCATIONS',
                      'project_edges':project,'standard_edges':standard,
                      'candidate_imports':ci,'parent_pairs':11,
                      'source_bytes':sum(r['source']['bytes'] for r in state['rows']),
                      'object_bytes':sum(r['object']['bytes'] for r in state['rows']),
                      'complete_inventory_paths':sorted(str(p) for p in expected_sources|expected_objects)})
    except BaseException as exc:
        state.update({'status':'FAILED_MATERIALIZATION','exception':{
            'type':type(exc).__name__,'message':str(exc),'traceback':traceback.format_exc()}})
        raise
    finally:
        save(state)
        if state['status'].startswith('PASS_'):REPORT.chmod(0o444)
        print(json.dumps({'status':state['status'],'report':str(REPORT),
                          'report_identity':pin(REPORT.read_bytes()),'operations':state['operations'],
                          'exception':state.get('exception')}),flush=True)
if __name__=='__main__':main()
