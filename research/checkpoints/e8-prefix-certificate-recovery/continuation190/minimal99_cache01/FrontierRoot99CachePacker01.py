from pathlib import Path
import ast,base64,hashlib,json,re,shutil,traceback,zlib
from collections import OrderedDict

ROOT=Path(__file__).resolve().parent
PRIOR=ROOT.parent/'frontier-d6-restore-cache01'
BLOCK_LIMIT=8388608
CARRIER_LIMIT=3500000
CONTROLLER={'git_blob':'d5ab6d62f4e8a7c3d14a81453f842ae930eeef33','bytes':37966,'sha256':'1b0952e49f482ccf72229289d3ed61adbd4eab0fcac0a7ffc380272dceac40bc'}
PRIOR_INDEX={'git_blob':'17ca45fd266847c31d91c9a8bfbaf1d66f909c3f','bytes':392136,'sha256':'987d07e38a4ef7e0071812259ef3fad9ad461d89174aefef77bc9856ba191951'}
RESTORE={'git_blob':'31c98c570e90093b0c75967a453ed8a78121e4a0','bytes':69788,'sha256':'dfd7dc82feb91eebe2abc21663b60b9e5f5b2c80815ea7692e04699881d40e74'}

def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def save(p,v):
    p.write_text(json.dumps(v,indent=2)+'\n')

def want(p):
    return {k:p[k] for k in ('git_blob','bytes','sha256')}

def main():
    restore_raw=(ROOT/'restore99.json').read_bytes()
    prior_raw=(PRIOR/'cache514/CACHE_INDEX.json').read_bytes()
    source=(PRIOR/'controller.cache-candidate02.py').read_text()
    assert pin(restore_raw)==RESTORE and pin(prior_raw)==PRIOR_INDEX and pin(source.encode())==CONTROLLER
    restore=json.loads(restore_raw);prior=json.loads(prior_raw)
    assert restore['module_count']==99 and len(restore['files'])==198 and restore['total_bytes']==47155999
    assert all('raw_parts' not in p and 'packed_transport' not in p for p in restore['files'])
    fn=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name=='restore_physical_pins')
    ns={'re':re,'MAX_BLOB':67108864}
    exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),'<unchanged-physical-extractor>','exec'),ns)
    physical=ns['restore_physical_pins'](restore['files'])
    assert len(physical)==198 and sum(p['bytes'] for p in physical)==47155999
    old_offsets={};offset=0
    for p in prior['cached_physical_blobs']:
        assert p['git_blob'] not in old_offsets
        old_offsets[p['git_blob']]={'pin':p,'offset':offset}
        offset+=p['bytes']
    assert offset==prior['cached_bytes']
    carrier_paths=json.loads((ROOT/'PRIOR_CARRIER_PATHS.json').read_text())
    reused=[p for p in physical if p['git_blob'] in old_offsets]
    assert len(reused)==180 and sum(p['bytes'] for p in reused)==42217843
    for p in reused:assert old_offsets[p['git_blob']]['pin']==p
    retained=json.loads((ROOT/'RETAINED_SOURCE_LOCATORS.json').read_text())
    reconciliation=json.loads((ROOT/'LOCAL_RECONCILIATION.json').read_text())
    acquired_raw=(ROOT/'ACQUISITION_RECEIPT.json').read_bytes();acquired=json.loads(acquired_raw)
    assert acquired['status']=='EXACT_EIGHT_ORDINARY_OBJECTS_ACQUIRED'
    assert len(acquired['rows'])==8 and acquired['new_original_bytes']==4641072 and acquired['source_GETs']==0
    locators={}
    for row in retained['rows']:
        f=row['descriptor'];locators[f['git_blob']]={'pin':want(f),'path':row['path'],'kind':'RETAINED_SOURCE_TEXT','authority':row['authority']}
    for row in reconciliation['rows']:
        f=row['descriptor']
        if f['kind']=='object' and row['matches']:
            assert f['git_blob']=='ec74cfa50376f489f42e09a1a56f4d56804c964c'
            locators[f['git_blob']]={'pin':want(f),'path':row['matches'][0]['resolved'],'kind':'EXISTING_EXACT_LOCAL_OBJECT'}
    for row in acquired['rows']:
        f=row['descriptor'];assert f['kind']=='object'
        assert f['git_blob'] not in locators
        locators[f['git_blob']]={'pin':want(f),'path':row['local_path'],'kind':'NEW_EXACT_IMMUTABLE_ORDINARY_GIT_OBJECT','acquisition':row}
    new=[p for p in physical if p['git_blob'] not in old_offsets]
    assert len(new)==18 and {p['git_blob'] for p in new}==set(locators)
    assert all(locators[p['git_blob']]['pin']==p for p in new)
    assert shutil.disk_usage(ROOT).free>67108864
    mem=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
    assert mem>134217728
    out=ROOT/'cache99';out.mkdir(exist_ok=False)
    receipt={'schema':'p196.frontier.root99-cache-composition.v1','status':'COMPOSING_EXACT_RETAINED_AND_MISSING_ORDINARY_BYTES',
      'source':pin(Path(__file__).read_bytes()),'controller':CONTROLLER,'restore_plan':RESTORE,'prior_cache_index':PRIOR_INDEX,
      'acquisition_receipt':pin(acquired_raw),'physical_files':198,'total_original_bytes':47155999,
      'reused_published_carrier_files':180,'reused_original_bytes':42217843,'retained_source_files':9,
      'retained_source_bytes':63036,'existing_additional_object_files':1,'existing_additional_object_bytes':234048,
      'new_ordinary_object_files':8,'new_ordinary_object_bytes':4641072,'source_GETs':0,'original_artifact_requests':0,
      'accepted_compile':0,'accepted_replay':0,'native_calls':0,'ref_mutations':0,'prior_index_changed':False,
      'physical_readbacks':[],'used_prior_carriers':[],'bundles':[]}
    save(out/'PACKING_RECEIPT.json',receipt)
    loaded=OrderedDict();seen_old={};bundles=[];paths={};stream_offset=0

    def original_bundle(row):
        p=row['packed_transport'];sha=p['git_blob']
        if sha in loaded:
            loaded.move_to_end(sha);return loaded[sha]
        path=Path(carrier_paths[sha]);assert path.parent==PRIOR/'cache448'
        body=path.read_bytes();assert pin(body)==p
        d=json.loads(body);assert d['schema']=='p196.original-object-transport.v1' and d['encoding']=='zlib-base64'
        assert d['original']==row['original'] and 0<row['original']['bytes']<=BLOCK_LIMIT
        c=base64.b64decode(d['data'],validate=True)
        assert len(c)==d['compressed_bytes'] and hashlib.sha256(c).hexdigest()==d['compressed_sha256']
        dec=zlib.decompressobj();raw=dec.decompress(c,row['original']['bytes']+1)
        assert dec.eof and not dec.unconsumed_tail and not dec.unused_data and pin(raw)==row['original']
        loaded[sha]=raw
        if len(loaded)>2:loaded.popitem(last=False)
        seen_old[sha]={'original':row['original'],'packed_transport':p,'local_path':str(path),'full_identity_verified':True}
        return raw

    def original_file(p):
        sha=p['git_blob']
        if sha not in old_offsets:
            loc=locators[sha];b=Path(loc['path']).read_bytes();assert pin(b)==p
            return b,{'kind':loc['kind'],'path':loc['path']}
        start=old_offsets[sha]['offset'];stop=start+p['bytes'];pieces=[];locations=[]
        for row in prior['bundles']:
            a=row['offset'];b=a+row['original']['bytes'];left=max(a,start);right=min(b,stop)
            if left<right:
                raw=original_bundle(row);pieces.append(raw[left-a:right-a])
                locations.append({'carrier':row['packed_transport'],'offset':left-a,'bytes':right-left})
        value=b''.join(pieces);assert pin(value)==p
        return value,{'kind':'EXISTING_PUBLISHED_CACHE_CARRIERS','pieces':locations}

    def emit(raw):
        nonlocal stream_offset
        assert 0<len(raw)<=BLOCK_LIMIT
        c=zlib.compress(raw,9)
        d={'schema':'p196.original-object-transport.v1','encoding':'zlib-base64','original':pin(raw),
           'compressed_bytes':len(c),'compressed_sha256':hashlib.sha256(c).hexdigest(),'data':base64.b64encode(c).decode()}
        body=(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n').encode()
        if len(body)>CARRIER_LIMIT:
            assert len(raw)>1
            middle=len(raw)//2;emit(raw[:middle]);emit(raw[middle:]);return
        dec=zlib.decompressobj();back=dec.decompress(c,len(raw)+1)
        assert dec.eof and not dec.unconsumed_tail and not dec.unused_data and back==raw
        cp=pin(body);name=f'FrontierRoot99CacheBundle{len(bundles):04d}.json';path=out/name
        with path.open('xb') as f:f.write(body)
        assert pin(path.read_bytes())==cp
        row={'offset':stream_offset,'original':pin(raw),'packed_transport':cp}
        bundles.append(row);paths[cp['git_blob']]=str(path)
        receipt['bundles'].append({**row,'name':name,'local_path':str(path),'full_local_readback_verified':True})
        stream_offset+=len(raw);save(out/'PACKING_RECEIPT.json',receipt)

    try:
        block=bytearray()
        for p in physical:
            b,loc=original_file(p);pos=0
            while pos<len(b):
                length=min(BLOCK_LIMIT-len(block),len(b)-pos);block.extend(b[pos:pos+length]);pos+=length
                if len(block)==BLOCK_LIMIT:emit(bytes(block));block.clear()
            receipt['physical_readbacks'].append({'pin':p,'location':loc,'full_identity_verified':True})
        if block:emit(bytes(block));block.clear()
        assert stream_offset==47155999 and len(receipt['physical_readbacks'])==198
        index={'schema':'p196.accepted-physical-blob-cache.v2','restore_plan':RESTORE,
          'physical_blobs':physical,'physical_blob_count':198,'total_physical_bytes':47155999,
          'cached_physical_blobs':physical,'cached_blob_count':198,'cached_bytes':47155999,
          'uncached_physical_blobs':[],'uncached_blob_count':0,'uncached_bytes':0,
          'bundle_count':len(bundles),'bundles':bundles}
        indexraw=(json.dumps(index,indent=2)+'\n').encode()
        with (out/'CACHE_INDEX.json').open('xb') as f:f.write(indexraw)
        save(out/'CARRIER_PATHS.json',paths)
        assert pin((PRIOR/'cache514/CACHE_INDEX.json').read_bytes())==PRIOR_INDEX
        receipt.update(status='ALL198_ORIGINAL_FILES_EXACT_CACHE_BYTES_READY_NO_PROOF_ACCEPTANCE',
          cache_index=pin(indexraw),used_prior_carriers=list(seen_old.values()),bundle_count=len(bundles),
          carrier_bytes=sum(x['packed_transport']['bytes'] for x in bundles),static_restore_body_GETs=1+len(bundles),
          static_original_restore_body_GETs=198,
          count_scope='Only index and dependency-body GET identities; runtime/control/publication requests excluded.')
        save(out/'PACKING_RECEIPT.json',receipt)
        print(json.dumps({k:receipt[k] for k in ('status','cache_index','bundle_count','carrier_bytes','static_restore_body_GETs','new_ordinary_object_bytes')}))
    except Exception as e:
        receipt.update(status='FAILED_NO_CACHE_ADMISSION',error=repr(e),traceback=traceback.format_exc())
        save(out/'PACKING_RECEIPT.json',receipt);raise

if __name__=='__main__':main()
