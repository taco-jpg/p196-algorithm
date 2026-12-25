#!/usr/bin/env python3
"""Transport one pinned original ZIP as opaque bytes inside a gzip envelope."""
import argparse
import datetime
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request

CHUNK=1024*1024

def require(ok,message):
    if not ok: raise ValueError(message)

def pin(path):
    h=hashlib.sha256(); size=0
    with path.open('rb') as f:
        for block in iter(lambda:f.read(CHUNK),b''):
            size+=len(block);h.update(block)
    return {'bytes':size,'sha256':h.hexdigest()}

def save_json(path,data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--inputs',required=True)
    ap.add_argument('--downloader',required=True)
    ap.add_argument('--work',required=True)
    ap.add_argument('--output',required=True)
    args=ap.parse_args()
    inputs_path=Path(args.inputs);helper=Path(args.downloader)
    work=Path(args.work);output=Path(args.output)
    data=json.loads(inputs_path.read_bytes())
    require(data['schema']=='p196-original35-byte-custody-inputs/v1','Input schema differs')
    require(not work.exists() and not output.exists(),'Fresh custody directories required')
    work.mkdir(parents=True);output.mkdir(parents=True)
    started=time.monotonic()
    report={'schema':'p196-original35-byte-custody-report/v1','status':'INCOMPLETE',
        'started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'original':data['original'],'inputs':pin(inputs_path),'script':pin(Path(__file__)),
        'custody_run':{'id':os.environ.get('GITHUB_RUN_ID'),'attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),
            'head':os.environ.get('GITHUB_SHA'),'ref':os.environ.get('GITHUB_REF'),
            'event':os.environ.get('GITHUB_EVENT_NAME'),'repository':os.environ.get('GITHUB_REPOSITORY')},
        'artifact_metadata_requests':0,'download_calls':0,'original_zip_member_reads':0,'unzip_calls':0,'metadata_reader_calls':0,
        'lean_calls':0,'checker_calls':0,'intake_calls':0,'proof_replays':0,
        'accepted_count_changed':False,'original_proof_run_reexecuted':False,
        'original_payload_modified':False,'library_create_calls':0,
        'envelope_artifact_id':None,'envelope_artifact_digest':None}
    phase='validate_context'
    try:
        require(os.environ.get('GITHUB_REPOSITORY')==data['repository'],'Repository differs')
        require(os.environ.get('GITHUB_REF')=='refs/heads/'+data['activation_branch'],'Branch differs')
        require(os.environ.get('GITHUB_EVENT_NAME')=='push','Only declared push activation is allowed')
        require(os.environ.get('GITHUB_RUN_ATTEMPT')=='1','No repeated custody attempt is allowed')
        require(re.fullmatch('[0-9a-f]{40}',os.environ.get('GITHUB_SHA','')) is not None,'Invalid custody head')
        require(not helper.is_symlink() and pin(helper)==data['pinned_downloader'],'Pinned downloader differs')
        token=os.environ['P196_GITHUB_TOKEN']
        require(bool(token),'Missing workflow token')
        spec=importlib.util.spec_from_file_location('p196_original35_pinned_downloader',helper)
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        original=data['original'];artifact=original['artifact']
        phase='verify_original_artifact_metadata'
        request=urllib.request.Request(
            'https://api.github.com/repos/'+data['repository']+'/actions/artifacts/'+str(artifact['id']),
            headers={'Accept':'application/vnd.github+json','Authorization':'Bearer '+token,
                'X-GitHub-Api-Version':'2022-11-28','User-Agent':'p196-original35-byte-custody'})
        report['artifact_metadata_requests']=1
        with urllib.request.build_opener(module.SafeRedirect()).open(request,timeout=60) as response:
            raw=response.read(1024*1024+1)
        require(len(raw)<=1024*1024,'Artifact metadata response exceeds bound')
        actual=json.loads(raw)
        require(actual['id']==artifact['id'] and actual['name']==artifact['name'],'Original artifact identity differs')
        require(actual['expired'] is False,'Original artifact expired')
        require(actual['size_in_bytes']==artifact['bytes'],'Original artifact size differs')
        require(actual['digest']=='sha256:'+artifact['sha256'],'Original artifact digest differs')
        require(actual['workflow_run']['id']==original['run_id'],'Original run differs')
        require(actual['workflow_run']['head_sha']==original['head'],'Original head differs')
        require(actual['workflow_run']['head_branch']==original['branch'],'Original branch differs')
        save_json(output/'original_artifact_metadata.json',actual)
        phase='download_original_once'
        report['download_calls']=1
        save_json(output/'report.json',report)
        zip_path=work/'original35.zip'
        item={'id':artifact['id'],'size_in_bytes':artifact['bytes'],'sha256':artifact['sha256']}
        status=module.download_artifact(data['repository'],item,zip_path,token)
        require(status=='DOWNLOADED_EXACT_ZIP','Fresh exact original transfer was not completed')
        report['download_status']=status
        report['original_download_verified']={'bytes':artifact['bytes'],'sha256':artifact['sha256']}
        phase='make_lossless_gzip_envelope'
        partial=work/'original35.zip.gz.part'
        h=hashlib.sha256();size=0
        with zip_path.open('rb') as source,partial.open('xb') as target:
            with gzip.GzipFile(filename='',mode='wb',fileobj=target,compresslevel=9,mtime=0) as encoded:
                for block in iter(lambda:source.read(CHUNK),b''):
                    size+=len(block)
                    require(size<=artifact['bytes'],'Original changed during compression')
                    h.update(block);encoded.write(block)
            target.flush();os.fsync(target.fileno())
        require(size==artifact['bytes'] and h.hexdigest()==artifact['sha256'],'Compression source differs')
        envelope=pin(partial)
        require(envelope['bytes']<artifact['bytes'],'Gzip envelope is not smaller than original')
        require(envelope['bytes']<=data['envelope_max_bytes'],'Gzip envelope exceeds conservative delivery bound')
        phase='verify_lossless_roundtrip'
        h=hashlib.sha256();size=0
        with gzip.open(partial,'rb') as restored:
            for block in iter(lambda:restored.read(CHUNK),b''):
                size+=len(block)
                require(size<=artifact['bytes'],'Gzip expands beyond the pinned original')
                h.update(block)
        require(size==artifact['bytes'] and h.hexdigest()==artifact['sha256'],'Gzip roundtrip differs')
        final=output/data['envelope_filename'];partial.replace(final)
        report.update(status='PASS_EXACT_ORIGINAL_ZIP_IN_LOSSLESS_GZIP_ENVELOPE',
            envelope={'filename':final.name,**envelope,'format':'gzip','compression_level':9,'mtime':0},
            roundtrip={'bytes':size,'sha256':h.hexdigest(),'gzip_crc_checked':True},
            original_zip_structure_opened=False,phase='complete')
    except Exception as exc:
        report.update(status='FAILED_BYTE_CUSTODY',phase=phase,error_class=type(exc).__name__)
        if isinstance(exc,urllib.error.HTTPError):report['http_status']=exc.code
        elif isinstance(exc,ValueError):report['error']=str(exc)
        raise SystemExit(1)
    finally:
        report['elapsed_seconds']=time.monotonic()-started
        report['finished_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
        save_json(output/'report.json',report)
        print(json.dumps(report,sort_keys=True),flush=True)

if __name__=='__main__':main()
