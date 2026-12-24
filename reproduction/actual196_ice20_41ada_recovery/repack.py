"""Losslessly repack one immutable artifact. Never run its research code."""
from pathlib import Path, PurePosixPath
import collections, hashlib, json, os, shutil, urllib.error, urllib.parse, urllib.request, zipfile
REPO='taco-jpg/p196-algorithm'
ARTIFACT=17755260462
RUN=51549186387
HEAD='e6beab3895c505afec0bdcaa1b6bf014917bab81'
SIZE=2355143291
DIGEST='26f48bf5fc8b27fc1f5bf67ab6b813d212edc6dc0fb401c13559280893c983d4'
CHUNK=64*1024*1024
OUT=Path('recovery_output')
def require(ok,message):
    if not ok: raise ValueError(message)
def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def api(suffix):
    return urllib.request.Request('https://api.github.com/repos/'+REPO+suffix,headers={
        'Authorization':'Bearer '+os.environ['GITHUB_TOKEN'],'Accept':'application/vnd.github+json',
        'X-GitHub-Api-Version':'2022-11-28','User-Agent':'p196-immutable-artifact-recovery'})
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):return None
def main():
    require(not OUT.exists(),'Destination exists')
    small=OUT/'small';small.mkdir(parents=True)
    meta=json.load(urllib.request.urlopen(api('/actions/artifacts/'+str(ARTIFACT)),timeout=60))
    require(meta['id']==ARTIFACT and meta['size_in_bytes']==SIZE and meta['digest']=='sha256:'+DIGEST,'Artifact identity changed')
    require(meta['workflow_run']['id']==RUN and meta['workflow_run']['head_sha']==HEAD and not meta['expired'],'Run identity changed')
    (small/'original_artifact_metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
    try:
        response=urllib.request.build_opener(NoRedirect()).open(api('/actions/artifacts/'+str(ARTIFACT)+'/zip'),timeout=60)
        response.close();raise ValueError('Expected redirect')
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),'Archive endpoint did not redirect')
        location=error.headers['Location']
    parsed=urllib.parse.urlparse(location)
    require(parsed.scheme=='https' and parsed.hostname and not parsed.username and not parsed.password,'Unsafe redirect')
    original=Path(os.environ['RUNNER_TEMP'])/'p196_original_artifact.zip'
    h=hashlib.sha256();total=0
    # A fresh request deliberately omits the GitHub authorization header.
    with urllib.request.urlopen(urllib.request.Request(location),timeout=90) as response,original.open('xb') as target:
        for b in iter(lambda:response.read(1048576),b''):
            total+=len(b);require(total<=SIZE,'Archive exceeded pinned size');h.update(b);target.write(b)
    require(total==SIZE and h.hexdigest()==DIGEST,'Original archive digest mismatch')
    print(json.dumps({'phase':'original_digest_verified','bytes':total,'sha256':DIGEST}),flush=True)
    repack(original,small)

def repack(original,small):
    packed=Path(os.environ['RUNNER_TEMP'])/'P196_Actual196_ICE20_Actions_51549186387_Lossless.zip'
    manifest=[];run_members={};marker='actions_51549186387_1/'
    with zipfile.ZipFile(original) as archive:
        infos=archive.infolist()
        require(len({i.filename for i in infos})==len(infos),'Duplicate ZIP names')
        for info in infos:
            name=PurePosixPath(info.filename)
            require(not name.is_absolute() and '..' not in name.parts and '\\' not in info.filename,'Noncanonical ZIP path')
            if marker in info.filename and not info.is_dir():
                require(info.filename.count(marker)==1,'Ambiguous run path')
                relative=info.filename.split(marker,1)[1]
                require(relative not in run_members,'Duplicate run member');run_members[relative]=info.filename
        require('run.json' in run_members and 'worker.log' in run_members,'Run records absent')
        selected={r for r in run_members if '/' not in r}
        for category in ['query_commits','datasets','candidates','validation','refinements','bounded_probes']:
            selected.update(sorted(r for r in run_members if r.startswith(category+'/'))[-4:])
        for relative in sorted(selected):
            target=small/'run'/relative;target.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(run_members[relative]) as source,target.open('xb') as output:
                shutil.copyfileobj(source,output,1048576)
        with zipfile.ZipFile(packed,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6,allowZip64=True) as output:
            for info in infos:
                if info.is_dir():continue
                h=hashlib.sha256();length=0
                member=zipfile.ZipInfo(info.filename,date_time=(1980,1,1,0,0,0))
                member.compress_type=zipfile.ZIP_DEFLATED;member.external_attr=info.external_attr
                with archive.open(info) as source,output.open(member,'w',force_zip64=True) as target:
                    for b in iter(lambda:source.read(1048576),b''):
                        length+=len(b);h.update(b);target.write(b)
                require(length==info.file_size,'Member length changed')
                manifest.append(dict(path=info.filename,bytes=length,sha256=h.hexdigest(),original_crc32=info.CRC,
                                     original_date_time=info.date_time,original_external_attr=info.external_attr))
    parts=OUT/'parts';parts.mkdir();chunks=[]
    with packed.open('rb') as source:
        while True:
            first=source.read(min(1048576,CHUNK))
            if not first:break
            number=len(chunks);require(number<40,'Compressed payload exceeds reviewed chunk coverage')
            target=parts/f'part-{number:03d}.bin';h=hashlib.sha256();total=0
            with target.open('xb') as output:
                b=first
                while b:
                    output.write(b);h.update(b);total+=len(b)
                    if total==CHUNK:break
                    b=source.read(min(1048576,CHUNK-total))
            chunks.append(dict(path=target.name,bytes=total,sha256=h.hexdigest()))
            target.with_suffix('.ready').write_text('complete\n')
    counts=collections.Counter(r.split('/')[0] for r in run_members)
    summary=dict(schema='p196-immutable-native-artifact-recovery-v1',original_artifact_id=ARTIFACT,original_run_id=RUN,
                 original_head_sha=HEAD,original_archive_bytes=SIZE,original_archive_sha256=DIGEST,
                 all_original_zip_bytes_hash_verified=True,all_file_payloads_preserved=True,payload_files=len(manifest),
                 payload_bytes=sum(r['bytes'] for r in manifest),packed_filename=packed.name,packed_bytes=packed.stat().st_size,
                 packed_sha256=sha(packed),chunks=chunks,run_directory_counts=dict(counts),run_members=sorted(run_members),
                 run=json.loads((small/'run/run.json').read_text()),
                 checkpoint=json.loads((small/'run/checkpoint.json').read_text()) if 'checkpoint.json' in run_members else None,
                 status=json.loads((small/'run/status.json').read_text()) if 'status.json' in run_members else None,
                 native_solver_started_by_recovery=False,lean_started_by_recovery=False,
                 scope='Lossless payload repack and final-record extraction only. No search rerun or theorem claim.')
    (small/'payload_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    (small/'recovery_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    display={k:v for k,v in summary.items() if k not in ['run_members','run','checkpoint','status']}
    display.update(run_outcome=summary['run'].get('outcome'),checkpoint=summary['checkpoint'],status=summary['status'])
    print(json.dumps(display,indent=2),flush=True)

if __name__=='__main__':main()
