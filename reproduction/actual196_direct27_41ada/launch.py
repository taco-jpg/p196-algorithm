"""Launch one distinct reviewed27 query, consuming its exact prior preparation."""
import argparse, datetime, hashlib, importlib.util, io, json, os, subprocess, sys, urllib.error, urllib.request, zipfile
from pathlib import Path
def sha(raw):return hashlib.sha256(raw).hexdigest()
def need(ok,message):
    if not ok:raise ValueError(message)
def bound(path,digest):
    raw=Path(path).read_bytes();need(sha(raw)==digest,'Bound bytes differ: '+str(path));return raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):return None

def preparation_artifact(root,expected_raw):
    token=os.environ.pop('P196_ARTIFACT_TOKEN',None)
    need(bool(token),'Missing read-only Actions artifact credential')
    url='https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17774012840/zip'
    request=urllib.request.Request(url,headers={'Authorization':'Bearer '+token,
        'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28'})
    opener=urllib.request.build_opener(NoRedirect)
    try:
        response=opener.open(request,timeout=60)
        raw=response.read(18745)
    except urllib.error.HTTPError as error:
        need(error.code in (301,302,303,307,308),'Artifact request failed: '+str(error.code))
        location=error.headers.get('Location','')
        need(location.startswith('https://'),'Artifact redirect is not HTTPS')
        # The repository token is deliberately absent from this signed-URL request.
        with urllib.request.urlopen(location,timeout=60) as response:raw=response.read(18745)
    need(len(raw)==18744 and sha(raw)=='1ec957aafaaf7bcd27d9a7046df747bb6ae712d6c44ddd88c0dc6ce8109de018',
        'Exact preparation ZIP differs')
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        files=[n for n in archive.namelist() if n.endswith('/direct27_preparation_receipt.json')]
        need(len(files)==1,'Preparation receipt is ambiguous')
        actual=archive.read(files[0])
        need(actual==expected_raw,'Original preparation receipt differs from reviewed copy')
    with (root/'direct27_preparation_original.zip').open('xb') as f:f.write(raw)
    return dict(artifact_id=17774012840,artifact_bytes=len(raw),artifact_sha256=sha(raw),
        receipt_sha256=sha(actual),original_receipt_bytes_equal=True,control_replay=False)

def main():
    need(__debug__,'Assertions must remain enabled')
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True)
    p.add_argument('--run-id',required=True);p.add_argument('--run-attempt',required=True)
    a=p.parse_args();package=Path(__file__).resolve().parent
    need(a.run_id.isdigit() and a.run_attempt=='1','An existing attempt cannot be repeated')
    dispatch=json.loads((package/'dispatch.json').read_text())
    need(dispatch['dispatch_number']==1 and dispatch['states']==27,'Not the reviewed first27 query')
    need(os.environ.get('GITHUB_REF_NAME')=='research/41ada-actual196-direct27','Wrong branch')
    parents=subprocess.check_output(['git','show','-s','--format=%P','HEAD'],text=True).strip().split()
    need(parents==[dispatch['expected_parent_commit']],'Not the original reviewed dispatch push')
    manifest_raw=bound(package/'manifest.json',dispatch['manifest_sha256']);m=json.loads(manifest_raw)
    need(str(a.root)==m['required_workspace_root']=='/workspace/scratch/41adaf5a294f','Different workspace')
    need(m['states']==27 and m['four_case_constraints'] is False and m['native_proof_logging'] is True,
         'Construction scope differs')
    gate_raw=bound(package/'preparation_pass.json',dispatch['preparation_receipt_sha256']);gate=json.loads(gate_raw)
    need(gate['status']=='PASS_DIRECT27_EXACT_STATE_DELTA_PREPARATION'
         and gate['source_commit']=='0f7f34ee4ab02509795ffe1edf0d37cc8b6d4457'
         and gate['manifest_sha256']==sha(manifest_raw) and gate['source_sha256']==m['files']
         and gate['states']==27 and gate['parent_states']==25 and gate['p196_native_queries']==0
         and gate['controls_repeated'] is False and gate['inherited_inputs_unchanged'] is True
         and gate['inherited_refinements']==6805 and gate['four_case_constraints'] is False,
         'Preparation did not accept this exact packet')
    review_raw=bound(package/'source_review.json',dispatch['source_review_sha256']);review=json.loads(review_raw)
    need(review['status']=='PASS_DIRECT27_CONSTRUCTION_SOURCE_REVIEW'
         and review['source_sha256']=={r['path']:r['sha256'] for r in m['files']}
         and review['manifest_sha256']==sha(manifest_raw),'Independent source review differs')
    need(dispatch['launch_source_sha256']==sha(Path(__file__).read_bytes()),'Launch wrapper differs')
    need(dispatch['workflow_source_sha256']==sha((package.parent.parent/
         '.github/workflows/research-41ada-direct27-construct.yml').read_bytes()),'Workflow differs')
    original_preparation=preparation_artifact(a.root,gate_raw)
    prep_raw=bound(package/'prepare.py',m['prepare_source_sha256'])
    spec=importlib.util.spec_from_file_location('direct27_accepted_preparation',package/'prepare.py')
    prep=importlib.util.module_from_spec(spec);spec.loader.exec_module(prep)
    materialization=prep.materialize(package,a.root)
    need(materialization['source_sha256']==gate['source_sha256']
         and materialization['manifest_sha256']==gate['manifest_sha256']
         and materialization['p196_native_queries']==0,'Prepared overlay differs')
    import prefix_exclusion_direct27 as prefix
    resources={'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512}
    need(dispatch['resources']==resources,'Reviewed resources differ')
    b=prefix.BINDING;rd=a.root/'dfa196_search/runs'/('direct27_actions_'+a.run_id+'_'+a.run_attempt)
    cmd=[sys.executable,str(a.root/'dfa196_search/run_actual196_direct27.py'),
         '--run-dir',str(rd),'--states','27','--memory-mib','6144','--total-seconds','1800',
         '--solve-seconds','1500','--storage-reserve-mib','512',
         '--samples',str(a.root/b['samples']['path']),'--samples-sha256',b['samples']['sha256'],
         '--probe-cache',str(a.root/b['cache']['path']),'--probe-cache-sha256',b['cache']['sha256']]
    receipt=dict(status='LAUNCHING_ONE_REVIEWED27_QUERY',utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        run_id=a.run_id,run_attempt=a.run_attempt,source_commit=os.environ['GITHUB_SHA'],
        manifest_sha256=sha(manifest_raw),preparation_receipt_sha256=sha(gate_raw),
        original_preparation_readback=original_preparation,source_review_sha256=sha(review_raw),
        dispatch_sha256=sha((package/'dispatch.json').read_bytes()),command=cmd,resources=resources,
        native_state_reused=False,previous_queries_repeated=False,controls_repeated=False)
    with (a.root/'direct27_dispatch_receipt.json').open('x') as f:
        json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    result=subprocess.run(cmd,check=False);raise SystemExit(result.returncode)
if __name__=='__main__':main()
