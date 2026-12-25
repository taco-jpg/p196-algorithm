#!/usr/bin/env python3
"""Data-only author checks; do not import or execute either custody program."""
from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parent
checks=[]
def ck(label,ok):
    checks.append({'check':label,'pass':bool(ok)})
    if not ok:raise AssertionError(label)
def pin(p):
    b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
data=json.loads((P/'inputs.json').read_bytes())
ck('exact original identity',data['original']['artifact']=={'id':17855232578,'name':'p196-exact488-completion35-51802970569-1','bytes':541178142,'sha256':'ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a'})
ck('original run job head attempt',data['original']['run_id']==51802970569 and data['original']['job_id']==160150227511 and data['original']['head']=='b46b5169afd98dd2065fe1145de7f95cf5155805' and data['original']['attempt']==1)
ck('exact pinned downloader',pin(P/'pinned_downloader.py')==data['pinned_downloader'] and data['pinned_downloader']['sha256']=='904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb')
ck('unknown actual identities remain null',all(data[k] is None for k in ['custody_run_id','custody_job_id','envelope_artifact_id','envelope_artifact_sha256']))
ck('conservative envelope bound',data['envelope_max_bytes']==524288000)
workflow=(P/'workflow.yml.txt').read_text()
for n in ['inputs.json','byte_custody.py','restore_original.py','pinned_downloader.py']:
    p=pin(P/n);ck('workflow exact runtime pin '+n,"'"+n+"':('"+p['sha256']+"',"+str(p['bytes'])+")" in workflow)
allowed={'argparse','datetime','gzip','hashlib','importlib.util','json','os','pathlib','re','time','urllib.error','urllib.request'}
for n in ['byte_custody.py','restore_original.py']:
    s=(P/n).read_text();tree=ast.parse(s,filename=n)
    imports=[]
    for node in ast.walk(tree):
        if isinstance(node,ast.Import):imports.extend(x.name for x in node.names)
        if isinstance(node,ast.ImportFrom):imports.append(node.module)
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name):ck(n+' direct call '+node.func.id,node.func.id not in {'eval','exec','compile','__import__'})
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute):ck(n+' attribute call '+node.func.attr,node.func.attr not in {'extract','extractall','scan_zip','verify_sources','Popen','run','check_call','check_output'})
    ck(n+' imports allowlisted',set(imports)<=allowed)
    ck(n+' no ZIP parser or proof imports',not any(x in s for x in ['import zipfile','import subprocess','import intake','lake build','lean4checker']))
    ck(n+' program not imported by author checks',True)
body=(P/'byte_custody.py').read_text()
ck('single pinned download call',body.count('module.download_artifact(')==1)
ck('no conditional retry',not any(x in body for x in ['retry','sleep(','while True']))
ck('safe metadata redirects', 'build_opener(module.SafeRedirect()).open' in body)
ck('one attempt context guard',"os.environ.get('GITHUB_RUN_ATTEMPT')=='1'" in body)
ck('fresh directories required',"not work.exists() and not output.exists()" in body)
ck('opaque gzip settings',"gzip.GzipFile(filename='',mode='wb',fileobj=target,compresslevel=9,mtime=0)" in body)
ck('roundtrip checked before final publication',body.index("phase='verify_lossless_roundtrip'")<body.index('partial.replace(final)'))
ck('no token printed',all(x not in body for x in ['print(token','repr(token','report[\'token\']','traceback.print']))
ck('failure report in finally',"finally:\n        report['elapsed_seconds']" in body and "save_json(output/'report.json',report)" in body)
for text in ['contents: read','actions: read','persist-credentials: false','cancel-in-progress: false','timeout-minutes: 20','timeout-minutes: 15','ulimit -v 1048576','ulimit -t 900','compression-level: 0','retention-days: 90']:
    ck('workflow '+text,text in workflow)
ck('single declared branch',workflow.count('- research/ffba-original35-byte-custody-20261224')==1)
ck('no manual or chained proof trigger','workflow_dispatch' not in workflow and 'workflow_run:' not in workflow)
ck('no original proof workflow changed','ffba-completion35.yml' not in workflow)
ck('blocking validation before custody',workflow.index('id: controls')<workflow.index('id: custody'))
ck('failure preservation and upload always',workflow.count('if: always()')==2 and 'continue-on-error' not in workflow)
ck('original private input directory excluded from upload','path: ${{ runner.temp }}/p196_original35_custody_results' in workflow)
ck('native restore invoked only later','python3 "$P196_PACKET/restore_original.py"' not in workflow)
for p in (P/'history').glob('*.json'):json.loads(p.read_bytes());ck('retained history JSON '+p.name,True)
for n in ['byte_custody.py','restore_original.py','pinned_downloader.py']:ast.parse((P/n).read_bytes());ck('AST parsed '+n,True)
result={'schema':'p196-original35-byte-custody-author-static/v1','status':'PASS_SOURCE_CHECKS_ONLY','checks':checks,'check_count':len(checks),'program_executions':0,'artifact_downloads':0,'gzip_transformations':0,'zip_member_reads':0,'proof_or_intake_calls':0,'remote_calls':0}
(P/'source_validation.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'report':pin(P/'source_validation.json')}))
