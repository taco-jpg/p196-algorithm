#!/usr/bin/env python3
"""Prepare source text and exact static input copies only; never run the driver."""
from pathlib import Path
import ast, difflib, hashlib, json, re, shutil

N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
T=N/'tooling'
OUT=T/'native11_foundation_prepare_v1'
C11='research/ci/e8_native11_foundation_prepare_v1'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def put(rel,raw):
    p=OUT/rel;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(raw)
    assert p.read_bytes()==raw
    return {'path':rel,'sha256':sha(raw),'bytes':len(raw)}
def js(rel,obj):return put(rel,(json.dumps(obj,indent=2,sort_keys=True)+'\n').encode())
copied=[]
def copy(src,rel,expected=None):
    assert src.is_file() and not src.is_symlink()
    raw=src.read_bytes()
    if expected is not None:assert sha(raw)==expected['sha256'] and len(raw)==expected['bytes'],str(src)
    row=put(rel,raw);copied.append(row);return row
def packet(name,prefix,field):
    root=T/name;p=root/'SOURCE_PACKET.json';d=json.loads(p.read_bytes())
    rows=d[field]
    if isinstance(rows,dict):rows=[dict(path=k,**v) for k,v in rows.items()]
    for row in rows:copy(root/row['path'],prefix+'/'+row['path'],row)
    copy(p,prefix+'/SOURCE_PACKET.json')
packet('native10_post_intake_d3_assembly_v1','static/d3_stage','members')
packet('native11_foundation_staging_v1','static/stager','files')
packet('native11_depth4_literal_control_v2','static/control_pair','files')
em=T/'native10_depth4_literal_split_v1/emitted'
files=json.loads((em/'FILES.json').read_bytes())['files_excluding_this_manifest']
for rel,row in files.items():copy(em/rel,'static/literal_output/'+rel,row)
copy(em/'FILES.json','static/literal_output/FILES.json',{'sha256':'ca757eee2da43c4f613269af0958c3759791db7dd5276271f8577edf5ef5f3a0','bytes':8570})
reviews=[
 ('native10_post_intake_d3_review_v1/source_review.frontier_audit.json','static/reviews/d3_stage_review.json','a32690ee29784f843938f1d50c69f14381c20dfb64042992a888ca1984d6788c',4296),
 ('native11_foundation_stager_review_v1/source_review.frontier_audit.json','static/reviews/stager_review.json','3d0c4c9eedc3284ed714428fdc1f9dd94b608650c936ec45bdc250d98c7ea087',4959),
 ('native11_depth4_literal_control_v2_review_v1/source_review.frontier_audit.json','static/control_pair/review.json','6cea43c4812f477e989e475c4489d0051f0d4cb82c46c7442f6998663432a8b3',3530)]
for src,dst,h,n in reviews:copy(T/src,dst,{'sha256':h,'bytes':n})
for name in ('reused-original-maintenance-tests.receipt.json','reused-original-maintenance-tests.stdout.log',
             'reused-original-maintenance-tests.stderr.log','maintenance-tests-reuse.receipt.json'):
    copy(N/'validation/native10-source'/name,'static/maintenance/'+name)
copy(N/'recovery/hosted_prefix_intake_51722919020/original_output/evidence/ACTUAL_INTAKE_BINDINGS.json',
     'static/actual615_bindings.json',{'sha256':'5a4e12c8c7bf1193f0c91fa38eca4880ccfb2620e4617508161f325f637b377c','bytes':294})
static=js('STATIC_FILES.json',{'schema':'e8-native11-foundation-static-input-files-v1',
    'status':'EXACT_EXISTING_SOURCE_AND_METADATA_ONLY','files':sorted(copied,key=lambda r:r['path']),
    'helper_invocations':0,'proof_invocations':0,'assembly_outputs_created':False})
baseline=(T/'native10_hosted_prefix_intake_v1/source/hosted_prefix_intake.py').read_text()
assert sha(baseline.encode())=='b9787900f41cb343c357bc438f46ee0389e5fb83222163fcf1f2333eda8c6802'
put('history/hosted_prefix_intake.b978.py',baseline.encode())
wf=(T/'native10_hosted_prefix_workflow_v1/candidate_v2/workflow.yml').read_bytes()
assert sha(wf)=='7f878791f615d8e87fcdcb411b7562242ddf2eddf60a22d1595ff7182f0de81c'
put('history/workflow.7f878.yml',wf)
source=baseline
edits=[]
def replace(old,new,label):
    global source
    assert source.count(old)==1,(label,source.count(old))
    source=source.replace(old,new,1);edits.append({'label':label,'old':old,'new':new})
replace('"""Metadata-only exact parent restoration, original b00 intake, and dd5 packing."""',
        '"""Restore actual615, compose existing D3 certificates, and freeze pending native11 sources.\nNo original intake main, Lean/checker, finite predicate, runtime installer or query.\n"""','module documentation')
replace('import argparse, contextlib, hashlib, importlib.util, json, os, re, resource',
        'import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource','AST-only catalog OUTPUTS inspection')
replace('BRANCH = "research/e8-native10-prefix-intake"','BRANCH = "research/e8-native11-foundation-prepare"','workflow branch')
replace('WORKFLOW = ".github/workflows/research-e8-native10-prefix-intake.yml"','WORKFLOW = ".github/workflows/research-e8-native11-foundation-prepare.yml"','workflow path')
replace('SCHEMA = "e8-native10-hosted-prefix-intake-plan-v1"','SCHEMA = "e8-native11-foundation-prepare-plan-v1"','plan schema')
replace('DELTA_ZIP = {"bytes": 39078378, "sha256": "22be82feb0be288b2eaa67b19553ad53e2b70c3e51ae75beda2bf2dbe8b649c9"}',
        'DELTA_ZIP = {"bytes": 53902971, "sha256": "b8fbda4e6fd9118b18b6b34886a3fa2aa5dc929d23b35c22a1a0afe0bb471d93"}','actual615 transport archive')
replace('DELTA_MANIFEST = "2dfd91d00410ab93afd02d4044adef2d944724ba4b7cff0d09acfab2c9a9820e"',
        'DELTA_MANIFEST = "5e9cabafae95448394972914d96e3ae4cf66cf8f491cf42bc3ffb0eca9d8aa7b"','actual615 transport manifest')
replace('    "delta_parts": {"path": P10 + "/reassemble_delta_parts.py", "bytes": 3702,\n        "sha256": "9dd20748dd02d7610311833f4329eab1d0de06c9e51cd917b1e8c5c52e6b6665"},',
        '    "delta_parts": {"path": "'+C11+'/reassemble_delta_parts.py", "bytes": 3702,\n        "sha256": "a74df3ff3eea435b7e24f373f956f8027a3806fc4c5080c88ca43cc512437ec0"},','actual615 opaque-part reassembler')
old='''    "delta": {"archive": DELTA_ZIP, "manifest_sha256": DELTA_MANIFEST,
        "parts_manifest": {"path": P10 + "/assets/intake516_delta_parts/PARTS.json", "bytes": 1893,
            "sha256": "1cdddf1ad94b8879ca282e7db9131c4d9cfd1d5941f3a5d30f7235507b8cc3f6"}},
    "original_result": {"archive": RESULT_ZIP,
        "parts_manifest": {"path": RP + "/result_packet/PARTS.json", "bytes": 1710,
            "sha256": "e0d1654569f96d14953c48d75da45b50116961455329a609a7e40fefc4bda551"}}}'''
new='''    "delta": {"archive": DELTA_ZIP, "manifest_sha256": DELTA_MANIFEST,
        "parts_manifest": {"path": "'''+C11+'''/assets/intake615_delta_parts/PARTS.json", "bytes": 2400,
            "sha256": "f11934cb070a9f18dda992dd332fabaf2270f4962e720aba70d25d591c333c28"}}}'''
replace(old,new,'replace old516/result-part inputs with existing615 transport')
start=source.index('PLAN_KEYS = ');end=source.index('DEADLINE = None',start)
new_constants=(OUT/'authoring/constants.py.source').read_text().replace('@STATIC_SHA@',static['sha256']).replace('@STATIC_BYTES@',str(static['bytes']))
replace(source[start:end],new_constants+'\n','fixed foundation and plan bindings')
replace('child.wait(timeout=5)\n            except subprocess.TimeoutExpired:',
        'child.wait(timeout=15)\n            except subprocess.TimeoutExpired:','allow nested reviewed stage ten-second cleanup inside external thirty-second grace')
replace('"User-Agent": "e8-native10-prefix-intake"','"User-Agent": "e8-native11-foundation-prepare"','API agent label')
def fn_span(s,name):
    lines=s.splitlines(True)
    node=next(n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef) and n.name==name)
    return ''.join(lines[node.lineno-1:node.end_lineno])
for name in ('common','original_recovered','restore','main'):
    replace(fn_span(source,name),(OUT/('authoring/'+name+'.py.source')).read_text().rstrip(),name+' adaptation')
for name in ('result_archive','actual_intake','intake','pack'):
    replace(fn_span(source,name),'# Original '+name+' intentionally absent: no intake main or duplicate transport production.',name+' removed')
extra=(OUT/'authoring/foundation_functions.py.source').read_text()
replace('\ndef main():','\n'+extra.rstrip()+'\n\n\ndef main():','source binding, staging, maintenance and local source freeze')
ast.parse(source)
inverse=source
for item in reversed(edits):
    assert inverse.count(item['new'])==1,item['label']
    inverse=inverse.replace(item['new'],item['old'],1)
assert inverse==baseline
driver=put('source/hosted_foundation_prepare.py',source.encode())
js('EXACT_REPLACEMENTS.json',edits)
put('driver.b978_to_foundation.diff',''.join(difflib.unified_diff(baseline.splitlines(True),source.splitlines(True),fromfile='original.b978.py',tofile='foundation.source.py')).encode())
bast=ast.parse(baseline);nast=ast.parse(source)
old_functions={n.name:fn_span(baseline,n.name) for n in bast.body if isinstance(n,ast.FunctionDef)}
new_functions={n.name:fn_span(source,n.name) for n in nast.body if isinstance(n,ast.FunctionDef)}
unchanged=[n for n in old_functions if n in new_functions and old_functions[n]==new_functions[n]]
js('SOURCE_RECONCILIATION.json',{'schema':'e8-native11-foundation-driver-source-reconciliation-v1',
 'source':driver,'baseline_sha256':sha(baseline.encode()),'exact_inverse_restores_baseline':True,
 'replacement_groups':len(edits),'unchanged_function_names':unchanged,
 'source_ast_parsed':True,'driver_or_helper_imports':0,'invocations':0,'proof_calls':0})
print(json.dumps({'source':driver,'static':static,'unchanged_functions':unchanged,'status':'SOURCE_PREPARED_NOT_RUN'},sort_keys=True))
