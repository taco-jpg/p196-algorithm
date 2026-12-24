#!/usr/bin/env python3
"""Narrow review of an actual root-parent WordDFS7 release. Never creates or activates it."""
from pathlib import Path
import argparse,hashlib,json,re,sys
def deny(e,a):
    if e in {'subprocess.Popen','os.system','os.posix_spawn','os.fork','os.forkpty','os.exec','socket.connect','socket.getaddrinfo','http.client.connect'}:raise RuntimeError('REVIEW_FORBIDS '+e)
sys.addaudithook(deny);sys.dont_write_bytecode=True
ROOT=Path('/workspace/scratch/075963184f49')
HELD=ROOT/'manager88_k1_worddfs7_held_gate'
TOOLS=ROOT/'manager88_k1_worddfs7_release_tools'
MANAGEMENT=ROOT/'manager88-k1-window-retention'
PINS={'manifest.json':'a42c595db03c13a5d265180190e6e8c391777b9a9d8e10aa4bd6aec098e8212d',
'workflow.skeleton.yml.txt':'2383068eb0ed157ebe628f9061e2e82dce6f31097d07da5446d6ad69c4036bf7',
'PUBLICATION_MAP.json':'6b3e3cbe63708af22be3ccff5d80d496390e3aaa01d2467bd9632d4386fa9369'}
TOOL_PINS={'finalize_worddfs7.py':'6882ba6115ec31c20b6b953c55979865d909c7db7ef05949f8c934c28e5b6a5b',
'review_worddfs7_release.py':'0e6c8eb0ef002f51b99a2f5760a5b894cd951d846f81ab0655547320c8d7f004'}
BRANCH='research/serotine75-k1-pairsum-verify-20261224'
PREFIX='research/checkpoints/serotine75-k1-pairsum-20261224/worddfs7-gate/'
DEST='.github/workflows/serotine75-k1-pairsum.yml'
def h(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'bytes':p.stat().st_size,'sha256':h(p)}
def read(p):return json.loads(p.read_text())
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--parent',required=True);ap.add_argument('--released-dir',type=Path,required=True);a=ap.parse_args()
    if re.fullmatch('[0-9a-f]{40}',a.parent) is None:raise RuntimeError('Actual parent supplied by root required')
    R=a.released_dir;P=R/'packet';checks=[]
    def ck(n,v):
        if not v:raise RuntimeError(n)
        checks.append(n)
    independent=MANAGEMENT/'WORDDFS7_INDEPENDENT_HELD_CONTROL_REVIEW.json'
    ck('reuse exact independent205 review',h(independent)=='c910690450ea759a94d4ea053758bfafb83c2946968dbfd7e56745bc7a8e654d')
    ck('fixed inspected finalizer and author reviewer',all(h(TOOLS/n)==v for n,v in TOOL_PINS.items()))
    held_manifest=HELD/'packet/manifest.json';held_workflow=HELD/'workflow.skeleton.yml.txt';held_pub=HELD/'PUBLICATION_MAP.json'
    ck('exact held baseline pins',h(held_manifest)==PINS['manifest.json'] and h(held_workflow)==PINS['workflow.skeleton.yml.txt'] and h(held_pub)==PINS['PUBLICATION_MAP.json'])
    old=read(held_manifest);new=read(P/'manifest.json');mh=h(P/'manifest.json')
    release_fields={'parent_commit':a.parent,'status':'RELEASED_FOR_ROOT_REVIEW_NOT_PUBLISHED','ready':True}
    ck('only exact three release fields changed',new=={**old,**release_fields} and {k for k in old if old[k]!=new[k]}==set(release_fields))
    text=(P/'manifest.json').read_text()
    for key,value in release_fields.items():
        current='  '+json.dumps(key)+': '+json.dumps(value)+',\n'
        historical='  '+json.dumps(key)+': '+json.dumps(old[key])+',\n'
        ck('unique changed manifest line '+key,text.count(current)==1);text=text.replace(current,historical,1)
    ck('inverse manifest byte identity',text.encode()==held_manifest.read_bytes())
    expected={'manifest.json',*old['controls'],*old['frozen_inputs']}
    ck('same thirty packet members',{str(p.relative_to(P)) for p in P.rglob('*') if p.is_file()}==expected and len(expected)==30)
    for name in sorted(expected-{'manifest.json'}):
        ck('unchanged packet bytes '+name,(P/name).read_bytes()==(HELD/'packet'/name).read_bytes() and h(P/name)=={**old['controls'],**old['frozen_inputs']}[name])
    ck('fourteen accepted pairs and repaired DFS unchanged',len(new['project_dependencies'])==14 and len(new['accepted_word40_pairs'])==13 and new['dfs16']['source_sha256']=='257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21' and new['dfs16']['object_sha256']=='14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d')
    ck('original source and audit unchanged',new['targets'][0]['sha256']=='4b97b119374ede53748eb05b99678f60236ac9ac52b45d06da61f59f2541edc3' and new['imported_audit']['sha256']=='948faca6564b9dd5da3f8420c8b3e3f715fba28249cf1603ee1af11fdd758c3c')
    push="'on':\n  push:\n    branches: [research/serotine75-k1-pairsum-verify-20261224]\n    paths:\n      - .github/workflows/serotine75-k1-pairsum.yml\n      - research/checkpoints/serotine75-k1-pairsum-20261224/worddfs7-gate/**\n"
    guard='    if: github.run_attempt == 1\n';placeholder='WORDDFS7_FINAL_MANIFEST_SHA256_PENDING'
    baseline=held_workflow.read_text()
    ck('held workflow substitution anchors exact',baseline.count("'on': {}\n")==1 and baseline.count('    if: false # HELD until root final parent and manifest release\n')==1 and baseline.count(placeholder)==2)
    expected_workflow=baseline.replace("'on': {}\n",push,1).replace('    if: false # HELD until root final parent and manifest release\n',guard,1).replace(placeholder,mh)
    workflow=(R/'workflow.yml.txt').read_text()
    ck('only same75 trigger guard and two hash pins changed',workflow==expected_workflow and workflow.count(mh)==2)
    ck('one active push block and attempt1 guard',workflow.count(push)==workflow.count(guard)==1 and len(re.findall(r"(?m)^'?on'?:",workflow))==1)
    pub=read(R/'PUBLICATION_MAP.json')
    ck('actual root parent and manifest in publication map',pub['expected_final_parent']==a.parent and pub['manifest_sha256']==mh)
    ck('same75 sole route',pub['branch']==BRANCH and pub['workflow_destination']==DEST)
    expected_map={('packet/'+n,PREFIX+n) for n in expected}|{('workflow.yml.txt',DEST)}
    ck('exact thirty-one publication entries',len(pub['files'])==31 and {(f['local'],f['destination']) for f in pub['files']}==expected_map)
    ck('all publication bytes match',all((R/f['local']).stat().st_size==f['bytes'] and h(R/f['local'])==f['sha256'] for f in pub['files']))
    ck('local preparation does not claim remote activation',pub['status']=='RELEASE_LOCAL_COPY_NOT_PUBLISHED' and pub['new_ref_or_workflow_activation'] is False and pub['workflow_is_disabled_skeleton'] is False and pub['root_review_required_before_activation'] is True)
    inputs=read(R/'RELEASE_INPUTS.json')
    ck('root input receipt exact',inputs['parent_commit']==a.parent and inputs['allowed_manifest_changes']==release_fields and inputs['held_independent205_review_sha256']==h(independent))
    receipt=read(R/'RELEASE_RECEIPT.json')
    ck('finalizer output receipt exact',receipt['parent_commit']==a.parent and receipt['manifest_sha256']==mh and receipt['workflow_sha256']==h(R/'workflow.yml.txt') and receipt['publication_map_sha256']==h(R/'PUBLICATION_MAP.json'))
    ck('held baseline remains unchanged',h(held_manifest)==PINS['manifest.json'] and h(held_workflow)==PINS['workflow.skeleton.yml.txt'] and h(held_pub)==PINS['PUBLICATION_MAP.json'])
    report={'status':'PASS_INDEPENDENT_ACTUAL_RELEASE_DELTA_METADATA_ONLY','actual_root_parent':a.parent,'parent_provenance':'Explicit actual parent supplied by root; no remote lookup or dummy activation','released_directory':str(R),
    'check_count':len(checks),'checks':checks,'manifest':ref(P/'manifest.json'),'workflow':ref(R/'workflow.yml.txt'),'publication_map':ref(R/'PUBLICATION_MAP.json'),'finalizer_receipt':ref(R/'RELEASE_RECEIPT.json'),
    'unchanged_controller_sha256':h(P/'gate.py'),'unchanged_source_sha256':new['targets'][0]['sha256'],'unchanged_audit_sha256':new['imported_audit']['sha256'],
    'held_review_reused':ref(independent),'held_packet_preserved':True,'accepted_dependency_pairs_unchanged':14,'unchanged_packet_files':29,'publication_files':31,
    'reviewed_release_tools':{n:ref(TOOLS/n) for n in TOOL_PINS},'review_executable':ref(Path(__file__)),
    'native_processes_started':0,'network_calls':0,'remote_mutations':0,'old_math_or_dependency_proofs_repeated':False,'release_simulated':False,'root_is_sole_remote_publisher':True,
    'new_mathematical_acceptance':False,'original_decimal196_status':'UNDECIDED'}
    out=R/'INDEPENDENT_RELEASE_CONTROL_REVIEW.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'checks':len(checks),'review':ref(out),'manifest_sha256':mh,'workflow_sha256':h(R/'workflow.yml.txt'),'parent':a.parent}))
if __name__=='__main__':main()

