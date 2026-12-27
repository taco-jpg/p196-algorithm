#!/usr/bin/env python3
"""Reproduce only the three private contradiction-syntax replacements; DATA only."""
import argparse, hashlib, json, re, subprocess, sys
from pathlib import Path
BASE='b29936d4ab1814849bc1f26dac139bd748c9c549'
CORE='ElevenFiveFourGrowingSeventeenZeroPrefixRoom'
ACTUAL='ElevenSixFourteenActualGrowingSeventeenZeroRoom'
def pin(s):
    b=s.encode() if isinstance(s,str) else s
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def headers(s):
    return [s[m.start():s.index(' := by',m.start())] for m in re.finditer(r'(?m)^theorem \w+\n',s)]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('original_packet');ap.add_argument('output');a=ap.parse_args()
    raw=Path(a.original_packet).read_text();old=json.loads(raw);out=Path(a.output);out.mkdir(parents=True,exist_ok=True);checks=[]
    def ck(n,b):
        checks.append({'check':n,'pass':bool(b)})
        if not b:raise AssertionError(n)
    ck('exact immutable prior packet',pin(raw)=={'bytes':390787,'sha256':'7c33c4b2754e3fb94ae8753b1de20e33147d376738ec7b04a9b79dd93d0a6dcc','git_blob':BASE})
    fs={f['path']:f for f in old['files']}
    for n,f in fs.items():ck('complete prior body '+n,pin(f['content'])=={k:f[k] for k in ['bytes','sha256','git_blob']})
    original=fs[CORE+'.lean.txt']['content'];s=original
    edits=[
      {'name':'prefix_lower_five','old':'  have hFour : 4≤v := by\n    by_contra h\n','new':'  have hFour : 4≤v := by\n    apply Classical.byContradiction\n    intro h\n'},
      {'name':'reflected_upper_room','old':'  have hFar : 5≤F-1-(v+2) := by\n    by_contra h\n','new':'  have hFar : 5≤F-1-(v+2) := by\n    apply Classical.byContradiction\n    intro h\n'},
      {'name':'prefix_lower_six','old':'    6≤v := by\n  by_contra h\n','new':'    6≤v := by\n  apply Classical.byContradiction\n  intro h\n'}]
    ck('exact three original tactic sites',s.count('by_contra h')==3)
    for e in edits:
        ck('unique original '+e['name'],s.count(e['old'])==1);s=s.replace(e['old'],e['new'],1);ck('unique replacement '+e['name'],s.count(e['new'])==1)
    inverse=s
    for e in reversed(edits):inverse=inverse.replace(e['new'],e['old'],1)
    ck('whole source inverse exact',inverse==original)
    ck('complete public types unchanged',headers(s)==headers(original))
    ck('bare tactic absent','by_contra' not in s)
    ck('three explicit classical theorem applications',s.count('apply Classical.byContradiction')==3)
    ck('strict options identical',re.findall(r'(?m)^set_option .+$',s)==re.findall(r'(?m)^set_option .+$',original))
    ck('imports and namespace identical',re.findall(r'(?m)^(?:import|namespace|end) .+$',s)==re.findall(r'(?m)^(?:import|namespace|end) .+$',original))
    ck('no proof holes or shortcut',re.search(r'\b(?:sorry|admit|sorryAx|native_decide)\b',s) is None)
    inputs=json.loads(fs['INPUTS.json']['content']);inputs['files'][CORE+'.lean.txt'].update(pin(s),content=s)
    (out/'R1_INPUTS.json').write_text(json.dumps(inputs,ensure_ascii=False,indent=2)+'\n');(out/'original_build_packet.py').write_text(fs['build_packet.py']['content'])
    run=subprocess.run([sys.executable,str(out/'original_build_packet.py'),str(out/'R1_INPUTS.json'),str(out/'generated')],capture_output=True,text=True,check=True)
    new=json.loads((out/'generated/SOURCE_PACKET.json').read_text());nf={f['path']:f for f in new['files']}
    ck('original author checks reproduced',new['author_checks']==old['author_checks'])
    ck('new core source exact',nf[CORE+'.lean.txt']['content']==s)
    for n in [CORE+'.ImportedAudit.lean.txt',ACTUAL+'.lean.txt',ACTUAL+'.ImportedAudit.lean.txt',ACTUAL+'.ENDPOINTS.json','AUTHOR_CHECKS.json','PROOF.md','build_packet.py']:
        ck('complete unchanged file '+n,nf[n]==fs[n])
    om=json.loads(fs[CORE+'.ENDPOINTS.json']['content']);nm=json.loads(nf[CORE+'.ENDPOINTS.json']['content']);im=dict(nm);im['source']=om['source']
    ck('core metadata inverse changes only source pin',im==om)
    ck('all three endpoint scopes unchanged',[(m['module'],m['full_endpoint_count'],m['argument_counts']) for m in new['modules']]==[(m['module'],m['full_endpoint_count'],m['argument_counts']) for m in old['modules']])
    ck('exact generated change set',sorted(n for n in fs if fs[n]!=nf[n])==sorted([CORE+'.lean.txt',CORE+'.ENDPOINTS.json','INPUTS.json','PROVENANCE.json']))
    findings=[
      'Independent review reported three bare tactic API sites; no native failure is claimed.',
      'Each replacement applies Classical.byContradiction and introduces the same negated goal as h; all subsequent commands are literal.',
      'Both complete core public types and the full2 audit remain exact.',
      'The entire actual16 source, audit and metadata remain exact; no public premise or witness changes.',
      'The complete source inverse reconstructs the original5861-byte source; core metadata changes only its source pin.',
      'The exact original DATA builder reproduces its95 checks and14 findings with the new source pin.',
      'The complete original packet, original/final pins and three exact replacement spans are retained.',
      'Source-only status remains; Root alone owns native verification and admission.'
    ]
    repair={'schema':'p196-prefix-room-tactic-syntax-r1','status':'SOURCE_ONLY_NATIVE_PENDING','reason':'Static independent API finding from support_witness_lean; no native failure claimed.','original_packet':pin(raw),'original_source':pin(original),'repaired_source':pin(s),'edits':edits,'public_types_changed':False,'audits_changed':False,'actual_source_changed':False,'native_failure_claimed':False,'native':0,'provider_originals':0,'refs':0}
    report={'schema':'p196-prefix-room-r1-author-delta','status':'PASS_AUTHOR_DELTA_SOURCE_ONLY','check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'prior_author_checks':new['author_checks'],'native':0,'provider_originals':0,'refs':0}
    def add(n,c):nf[n]={'path':n,**pin(c),'content':c}
    add('history/OriginalSourcePacket.json',raw);add('R1_REPAIR.json',json.dumps(repair,ensure_ascii=False,indent=2)+'\n');add('R1_AUTHOR_DELTA_CHECKS.json',json.dumps(report,ensure_ascii=False,indent=2)+'\n');add('build_r1.py',Path(__file__).read_text())
    new.update(schema='p196-growing17-prefix-room-source-pair-r1',base_packet=pin(raw),repair=repair,author_delta_checks={'passed':len(checks),'findings':len(findings)},files=list(nf.values()))
    for n,f in nf.items():q=out/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(f['content'])
    final=json.dumps(new,ensure_ascii=False,indent=2)+'\n';(out/'SOURCE_PACKET.json').write_text(final)
    print(json.dumps({'packet':pin(final),'source':pin(s),'unchanged_audits':[m['audit'] for m in new['modules']],'delta_checks':len(checks),'delta_findings':len(findings),'prior_author_checks':new['author_checks']}))
if __name__=='__main__':main()
