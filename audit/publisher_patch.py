#!/usr/bin/env python3
"""Guarded canonical-output consolidation for reviewed publication workflows."""
import argparse, hashlib, json, pathlib, re, subprocess
p=argparse.ArgumentParser()
for key in ('root','data-file','report-json'): p.add_argument('--'+key,type=pathlib.Path,required=True)
a=p.parse_args(); root=a.root.resolve(); plan=json.loads(a.data_file.read_bytes())
expected=set(plan['outputs'])
assert len(expected)==14 and len(plan['edits'])==22
def replace_staging(text,canonical):
    def stage(match):
        indent,args=match.groups(); tokens=args.split()
        named=[item for item in tokens if item in expected]
        if not named: return match[0]
        assert len(named)>=13 and len(set(named))==len(named)
        rest=[item for item in tokens if item not in expected]
        assert all(re.fullmatch(r'[A-Za-z0-9_./-]+',item) for item in rest)
        if not canonical: return indent+'CANONICAL_CATALOG_STAGE '+json.dumps(rest)
        return indent+plan['command']+('\n'+indent+'git add -- '+' '.join(rest) if rest else '')
    def allowed(match):
        indent,body=match.groups(); paths=json.loads(body)
        assert len(paths)>=13 and len(set(paths))==len(paths) and set(paths)<=expected
        if not canonical: return indent+'allowed = CANONICAL_GENERATED_LIST'
        return indent+'import sys\n'+indent+'sys.path.insert(0, "tools")\n'+indent+'from research_catalog import OUTPUTS\n'+indent+'allowed = set(OUTPUTS)'
    text=re.sub(r'^([ \t]*)git add ([^\n]+)$',stage,text,flags=re.M)
    return re.sub(r'^([ \t]*)allowed = set\((\[[^\n]+\])\)$',allowed,text,flags=re.M)
out={}; before={}
for name,edit in plan['edits'].items():
    raw=(root/name).read_bytes(); current=raw.decode()
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    accepted={edit['before_sha']}
    if name=='.github/workflows/research-41ada-actual196-positive-samples.yml': accepted.add('567a481a33c26e705852e9e8151befea40402e89')
    assert blob in accepted,'Unreviewed publisher blob: '+name
    assert replace_staging(current,False)==replace_staging(edit['before_text'],False),'Unreviewed publisher change: '+name
    after=replace_staging(current,True)
    assert after==edit['after_text'],'Unexpected publisher transformation: '+name
    before[name]=hashlib.sha256(raw).hexdigest(); out[name]=after

agents='AGENTS.md'; raw=(root/agents).read_bytes()
assert raw==subprocess.check_output(['git','-C',str(root),'show','120654292790a5aa424a0a1052594cfe6ac83430:'+agents]),'Unreviewed instruction change'
old=raw.decode()
needle="- Run \x60python3 tools/check_references.py --check\x60"
assert old.count(needle)==1
new="- Publication workflows must reuse \x60research_catalog.OUTPUTS\x60 for generated-file staging 和 conflict allowlists. Preserve explicit noncatalog source/report staging 和 the existing canonical verification gates; do not maintain copied output lists.\n"
out[agents]=old.replace(needle,new+needle,1); before[agents]=hashlib.sha256(raw).hexdigest()
report={'schema':1,'status':'applied','scope':'Only canonical generated-file selection and the contributor maintenance rule; no proof, verification gate, workflow trigger, permission, resource limit or explicit report path changes.','publisher_count':22,'staging_calls':30,'conflict_allowlists':8,'before_sha256':before,'after_sha256':{name:hashlib.sha256(text.encode()).hexdigest() for name,text in out.items()},'preservation_hash_updates_required':['AGENTS.md']}
assert root not in a.report_json.resolve().parents,'Operational patch report must stay outside the catalog source tree'
for name,text in out.items(): (root/name).write_text(text,encoding='utf-8')
a.report_json.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if not k.endswith('sha256')},sort_keys=True))
