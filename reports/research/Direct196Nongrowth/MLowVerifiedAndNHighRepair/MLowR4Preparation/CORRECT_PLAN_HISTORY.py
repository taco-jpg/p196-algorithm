#!/usr/bin/env python3
"""Preserve and repair one prepublication metadata serialization error; no source rebuild."""
import hashlib,json
from pathlib import Path
R=Path(__file__).resolve().parent
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def main():
    old=json.loads((R/'history/PLAN.R3.json').read_text())
    before=(R/'PLAN.json').read_bytes();p=json.loads(before)
    assert pin(before)['git_blob']=='bfa1d9046af6bc685b30ce43a4ed3eecd98c0256'
    assert isinstance(old['repair_history'],dict)
    assert p['repair_history'][:-1]==list(old['repair_history'])
    histories={}
    for name in ['PLAN.json','BUILD.py','EXACT_CHANGE_LEDGER.json','BUILD_REPORT.json']:
        b=(R/name).read_bytes();dest=R/'history'/('R4_FIRST_'+name)
        assert not dest.exists();dest.write_bytes(b);histories[name]=pin(b)
    p['repair_history']=[old['repair_history'],p['repair_history'][-1]]
    raw=(json.dumps(p,indent=2,ensure_ascii=False)+'\n').encode();(R/'PLAN.json').write_bytes(raw)
    b=(R/'BUILD.py').read_text()
    a="[*p.get('repair_history',[]),dict(revision='R4'"
    z="[p.get('repair_history',{}),dict(revision='R4'"
    assert b.count(a)==1;b=b.replace(a,z);(R/'BUILD.py').write_text(b)
    ledger=json.loads((R/'EXACT_CHANGE_LEDGER.json').read_text());ledger['selected_plan']=pin(raw)
    ledger['metadata_history_fix']='Original R3 repair_history is a dictionary; preserve its whole body as the first R4 list member instead of iterating its keys.'
    (R/'EXACT_CHANGE_LEDGER.json').write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
    report=json.loads((R/'BUILD_REPORT.json').read_text());report['plan']=pin(raw)
    report['source_constructions']=1;report['metadata_only_corrections']=1;report['correction_builder_executed']=False
    (R/'BUILD_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
    correction=dict(schema='direct386-MLow-R4-prepublication-metadata-correction-v1',first_artifacts=histories,
        selected_plan=pin(raw),selected_controller=pin((R/'CONTROLLER.py').read_bytes()),
        old_nested_history_retained=p['repair_history'][0]==old['repair_history'],
        source_rebuilds=0,controller_executions=0,native=0,builder_forward=dict(before=a,after=z))
    (R/'METADATA_CORRECTION.json').write_text(json.dumps(correction,indent=2)+'\n')
    print(json.dumps(correction))
if __name__=='__main__':main()
