"""Standalone reproduction of the saved independent metadata review only."""
import json
import hashlib
from pathlib import Path

ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/cap-growing-nine-profiles-peer156')
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(t):
    b=t.encode()
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def main():
    destination=ROOT/'reproduction.json'
    if destination.exists():raise SystemExit('Independent reproduction already closed; do not repeat.')
    text=(ROOT/'helpers.json').read_text();helper=json.loads(text)
    raw=json.loads((ROOT/'inputs.json').read_text())['inputs'];checks=[]
    def check(name,actual,expected):
        row={'id':name,'passed':actual==expected}
        if actual!=expected:row.update(actual=actual,expected=expected)
        checks.append(row)
    check('all_complete_input_roles',sorted(raw),sorted(helper['input_pins']))
    for role,identity in helper['input_pins'].items():check('input:'+role,pin(raw[role]),identity)
    namespace={'__name__':'standalone_independent_metadata'}
    exec(compile(helper['complete_python_source'],'<independent-review>','exec'),namespace)
    result=namespace['review'](raw,helper['configuration'])
    check('all_complete_output_roles',sorted(result['outputs']),sorted(helper['output_pins']))
    for role,value in result['outputs'].items():
        check('whole_output:'+role,value,(ROOT/'initial'/(role+'.json')).read_text())
        check('output_identity:'+role,pin(value),helper['output_pins'][role])
    for role,value in result['objects'].items():
        check('complete_returned_object:'+role,pin(value if isinstance(value,str) else enc(value)),helper['returned_object_pins'][role])
    audit=json.loads(result['outputs']['audit'])
    rows={row['id']:row for row in audit['checks']}
    for label in ['source_forward_exact','source_reverse_exact','whole_driver_forward','whole_driver_reverse','documents_forward','documents_reverse','closure_forward_exact','closure_reverse_exact']:
        check('whole_direction:'+label,rows[label]['passed'],True)
    check('complete_independent_audit_pass',audit['failures'],[])
    failures=[row for row in checks if not row['passed']]
    receipt={'schema':'Cap.GrowingNineProfiles.StandaloneIndependentReproduction.v1','reviewer':'/root/cap_analysis','status':'PASS' if not failures else 'FAIL','helpers':pin(text),'configuration':helper['configuration_identity'],'input_pins':helper['input_pins'],'output_pins':{k:pin(v) for k,v in result['outputs'].items()},'returned_object_pins':helper['returned_object_pins'],'counts':{'inputs':len(raw),'whole_outputs':len(result['outputs']),'complete_returned_objects':len(result['objects']),'whole_directions':8,'checks':len(checks),'failed':len(failures)},'checks':checks,'failures':failures,'author_builders_invoked':0,'native_invocations':0,'object_codecs':0,'candidate_changes':[]}
    destination.write_text(enc(receipt))
    print(enc({'identity':pin(enc(receipt)),'counts':receipt['counts'],'status':receipt['status']}))
    if failures:raise SystemExit(1)

if __name__=='__main__':main()
