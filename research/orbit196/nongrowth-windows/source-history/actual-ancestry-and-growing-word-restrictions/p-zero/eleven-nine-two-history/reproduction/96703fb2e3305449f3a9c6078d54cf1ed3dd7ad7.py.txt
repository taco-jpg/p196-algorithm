#!/usr/bin/env python3
"""Standalone metadata reproduction, with no proof, object codec, or network invocation."""
import hashlib,json,sys
from pathlib import Path
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(s):
    b=s.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def reproduce(raw,helper,expected_outputs):
    checks=[]
    def eq(k,a,b):
        q={'id':k,'passed':a==b}
        if a!=b:q.update(actual=a,expected=b)
        checks.append(q)
    eq('complete_input_roles',sorted(raw),sorted(helper['input_pins']))
    eq('complete_configuration_pins',helper['configuration']['input_pins'],helper['input_pins'])
    eq('complete_review_source',pin(helper['complete_python_source']),helper['review_source_pin'])
    eq('complete_reproduction_source',pin(helper['complete_reproduction_source']),helper['reproduction_source_pin'])
    for k,p in helper['input_pins'].items():eq('input:'+k,pin(raw[k]),p)
    ns={'__name__':'independent_review'}
    exec(compile(helper['complete_python_source'],'<complete_independent_review>','exec'),ns)
    result=ns['review'](raw,helper['configuration'])
    eq('whole_output_roles',sorted(result['outputs']),sorted(helper['output_pins']))
    for k,s in result['outputs'].items():
        eq('whole_output_identity:'+k,pin(s),helper['output_pins'][k])
        eq('whole_output_bytes:'+k,s,expected_outputs[k])
    mapping={'complete_current_contract':'current_contract','complete_completed_closure':'completed_closure','complete_native_bindings':'native_bindings','complete_history':'complete_history'}
    eq('complete_returned_object_roles',sorted(result['objects']),sorted(mapping))
    for k,role in mapping.items():eq('complete_returned_object:'+k,result['objects'][k],json.loads(raw['out:'+role]))
    audit=json.loads(result['outputs']['audit'])
    eq('independent_data_pass',audit['status'],'PASS');eq('independent_failures',audit['failures'],[])
    eq('independent_exact_counts',audit['counts'],helper['expected_independent_counts'])
    eq('twelve_whole_directions',json.loads(result['outputs']['history'])['all_twelve_directions_independently_checked'],True)
    eq('current_peer_complete',json.loads(result['outputs']['review'])['status'],'COMPLETE_INDEPENDENT_PASS4020')
    failures=[x for x in checks if not x['passed']]
    report={'schema':'Orbit.ElevenNinePeer.StandaloneReproduction.v1','reviewer':helper['reviewer'],'status':'PASS' if not failures else 'FAIL','helpers':pin(enc(helper)),'review_source':helper['review_source_pin'],'reproduction_source':helper['reproduction_source_pin'],'configuration':pin(enc(helper['configuration'])),'counts':{'inputs':len(raw),'whole_outputs':len(result['outputs']),'complete_returned_objects':len(result['objects']),'whole_directions':12,'checks':len(checks),'failed':len(failures)},'checks':checks,'failures':failures,'input_identities':{k:pin(v) for k,v in raw.items()},'output_identities':{k:pin(v) for k,v in result['outputs'].items()},'returned_objects':{k:pin(enc(v)) for k,v in result['objects'].items()},'closed_author_reproduction_repeated':0,'new_native_invocations':0,'object_decodes':0,'object_encodings':0}
    return {'report':report,'outputs':result['outputs'],'objects':result['objects']}
if __name__=='__main__':
    if len(sys.argv)!=5:raise SystemExit('usage: reproduce.py INPUTS.json HELPERS.json EXPECTED_DIRECTORY REPORT.json')
    raw=json.loads(Path(sys.argv[1]).read_text())['inputs'];helper=json.loads(Path(sys.argv[2]).read_text());expected={k:(Path(sys.argv[3])/(k+'.json')).read_text() for k in helper['output_pins']}
    result=reproduce(raw,helper,expected);Path(sys.argv[4]).write_text(enc(result['report']))
    print(enc({'status':result['report']['status'],'counts':result['report']['counts'],'failures':result['report']['failures'],'report':pin(enc(result['report'])),'returned_objects':result['report']['returned_objects']}))
