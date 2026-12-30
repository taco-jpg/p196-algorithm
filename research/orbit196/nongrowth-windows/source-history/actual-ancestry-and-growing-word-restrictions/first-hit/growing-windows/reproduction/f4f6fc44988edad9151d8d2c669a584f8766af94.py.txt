#!/usr/bin/env python3
import copy,hashlib,json,sys
from pathlib import Path
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(t):
 b=t.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def reproduce(raw,h,expected):
 checks=[]
 def eq(k,a,b):
  r={'id':k,'passed':a==b}
  if a!=b:r.update(actual=a,expected=b)
  checks.append(r)
 eq('all_input_roles',sorted(raw),sorted(h['input_pins']))
 for k,p in h['input_pins'].items():eq('complete_input:'+k,pin(raw[k]),p)
 eq('complete_configuration_input_pins',h['configuration']['input_pins'],h['input_pins'])
 eq('complete_build_source',pin(h['complete_python_source']),h['source_script'])
 ns={'__name__':'metadata_build'};exec(compile(h['complete_python_source'],'<complete_author_builder>','exec'),ns);result=ns['build'](raw,h['configuration'])
 eq('all_output_roles',sorted(result['outputs']),sorted(h['output_pins']))
 for k,t in result['outputs'].items():eq('whole_output_pin:'+k,pin(t),h['output_pins'][k]);eq('whole_output_bytes:'+k,t,expected[k])
 eq('all_returned_objects',sorted(result['objects']),['complete_API','complete_contract','current_closure','native_bindings'])
 for k,o in result['objects'].items():eq('returned_whole_object:'+k,o,json.loads(result['outputs'][k]))
 delta=json.loads(result['outputs']['complete_delta']);eq('direction_count',delta['directions'],6)
 d=delta['driver'];s=d['before']
 for e in d['edits']:eq('driver_forward_occurrences:'+e['before'],s.count(e['before']),e['count']);s=s.replace(e['before'],e['after'])
 eq('driver_whole_forward',s,d['after']);s=d['after']
 for e in reversed(d['edits']):eq('driver_reverse_occurrences:'+e['after'],s.count(e['after']),e['count']);s=s.replace(e['after'],e['before'])
 eq('driver_whole_reverse',s,d['before'])
 d=delta['documents'];eq('documents_whole_forward',d['before']+[d['appended']],d['after']);eq('documents_whole_reverse',d['after'][:-1],d['before'])
 d=delta['closure'];f=copy.deepcopy(d['before'])
 for k in d['additive_keys']+d['replaced_keys']:f[k]=copy.deepcopy(d['after'][k])
 eq('closure_whole_forward',f,d['after']);b=copy.deepcopy(d['after'])
 for k in d['additive_keys']:b.pop(k)
 for k in d['replaced_keys']:b[k]=copy.deepcopy(d['before'][k])
 eq('closure_whole_reverse',b,d['before'])
 for role,d in delta.items():
  if role in ['driver','documents','closure']:
   for name in ['before','after']:eq('direction_identity:'+role+':'+name,pin(d[name] if role=='driver' else enc(d[name])),d[name+'_pin'])
 audit=json.loads(result['outputs']['audit']);eq('current_author_DATA',audit['counts']['DATA'],689);eq('current_author_status',audit['status'],'PASS');eq('current_author_failures',audit['failures'],[])
 failures=[r for r in checks if not r['passed']]
 report={'schema':'Orbit.GrowingWindows.StandaloneAuthorReproduction.v1','status':'PASS' if not failures else 'FAIL','author':'/root/orbit_route','helper':pin(enc(h)),'configuration':pin(enc(h['configuration'])),'counts':{'inputs':len(raw),'whole_outputs':len(result['outputs']),'complete_returned_objects':len(result['objects']),'whole_directions':6,'checks':len(checks),'failed':len(failures)},'input_pins':{k:pin(t) for k,t in raw.items()},'output_pins':{k:pin(t) for k,t in result['outputs'].items()},'returned_object_pins':{k:pin(enc(o)) for k,o in result['objects'].items()},'checks':checks,'failures':failures,'parent_reproductions_repeated':0,'native_invocations':0,'object_codecs':0}
 return {'report':report,'outputs':result['outputs'],'objects':result['objects']}
if __name__=='__main__':
 if len(sys.argv)!=5:raise SystemExit('usage: reproduce.py INPUTS.json HELPERS.json EXPECTED_DIRECTORY REPORT.json')
 raw=json.loads(Path(sys.argv[1]).read_text())['inputs'];h=json.loads(Path(sys.argv[2]).read_text());p=Path(sys.argv[3]);expected={k:(p/(k+('.lean' if k=='current_source' else '.json'))).read_text() for k in h['output_pins']};r=reproduce(raw,h,expected);Path(sys.argv[4]).write_text(enc(r['report']));print(enc({'status':r['report']['status'],'counts':r['report']['counts'],'failures':r['report']['failures'],'report':pin(enc(r['report']))}))
