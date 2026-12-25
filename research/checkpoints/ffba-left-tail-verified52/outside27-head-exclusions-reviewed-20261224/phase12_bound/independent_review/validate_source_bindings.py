from pathlib import Path
import hashlib,json,re
SRC=Path('/tmp/p196_phase12_second_bound_candidate')
OUT=Path('/tmp/p196_phase12_second_bound_static_review_742c7318')
CORE=Path('/tmp/p196_accepted394_intake_preparation/frozen/accepted394_core.json')
META=Path('/tmp/p196_completion26_terminal_51719063285/extracted_metadata/lean/P196/UniformCapLeftTailDynamics')
EXPECTED=json.loads("{\"RootEightPhaseTwelveSecondBound.lean\":[\"742c731862e2dda21e1b5ca49f6e495851aaca3205f2438514031488aab93279\",3960],\"dependency_sources/RootEightPhaseFourteenEnds.lean.txt\":[\"10a5b3ff8d32a7f305353e9406da0ee63eda2910f41b2ce311c1263ebe8a0399\",10366],\"endpoint_statements.json\":[\"67a384042f83f18bf19f6d31ed722b061cdaca681057a853ccc1b4bb6fd113dc\",810],\"history/qualified_draft.lean.txt\":[\"899816f0e737d62d4721cdcf87279c0da36bad98dc5c9e795001af4b3b681e27\",3914],\"history/raw_only.lean.txt\":[\"941611f4ec3372cbfd384dd5cfe77b1b5f0a0d6bdf46397993962624986414bb\",3038],\"manifest.json\":[\"fc0838a2c9562c584b94baf4f500a5d7deaa217acd99a3ac4b6f2abf6f161eb9\",2097],\"registry.json\":[\"92b4fb8ec519815a37b224fd2d84ceb6d2cd30616da54ee7163299f642607cb8\",387]}")
def sha(b): return hashlib.sha256(b).hexdigest()
def put(relative,b):
 p=OUT/relative;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 return {'path':relative,'sha256':sha(b),'utf8_bytes':len(b)}
assert sha(CORE.read_bytes())=='fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'
pairs={r['module']:r for r in json.loads(CORE.read_bytes())['pairs']}
OUT.mkdir(parents=True,exist_ok=True)
copied=[]
for rel,(digest,size) in EXPECTED.items():
 b=(SRC/rel).read_bytes();assert sha(b)==digest and len(b)==size,rel
 copied.append(put('source_packet/'+rel,b))
man=json.loads((SRC/'manifest.json').read_bytes());row=man['targets'][0]
t=(SRC/row['source_path']).read_text()
assert sha(t.encode())==row['source_sha256'] and len(t.encode())==row['source_utf8_bytes']
assert re.findall(r'^import (\S+)',t,re.M)==row['imports']
assert re.findall(r'^#print axioms (\S+)',t,re.M)==[e.rsplit('.',1)[-1] for e in row['endpoints']]
registry=json.loads((SRC/'registry.json').read_bytes())
assert registry['modules']==[row['module']] and registry['endpoints']==row['endpoints']
header_checks=[]
for item in json.loads((SRC/'endpoint_statements.json').read_bytes()):
 ep=item['endpoint'];short=ep.rsplit('.',1)[-1];start=t.index('theorem '+short)
 end=t.index(' := by',start);actual=t[start:end];declared=item['statement']
 assert actual==declared.replace('\\n','\n'),ep
 header_checks.append({'endpoint':ep,'source_header_sha256':sha(actual.encode()),'representation':'JSON_STRING_WITH_LITERAL_ESCAPED_NEWLINES' if '\\n' in declared else 'JSON_STRING_WITH_NEWLINES','match':True})
assert 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in t
assert not re.search(r'\b(?:sorry|admit|native_decide|unsafe|by_contra|norm_num)\b',t)
for dep in man['accepted_direct_dependencies']:
 for k in ['source_sha256','object_sha256','imports']:assert dep[k]==pairs[dep['module']][k]
 deptext=(SRC/'dependency_sources/RootEightPhaseFourteenEnds.lean.txt').read_bytes()
 assert sha(deptext)==dep['source_sha256']
 assert b'private theorem seam_four (x b : Nat)' in deptext
 assert (chr(96)+'UniformCapLeftTailDynamics.seam_four') in t
support=[]
for name in ['RootEightPhaseTwelvePrefix','RootEightPhaseTwelvePhysical']:
 module='P196.UniformCapLeftTailDynamics.'+name;b=(META/(name+'.lean')).read_bytes()
 assert sha(b)==pairs[module]['source_sha256']
 copied.append(put('accepted_source_snapshots/'+name+'.lean',b))
 support.append(pairs[module])
old=(SRC/'history/qualified_draft.lean.txt').read_text()
expected_current=old.replace('open PhaseTwelvePrefix\n','open PhaseTwelvePrefix\nopen N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge\n').replace('h : N76UniformCapGluing.ReturningLeftCap 0 Q','h : ReturningLeftCap 0 Q')
assert expected_current==t
report={'schema':'p196-phase12-second-bound-independent-data-validation/v1','status':'PASS_DATA_ONLY',
 'scope':{'new_modules':1,'new_endpoints':2,'current_and_history_files':7},
 'accepted394_core_sha256':sha(CORE.read_bytes()),'source_binding':row,
 'accepted_direct_dependencies':man['accepted_direct_dependencies'],'accepted_transitive_definition_sources':support,
 'headers':header_checks,'qualified_draft_to_current_exact_open_and_type_name_delta':True,
 'current_input_files_unchanged':all(sha((SRC/r).read_bytes())==d and len((SRC/r).read_bytes())==s for r,(d,s) in EXPECTED.items()),
 'execution':{'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'cap_queries':0,'intake_calls':0,'accepted_object_reads':0,'network_calls':0,'source_changes':0},
 'copied_sources_and_metadata':copied}
out=OUT/'validation.json';out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out.read_bytes()),'utf8_bytes':out.stat().st_size,'snapshots':len(copied)},indent=2))
