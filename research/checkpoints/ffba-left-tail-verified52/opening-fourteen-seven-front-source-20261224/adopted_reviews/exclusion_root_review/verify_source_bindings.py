from pathlib import Path
import hashlib,json,re

P=Path('/workspace/scratch/ffba608bf883/p196-runtime/cap36/f14_seven_exclusion_candidate/packet')
OUT=Path(__file__).parent
checks=[]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(name):return json.loads((P/name).read_text())
def check(label,value):
    assert value,label
    checks.append(label)
manifest=read('manifest.json')
check('manifest_hash',sha((P/'manifest.json').read_bytes())=='e5b78853c7fa097858243920c9da6cad3aec30f007286d2c731c5d5a626fe5c7')
for row in manifest['files']:
    raw=(P/row['path']).read_bytes();raw.decode('utf-8')
    check('file:'+row['path'],len(raw)==row['utf8_bytes'] and sha(raw)==row['sha256'])
check('packet_file_set',{str(p.relative_to(P)) for p in P.rglob('*') if p.is_file()}=={r['path'] for r in manifest['files']}|{'manifest.json'})
text=(P/manifest['source_path']).read_text()
check('exact_source',sha(text.encode())=='82a166e3acdad8f4f3df005622af4ba240c42c117a2661f299912f3d4adc3daf' and len(text.encode())==15454)
check('no_bypass_tokens',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text))
check('direct_imports',re.findall(r'^import (.+)$',text,re.M)==[
 'P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFourteenPeel',
 'P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenLateReverse'])
deps=read('dependency_bindings.json')
core=read('accepted501_core.json')
check('core_hash',sha((P/'accepted501_core.json').read_bytes())=='794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
check('core_count',len(core['pairs'])==501)
by_module={r['module']:r for r in core['pairs']}
for row in deps['accepted_api_tuples']:
    check('accepted_tuple:'+row['module'],row==by_module[row['module']])
    support=P/'support'/(row['module'].split('.')[-1]+'.lean')
    check('accepted_source:'+row['module'],sha(support.read_bytes())==row['source_sha256'])
for row in deps['direct_pending']+deps['transitive_pending']:
    check('pending_source:'+row['module'],sha((P/row['source_path']).read_bytes())==row['source_sha256'])
    check('pending_review:'+row['module'],sha((P/row['independent_review_path']).read_bytes())==row['independent_review_sha256'])
contracts=read('complete_api_contracts.json')
for row in contracts['contracts']:
    support=(P/row['source_path']).read_text()
    check('api_source:'+row['name'],sha(support.encode())==row['source_sha256'])
    check('complete_api:'+row['name'],row['header'] in support)
early=(P/'support/RootEightOpeningThirteenTwelveFourteenPeel.lean').read_text()
check('complete_early_predicate',contracts['early_tail_abbrev'] in early)
late=(P/'support/RootEightThirteenTwelveFourteenLateReverse.lean').read_text()
producer=re.search(r'  exact ⟨(hold,h8,h9,.*?)⟩\n\n#print',late,re.S)[1]
consumer=re.search(r'  obtain ⟨(hold,h8,h9,.*?)⟩ :=\n    returning_phase10_twelve_one_fourteen_late_reverse',text,re.S)[1]
split=lambda s:[x.strip() for x in s.replace('\n','').split(',')]
check('all71_physical_fields_identical',split(producer)==split(consumer) and len(split(producer))==71)
raw_pattern=re.search(r'  obtain ⟨(J1,L,C3,D3,e,E3,.*?)⟩ :=\n    hpeel',text,re.S)[1]
check('complete_early34_field_destructure',len(split(raw_pattern))==34)
check('only_common_F_identified','have hFF7 : F=F7 := by' in text and 'W.tail.tail.tail' in text and 'subst F\n' in text)
check('early_late_words_remain_separate','C0 D0 E0 J0 K0 F7 E k0 hpeel hF hE hF14' in text)
headers=[]
for name in ['fourteen_seven_tail_impossible','returning_phase10_twelve_one_fourteen_seven_impossible']:
    h=re.search(r'^theorem '+name+r'\b.*? := by',text,re.M|re.S)[0][:-len(' := by')]
    headers.append({'name':name,'header':h,'sha256':sha(h.encode())})
check('two_public_endpoints',len(re.findall(r'^theorem ',text,re.M))==2)
check('two_imported_axiom_audits',len(re.findall(r'^#print axioms ',text,re.M))==2)
(OUT/'endpoint_headers.json').write_text(json.dumps(headers,indent=2)+'\n')
result={'schema':'p196-f14-seven-root-source-binding-checks/v1','status':'PASS_TEXT_HASH_AND_EXACT_API_BINDINGS',
 'checks':len(checks),'passed':checks,'source_sha256':manifest['source_sha256'],
 'manifest_sha256':sha((P/'manifest.json').read_bytes()),'packet_files':27,
 'accepted_api_tuples':len(deps['accepted_api_tuples']),'preserved_parent_fields':71,
 'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'accepted_replays':0,'intake_calls':0,'archive_reads':0}
(OUT/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'status':result['status'],'sha256':sha((OUT/'verification.json').read_bytes())},indent=2))
