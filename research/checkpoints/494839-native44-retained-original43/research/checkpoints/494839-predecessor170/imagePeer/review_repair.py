from pathlib import Path
import copy, hashlib, json, re, shutil

BASE = Path('/workspace/scratch/494839441414')
AUTHOR = BASE / 'root_native4_image_repair'
OUT = BASE / 'frontier_native4_image_repair_review'
PRIOR = BASE / 'frontier_clock_zero_incoming_column'
NATIVE = BASE / 'frontier_phase79_closing_repair/history'
TOOLCHAIN = BASE / 'runtime_native4_local_20261226'
MODULE = 'P196.W20ScalarT240.ClockZeroIncomingColumnImage'

def pin(value):
    b = value.encode() if isinstance(value, str) else value
    return {'git_blob': hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2)+'\n'
    path.write_text(text)
    return pin(text)

checks = []
def check(name, condition, evidence=None):
    checks.append({'name': name, 'pass': bool(condition), **({'evidence': evidence} if evidence is not None else {})})
    assert condition, name

def copy_file(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)

old = (AUTHOR/'history/ClockZeroIncomingColumnImage.lean.txt').read_text()
new = (AUTHOR/'source/ClockZeroIncomingColumnImage.lean.txt').read_text()
repair = json.loads((AUTHOR/'REPAIR.json').read_text())
check('original-full-source-pin', pin(old) == repair['before'])
check('current-full-source-pin', pin(new) == repair['after'])
check('exact-single-replacement', len(repair['replacements']) == 1)
r = repair['replacements'][0]
check('old-region-unique', old.count(r['old']) == r['occurrences'] == 1)
check('new-region-unique', new.count(r['new']) == 1)
check('whole-forward', old.replace(r['old'],r['new']) == new)
check('whole-inverse', new.replace(r['new'],r['old']) == old)
check('exact-sixteen-byte-insertion', len(new.encode())-len(old.encode()) == 16 and r['new'] == r['old'].replace('inwardWitness,','inwardWitness,Nat.one_ne_zero,'))
check('imports-exact', re.findall(r'^import (.+)$',old,re.M) == re.findall(r'^import (.+)$',new,re.M) == ['Std'])
check('namespace-exact', re.findall(r'^namespace (.+)$',old,re.M) == re.findall(r'^namespace (.+)$',new,re.M))
check('all-options-exact', re.findall(r'^set_option (.+)$',old,re.M) == re.findall(r'^set_option (.+)$',new,re.M))
prints = re.findall(r'^#print axioms (.+)$',new,re.M)
check('all-five-print-commands-exact', prints == re.findall(r'^#print axioms (.+)$',old,re.M) and len(prints) == 5)
check('no-source-axiom-or-proof-escape', not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s',new,re.M))
check('existing-kernel-case-unchanged', old.count('decide +kernel') == new.count('decide +kernel') == 1)

prior_api = json.loads((PRIOR/'COMPLETE_API.json').read_text())
old_records = [x for x in prior_api['own'] if x['module'] == MODULE]
check('all-nine-full-records', len(old_records) == 9)
check('independent-declaration-names', re.findall(r'^(?:def|theorem)\s+(\w+)',new,re.M) == [x['name'] for x in old_records])
current = []; pairs = []
for record in old_records:
    name = record['name']; full = record['full']
    check(name+'-old-full-slice', old.encode()[record['start_byte']:record['end_byte']].decode() == full)
    check(name+'-old-type-body-identity', record['type']+record['delimiter']+record['body'] == full)
    for kind in ['full','type','body']:
        check(name+'-old-'+kind+'-pin', pin(record[kind]) == record[kind+'_pin'])
    expected = full.replace(r['old'],r['new']) if name == 'witnesses_correct' else full
    check(name+'-new-full-unique', new.count(expected) == 1)
    start = len(new[:new.index(expected)].encode())
    entry = copy.deepcopy(record)
    entry.update(source=pin(new), start_byte=start, end_byte=start+len(expected.encode()), full=expected,
                 body=record['body'].replace(r['old'],r['new']) if name == 'witnesses_correct' else record['body'])
    entry['full_pin'] = pin(entry['full']); entry['body_pin'] = pin(entry['body'])
    check(name+'-public-type-exact', entry['type'] == record['type'] and entry['type_pin'] == record['type_pin'])
    check(name+'-new-type-body-identity', entry['type']+entry['delimiter']+entry['body'] == entry['full'])
    check(name+'-new-byte-slice', new.encode()[entry['start_byte']:entry['end_byte']].decode() == entry['full'])
    check(name+'-body-change-scope', (entry['body'] != record['body']) == (name == 'witnesses_correct'))
    current.append(entry); pairs.append({'name':name,'old_complete':record,'new_complete':entry})

basic_path = Path('/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/src/lean/Init/Data/Nat/Basic.lean')
basic = basic_path.read_text()
basic_full = 'protected theorem one_ne_zero : 1 ≠ (0 : Nat) :=\n  fun h => Nat.noConfusion h'
check('exact-added-lemma-full-source', basic.count(basic_full) == 1)
check('added-lemma-in-Nat-namespace', basic[:basic.index(basic_full)].rfind('namespace Nat') > basic[:basic.index(basic_full)].rfind('end Nat'))
observed = json.loads((TOOLCHAIN/'TOOLCHAIN_OBSERVED.json').read_text())
basic_row = next(x for x in observed['observed_entries'] if x['path'] == 'src/lean/Init/Data/Nat/Basic.lean')
check('added-lemma-observed-toolchain-bytes', basic_row['bytes'] == pin(basic)['bytes'])
check('added-lemma-observed-toolchain-sha256', basic_row['sha256'] == pin(basic)['sha256'])
check('toolchain-qualified-4-19', observed['reported_version'].startswith('Lean (version 4.19.0,') and observed['qualification']=='LOCAL_QUALIFIED_DISTRIBUTION_NOT_OFFICIAL_ASSET_REACQUIRED')

diag = (OUT/'history/ORIGINAL_STDOUT.txt').read_text()
result = json.loads((NATIVE/'NATIVE4_RESULT.json').read_text())
native_row = next(x for x in result['subjects'] if x['module'] == MODULE)
check('native-original-source-exact', native_row['source'] == pin(old))
check('native-original-failure', native_row['status']=='LOCAL_COMPILE_FAILED' and native_row['execution']['returncode']==1)
check('native-complete-stdout-pin', native_row['execution']['stdout']==pin(diag) and pin(diag)['git_blob']==repair['diagnostic'])
check('native-empty-stderr', native_row['execution']['stderr']['bytes']==0)
check('native-original-cost-retained', native_row['execution']['elapsed_seconds']==1.3201096249995317 and native_row['execution']['peak_rss_kib']==433128)
check('observed-if-one-zero-two-branches', diag.count('if 1 = 0 then')==2 and diag.count('error: omega could not prove the goal:')==2)
check('observed-sorry-from-failed-elaboration-preserved', 'sorryAx' in diag and not re.search(r'\bsorry\b',old))
check('current-source-never-claimed-executed', repair['native_status']=='NOT_INVOKED_CORRECTED_SOURCE')

for src,dst in [
 (AUTHOR/'source/ClockZeroIncomingColumnImage.lean.txt',OUT/'source/ClockZeroIncomingColumnImage.lean.txt'),
 (AUTHOR/'history/ClockZeroIncomingColumnImage.lean.txt',OUT/'history/ClockZeroIncomingColumnImage.lean.txt'),
 (AUTHOR/'REPAIR.json',OUT/'history/AUTHOR_REPAIR.json'),
 (PRIOR/'COMPLETE_API.json',OUT/'history/ORIGINAL_COMPLETE_API.json'),
 (PRIOR/'INDEX.json',OUT/'history/ORIGINAL_AUTHOR_INDEX.json'),
 (PRIOR/'HANDOFF.json',OUT/'history/ORIGINAL_AUTHOR_HANDOFF.json'),
 (TOOLCHAIN/'reviews/64e18897f60cb62048ddef3c0c9d952b5c5054c5.json',OUT/'history/ORIGINAL_SOURCE_PEER.json'),
 (NATIVE/'NATIVE4_HANDOFF.json',OUT/'history/NATIVE4_HANDOFF.json'),
 (NATIVE/'NATIVE4_INDEX.json',OUT/'history/NATIVE4_INDEX.json'),
 (NATIVE/'NATIVE4_RESULT.json',OUT/'history/NATIVE4_RESULT.json'),
 (basic_path,OUT/'reference/Init_Data_Nat_Basic.lean.txt')]:
    copy_file(src,dst)

inverse_pin = save(OUT/'WHOLE_SOURCE_INVERSE.json', {
 'schema':'p196-image-repair-independent-whole-inverse-v1','before':pin(old),'after':pin(new),
 'replacements':[r],'forward_whole_exact':True,'reverse_whole_exact':True})
api_pin = save(OUT/'COMPLETE_API.json', {
 'schema':'p196-image-repair-independent-complete-api-v1','status':'SOURCE_ONLY_REPAIR_REVIEW_NATIVE_PENDING',
 'source':pin(new),'own':current,
 'new_called_standard_lemma':{'name':'Nat.one_ne_zero','source_path':str(basic_path),'source':pin(basic),
   'full':basic_full,'type':'protected theorem one_ne_zero : 1 ≠ (0 : Nat) ',
   'delimiter':':=','body':'\n  fun h => Nat.noConfusion h','full_pin':pin(basic_full)},
 'toolchain_source_row':basic_row,'toolchain_observation':pin((TOOLCHAIN/'TOOLCHAIN_OBSERVED.json').read_bytes()),
 'toolchain_qualification':observed['qualification'],
 'retained_dependent_actual_types':[{'name':x['name'],'module':x['module'],'type':x['type'],'type_pin':x['type_pin'],'source':x['source']} for x in prior_api['own'] if x['module']!=MODULE],
 'dependent_actual_status':'Original Native4 blocked; source unchanged and NOT_INVOKED.',
 'prints':prints,'native_invocations':0})
comparison_pin = save(OUT/'COMPARISON.json', {
 'schema':'p196-image-proof-repair-independent-comparison-v1','checks':checks,'check_count':len(checks),
 'all_pass':all(x['pass'] for x in checks),'complete_declaration_pairs':pairs,
 'original_execution':native_row,'whole_inverse':inverse_pin,'complete_api':api_pin,
 'preparation_note':'A read-only metadata lookup initially addressed the integer entries count; the exact source row was then read from observed_entries. No source, proof, or runtime execution resulted.',
 'native_invocations':0,'model_or_query_invocations':0})
review_pin = save(OUT/'REVIEW.json', {
 'schema':'p196-native4-image-proof-repair-independent-review-v1',
 'status':'PASS_INDEPENDENT_COMPLETE_SOURCE_TYPE_INVERSE_AND_DIAGNOSTIC_REVIEW_NATIVE_PENDING',
 'current_source':pin(new),'historical_source':pin(old),'original_diagnostic':pin(diag),
 'prior_independent_source_review':'64e18897f60cb62048ddef3c0c9d952b5c5054c5',
 'comparison':comparison_pin,'api':api_pin,'whole_inverse':inverse_pin,'check_count':len(checks),
 'complete_declarations':9,'unchanged_declaration_bodies':8,'unchanged_public_types':9,'unchanged_prints':5,
 'findings':[
  'The only change is the exact 16-byte Nat.one_ne_zero, insertion in the existing simp-only list for l=1 and w nonzero.',
  'The complete native stdout reports the same unreduced if 1=0 in both fixed-high-port branches. The added qualified lemma is present in the exact locally observed Lean4.19 Init source and reduces that false condition before omega.',
  'After this reduction, write q=(w-1)/2 and e=(w-1)%2. Since 1<=w<=18, q<=8, e<=1 and 2q+e=w-1. The unchanged witness u=10*h+q has u<=18, (u+e)/10=h and (u+1)%10+(u+e)%10=w for h=0 or1. This is algebraic reasoning, not a new enumeration or proof invocation.',
  'Every type, import, option and print command is exact. The remaining eight declaration bodies and the previous actual-coupling source are unchanged.',
  'Original failure cost and sorryAx diagnostic are preserved. The prior source-only no-blocker conclusion is historical and does not override the observed native failure. The corrected source still requires its distinct native invocation.'
 ],
 'scope':'Independent narrow repair review, not a compile result or canonical acceptance.',
 'source_native_status':'NOT_INVOKED_CORRECTED_SOURCE','canonical_acceptance':False,
 'actions':{'Lean':0,'query':0,'scalar_enumeration':0,'old_proof_replay':0,'original_artifact_or_log_acquisition':0}})
files=[]
for p in sorted(OUT.rglob('*')):
    rel=str(p.relative_to(OUT))
    if p.is_file() and rel not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:
        files.append({'path':rel,**pin(p.read_bytes())})
original_index=json.loads((PRIOR/'INDEX.json').read_text())
for e in original_index['files']:
    files.append({**e,'path':'history/original-author-files/'+e['path'],'retained_exact_alias':True})
index_pin=save(OUT/'INDEX.json',{'schema':'p196-image-proof-repair-independent-index-v1','files':files,'review':review_pin,
 'original_author_packet_preserved':True})
handoff_pin=save(OUT/'HANDOFF.json',{'schema':'p196-image-proof-repair-independent-handoff-v1','status':'CLOSED_SOURCE_REVIEW_NATIVE_PENDING',
 'source':pin(new),'review':review_pin,'comparison':comparison_pin,'api':api_pin,'whole_inverse':inverse_pin,
 'index':index_pin,'files':len(files),'check_count':len(checks),'native_invocations':0})
print(json.dumps({'review':review_pin,'comparison':comparison_pin,'api':api_pin,'inverse':inverse_pin,'index':index_pin,'handoff':handoff_pin,'checks':len(checks),'files':len(files)}))
