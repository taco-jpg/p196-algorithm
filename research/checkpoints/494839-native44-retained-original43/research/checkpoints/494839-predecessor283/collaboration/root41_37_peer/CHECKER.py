from pathlib import Path
import json, re, sys
R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/root_cp282_future_peer'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R / 'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse
checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    assert value, name
def save(name, value):
    text = value if isinstance(value, str) else json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    path = P / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return pin(text)
def records(text, module, path, wanted=None):
    _, data = parse(text, module, path, wanted)
    for item in data:
        full = item['full']
        if '\nset_option ' in full:
            full = full.split('\nset_option ', 1)[0].rstrip()
            item['full'] = full
            item['span']['char_end'] = item['span']['char_start'] + len(full)
            item['span']['byte_end'] = item['span']['byte_start'] + len(full.encode())
            item['body'] = full[len(item['type']) + len(item['separator']):]
            for key in ('full', 'type', 'body'):
                item[key + '_pin'] = pin(item[key])
        if item['name'] == 'norm':
            split = full.index('\n  |')
            item['type'], item['separator'], item['body'] = full[:split], '\n', full[split+1:]
            for key in ('full', 'type', 'body'):
                item[key + '_pin'] = pin(item[key])
        ck(module + ':' + item['name'] + ':span', text[item['span']['char_start']:item['span']['char_end']] == full)
        ck(module + ':' + item['name'] + ':reconstruction', item['type'] + item['separator'] + item['body'] == full)
        ck(module + ':' + item['name'] + ':whole identity', item['source'] == pin(text))
    return data
root = R / 'root_pending/checkpoint282/source/P196/W20ScalarT240'
subjects = []
for name, expected, label, count in [
 ('Terminal41PairFutureAlgebra','bfc41a78f7ddc3f1c6eef862269163f9efa07154','phase41_pair_algebra_first',2),
 ('Terminal41PairFutureActual','cc484069cbf5e8bbab88027912010ea3832422a4','phase41_pair_actual_first',3),
 ('Terminal37TripleFutureAlgebra','a1c681269e12428b9f734f1864d978774a9035c9','phase37_triple_algebra_first',3),
 ('Terminal37TripleFutureActual','e28f21316c9ed1d8d1dcf9ef1618ec6b1291b509','phase37_triple_actual_first',6)]:
    path = root / (name + '.lean')
    text = path.read_text()
    ck(name + ':exact subject', pin(text)['git_blob'] == expected)
    ck(name + ':no proof bypass', not re.search(r'\bsorry\b|\badmit\b|^axiom\b|native_decide', text, re.M))
    subjects.append({'module':'P196.W20ScalarT240.' + name,'path':str(path),'source':pin(text),'whole_source':text,
      'own':records(text,'P196.W20ScalarT240.' + name,str(path)),
      'imports':re.findall(r'^import (.+)$',text,re.M),'options':re.findall(r'^set_option (.+)$',text,re.M),
      'prints':re.findall(r'^#print axioms (.+)$',text,re.M),'native_directory':'root_pending/checkpoint282/native/' + label,'audit_count':count})
specs = [
 ('Terminal37PairFutureAlgebra','root_pending/checkpoint280/source/P196/W20ScalarT240/Terminal37PairFutureAlgebra.lean',['PairProfile']),
 ('Terminal37PairFutureActual','root_pending/checkpoint280/source/P196/W20ScalarT240/Terminal37PairFutureActual.lean',['caps_phase37_pair_profile']),
 ('Terminal25WidthBoundary','root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25WidthBoundary.lean',['caps_width_four']),
 ('ExceptionalHead','runtime_pending/checkpoint266/accepted_third_graph/source/P196/W20ScalarT240/ExceptionalHead.lean',['caps_width_two','caps_head_bulk_except45']),
 ('HeadDomains','runtime_pending/checkpoint266/accepted_third_graph/source/P196/W20ScalarT240/HeadDomains.lean',['headDomain','caps_head_domain']),
 ('ShiftedColumnTrap','root_pending/checkpoint252/source/P196/W20ScalarT240/ShiftedColumnTrap.lean',['shifted_no_trap']),
 ('ActualPrefixForward','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['lowCarryAt','highCarryAt','highDigitAt','edge_ports','highCarryAt_eq','highDigitAt_eq']),
 ('Terminal76BoundaryAlgebra','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Tail','runtime_pending/checkpoint266/accepted_third_graph/source/P196/W20ScalarT240/Tail.lean',['leftLow_le_one']),
 ('Spec','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['norm','capsB','edgeB','leftLow','scalarCarry'])]
whole, called = [], []
for name, relative, wanted in specs:
    path = R / relative
    text = path.read_text()
    module = 'P196.W20ScalarT240.' + name
    whole.append({'module':module,'path':str(path),'source':pin(text),'source_text':text,'scope':'Accepted called interface; no proof replay.'})
    called.extend(records(text,module,str(path),wanted))

def native(label, directory, text, expected_prints):
    directory = R / directory
    receipt_text = (directory / 'RECEIPT.json').read_text()
    receipt = json.loads(receipt_text)
    out, err = (directory / 'STDOUT.txt').read_text(), (directory / 'STDERR.txt').read_text()
    ck(label + ':source receipt', receipt['source_git_blob'] == pin(text)['git_blob'] and receipt['source_sha256'] == pin(text)['sha256'] and receipt['source_bytes'] == pin(text)['bytes'])
    ck(label + ':sole successful original', receipt['status'] == 'PASS' and receipt['exit_code'] == 0 and receipt['original_invocations'] == 1)
    ck(label + ':stdout identity', pin(out)['sha256'] == receipt['stdout_sha256'])
    ck(label + ':stderr identity', pin(err)['sha256'] == receipt['stderr_sha256'] and err == '')
    ck(label + ':clean audits', len(re.findall(r'^\x27.*?\x27 (?:depends on axioms:|does not depend on any axioms)', out, re.M)) == expected_prints and not re.search(r'sorryAx|Lean\.ofReduceBool|error:', out))
    obj = Path(receipt['object']).read_bytes()
    ck(label + ':raw original identity', len(obj) == receipt['object_bytes'] and pin(obj)['sha256'] == receipt['object_sha256'])
    save('native/' + label + '/RECEIPT.json', receipt_text)
    save('native/' + label + '/STDOUT.txt', out)
    save('native/' + label + '/STDERR.txt', err)
    return {'receipt': pin(receipt_text), 'stdout': pin(out), 'stderr': pin(err), 'object': pin(obj), 'original_path': str(directory), 'status': 'PASS', 'elapsed_seconds': receipt['elapsed_seconds'], 'exact_audits': expected_prints, 'reviewer_invocations': 0}

bindings = [native(s['module'].rsplit('.',1)[1],s['native_directory'],s['whole_source'],s['audit_count']) for s in subjects]
api = save('COMPLETE_API.json', {'schema':'P196_BOUNDED_INDEPENDENT_SOURCE_API_V1','subjects':subjects,'called':called,'whole_sources':whole,'qualification':'Full new source and direct called-interface review; no accepted proof replay.'})

a41, s41, a37, s37 = [s['whole_source'] for s in subjects]
for label, text, tokens in [
 ('41 exceptional domain',s41,['headDigit (rows.getD (base+45) [])∈[4,9]','have h45 := caps_head_domain']),
 ('41 suffixes',s41,['41 (by decide) 2 (by decide) hw 2','42 (by decide) 2 (by decide) hw 2','43 (by decide) 2 (by decide) hw 2','44 (by decide) 2 (by decide) hw 1']),
 ('41 trap',s41,['(scalarCarry ((base+42+1)%240)) 2=1','hw lo cut42 nextCut prevB','rw [value42,cut42]']),
 ('37 same late witness',s37,['Terminal41PairFuture.ActualProfile rows base y v b41 w d41','late := ⟨y,b41,d41,s⟩']),
 ('37 suffixes',s37,['37 (by decide) 3 (by decide) hw 3','38 (by decide) 3 (by decide) hw 3','39 (by decide) 3 (by decide) hw 3','40 (by decide) 3 (by decide) hw 2']),
 ('37 gates',s37,['ucut.symm acut.symm rfl','cut39 ccut.symm (take_value _ _ 3 2','small38 small39 small40 (q41.symm.trans pair41)']),
 ('37 trap',s37,['(scalarCarry ((base+38+1)%240)) 3=1','hw lo cut38 nextCut prevB','(p.bcut.symm.trans route.2.1) (p.ccut.symm.trans c1)']),
 ('37 cover and correlation',a37,['x=10*u+3 ∨ x=10*u+8 ∨ (u=0 ∧ (x=4 ∨ x=9))','w=c ∧ q38='])]:
    for token in tokens:
        ck(label + ':' + token,token in text)
ck('41 no bulk head45 substitution','caps_head_bulk_except45 width rows hc (base+45)' not in s41)
ck('37 width derived','Terminal25WidthBoundary.caps_width_four width rows hc' in s37)
ck('37 exactly two closed certificate cells',a37.count('decide +kernel')==2)
for subject,binding in zip(subjects,bindings):
    output = (R / subject['native_directory'] / 'STDOUT.txt').read_text()
    namespace = re.search(r'^namespace (\S+)',subject['whole_source'],re.M).group(1)
    seen = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",output,re.M)
    ck(subject['module'] + ':ordered audit selectors',seen==[namespace+'.'+n for n in subject['prints']])

review = save('REVIEW.json',{
 'status':'INDEPENDENT_SOURCE_AND_SAME_ROW_REVIEW_CLOSED_NO_AMENDMENT',
 'subjects':[s['source'] for s in subjects],'api':api,'native':bindings,
 'findings':[
  'All profile and carry consequences retain the original caps/rows/base caller. Width2 or width3 is derived internally. The two intentionally generic trap endpoints retain their literal prefixes and true actual cut hypotheses.',
  'Phase41 uses global bulk heads only at41..44. Head45 remains in the exact accepted domain{4,9}. Four distinct actual depth2 suffixes produce crop depths2,2,2,1.',
  'The exceptional41 finite arm gives actual Q42[4,9] and H42cut2=H43cut2=1. Its shifted42 trap uses SAME edges41->42 and42->43, lowB0 and previous reflected digit0. C keeps depth2 and scalarCarry((t+1)%240).',
  'The retained RegularProfile gives Q41second=3+4*H41cut2+H43cut2 together with all correlated Q42..45 rows and independent suffix identities.',
  'Phase37 obtains its pair/cut2 data from one accepted actual37 witness, and its row41/cut41/cut43 data from one accepted actual41 witness. The latter complete witness is retained in ActualProfile.late.',
  'The actual Q37 third coefficient is copied and bounded from the SAME row. Four independent depth3 suffixes belong to phases37..40; the moving40 result is cropped to depth2. No different-base unknown rows are identified.',
  'The two quotient gates come from SAME-row recurrences at index2: actual cut37 binds u/a; actual cut39 binds its accepted cut2=1 and actual c. All old pairs are exact crops of these rows.',
  'The finite37 cover is u0:{3,4,8,9}, u1:{13,18}. Its stronger profile retains H39cut3=H43cut2, complete future rows and the high-route Q38[6,3,9] with H38cut3=1.',
  'If H41cut2=H43cut2=1, that SAME high route gives H39cut3=1. Shifted38 then uses actual edges37->38 and38->39 at depth3 with lowB0/previous reflected digit0 and the exact destination scalar; no moving index-minus-one substitution occurs.',
  'Q41second8 is excluded using the exact formula and actual Fin2 bounds. No additional selection, future gate, fixed-chain or width premise is introduced.',
  'All four native receipts,14 exact source-selected audits and raw identities match. The phase37 algebra driver counted1 while its retained output has3 including2 empty-axiom audits; the receipt remains unchanged.',
  'No mathematical or caller defect was found. This bounded review performs zero source edits, compiler calls, numerical diagnostics or saved-query replays.'
 ],'concrete_defects':[],'reviewer_native_calls':0,'reviewer_query_calls':0})

own_bindings = []
for path,expected,label,count in [
 ('semantic_pending/phase17_eleven_three/source/P196/W20ScalarT240/Terminal17ElevenThreeAlgebra.lean','f6c74e8c332ee1dbf5f53941c54fd39d7ddb7b92','phase17_eleven_three_algebra_first',2),
 ('semantic_pending/phase17_eleven_three/append_repair/source/P196/W20ScalarT240/Terminal17ElevenThreeActual.lean','77ec3c1876af5122bea353f0084cc0fd2c956dda','phase17_eleven_three_actual_first',3)]:
    text = (R/path).read_text()
    ck('own adoption:'+label,pin(text)['git_blob']==expected)
    own_bindings.append({'source':pin(text),'path':str(R/path),'native':native(label,'root_pending/checkpoint282/native/'+label,text,count)})
own = save('OWN_PHASE17_ELEVEN_THREE_ADOPTION.json',{'status':'ADDITIVE_ACCEPTED_ORIGINAL_BINDING','sources':own_bindings,'author_handoff':'351dba3f8d3026607c926cd9ee35fd3821438283','author_index':'06b3260f193824306a7e807c6279af3c282dcb39','qualification':'Separate author adoption, not independent peer credit. Earlier Actual predecessor remains uninvoked; zero accepted replay.'})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files = {str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index = save('INDEX.json',{'schema':'P196_BOUNDED_PEER_INDEX_V1','files':files})
handoff = save('HANDOFF.json',{'status':'ROOT41_37_INDEPENDENT_REVIEW_CLOSED_WITH_SEPARATE_AUTHOR_ADOPTION','review':review,'api':api,'index':index,'own_adoption':own,'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'subjects':4,'own_declarations':sum(len(s['own']) for s in subjects),'called_declarations':len(called),'whole_suppliers':len(whole),'exact_subject_audits':14,'reviewer_native_calls':0,'reviewer_query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'api':api,'checks':len(checks),'files':len(files)+2},ensure_ascii=False))
