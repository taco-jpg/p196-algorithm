from pathlib import Path
import json, re, sys

R = Path('/workspace/scratch/494839441414')
D = R/'semantic_pending/phase21_seven_eight'
P = D/'packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse

PRE = 'P196.W20ScalarT240.'
checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    assert value, name
def save(name, value):
    text = value if isinstance(value, str) else json.dumps(value, ensure_ascii=False, indent=2)+'\n'
    path = P/name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return pin(text)

items = [
 ('Terminal21SevenEightAlgebra', D/'source/P196/W20ScalarT240/Terminal21SevenEightAlgebra.lean', None),
 ('Terminal21SevenEightActual', D/'source/P196/W20ScalarT240/Terminal21SevenEightActual.lean', None),
 ('Terminal25OtherFourthAlgebra', R/'root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25OtherFourthAlgebra.lean', ['Profile']),
 ('Terminal25OtherFourthActual', R/'root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25OtherFourthActual.lean', ['ActualProfile','caps_phase25_fourteen_profile']),
 ('Terminal17ElevenReturnClosed', R/'semantic_pending/phase17_eleven_return_closed/source/P196/W20ScalarT240/Terminal17ElevenReturnClosed.lean', ['ReducedProfile','ActualReducedProfile','ActualClosedProfile','caps_low11_high13_eleven_return_closed']),
 ('MovingColumnTrap', R/'semantic_pending/return_seven_tail_trap/source/P196/W20ScalarT240/MovingColumnTrap.lean', ['moving_no_trap']),
 ('ActualPrefixForward', R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt', ['caps_forward_prefix']),
 ('ColumnNormalization', R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt', ['lowCarryAt','highCarryAt','highDigitAt','highCarryAt_eq','highDigitAt_eq','edge_ports']),
 ('Terminal11LowWidthBoundary', R/'runtime_pending/low11_width_boundary/type_successor/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean', ['caps_low11_width_six']),
 ('Terminal76BoundaryAlgebra', R/'semantic_pending/phase17_eleven_high_fifth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt', ['step']),
 ('Spec', R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt', ['clock','advance','cut','scalarCarry','leftLow','edgeB','capsB'])
]
own, called, whole = [], [], []
for name, path, wanted in items:
    source = path.read_text()
    rel = ('source/' if wanted is None else 'reference/')+name+'.lean.txt'
    save(rel, source)
    whole.append({'module': PRE+name, 'source': pin(source), 'path': rel,
                  'original_path': str(path), 'source_text': source})
    records = parse(source, PRE+name, rel, wanted)[1]
    for record in records:
        ident, span = record['source_scoped_id'], record['span']
        ck(ident+' exact character span', source[span['char_start']:span['char_end']]==record['full'])
        ck(ident+' exact byte span', source.encode()[span['byte_start']:span['byte_end']].decode()==record['full'])
        ck(ident+' full partition', record['type']+record['separator']+record['body']==record['full'])
        for field in ['full','type','body']:
            ck(ident+' '+field+' identity', pin(record[field])==record[field+'_pin'])
    (own if wanted is None else called).extend(records)

# Equation-style norm has no top-level ':='; retain its correct whole definition.
spec = whole[-1]['source_text']
start = spec.index('def norm :')
end = spec.index('\ndef leftLow', start)
full = spec[start:end].rstrip()
split = full.index('\n  |')
norm = {'module': PRE+'Spec', 'name': 'norm', 'qualified_name': 'W20ScalarT240.norm',
        'source_scoped_id': PRE+'Spec:norm', 'kind': 'def', 'visibility': 'public',
        'source_file': whole[-1]['path'], 'source': pin(spec),
        'span': {'char_start':start,'char_end':start+len(full),
                 'byte_start':len(spec[:start].encode()),'byte_end':len(spec[:start+len(full)].encode())},
        'full':full,'type':full[:split],'separator':'\n','body':full[split+1:]}
for field in ['full','type','body']:
    norm[field+'_pin'] = pin(norm[field])
ck('norm whole equation partition',norm['type']+norm['separator']+norm['body']==norm['full'])
called.append(norm)

lookup = {w['module']:w for w in whole}
algebra, actual = whole[0]['source_text'], whole[1]['source_text']
ck('exact accepted OtherFourth Algebra', whole[2]['source']['git_blob']=='52ccceb3fb32e857b3ec1e92d772a6775044bfb9')
ck('exact accepted OtherFourth Actual', whole[3]['source']['git_blob']=='8625a862483d698ed3e2a4207f48e92278573d07')
ck('exact accepted closed return', whole[4]['source']['git_blob']=='3a07775e497d3e0cc4060f3f0d1288a830221db1')
ck('exact accepted moving trap', whole[5]['source']['git_blob']=='082efd58680a06e5cf43e670dde75d8b01879c20')
ck('exact accepted forward supplier',whole[6]['source']['git_blob']=='833866648ac7576893da7d2960736e2f97e4bd41')
ck('only two new finite certificates',algebra.count('decide +kernel')==2)
ck('no numerical evaluation in actual', 'decide +kernel' not in actual)
ck('all four actual forward edges',actual.count(':= caps_forward_prefix')==4 and all(
    f'{n} (by decide) 5 (by decide) hw {5 if n<24 else 4} (by decide)' in actual for n in range(21,25)))
ck('distinct actual suffix aliases',all(f'have {name}cut :' in actual for name in ['a','f','g','h','j']))
ck('same actual phase25 premise discharged internally','caps_phase25_fourteen_profile\n    width rows hc base hb' in actual)
ck('moving cut5 and destination cut4','5 (by decide) hw lo cut24 nextCut prevB' in actual and '(5-1)=1' in actual)
ck('shared moving24 scalar endpoint','(scalarCarry ((base+24+1)%240)) (5-1)=1' in actual)
ck('actual low normalization uses real inlet','leftLow (base+24) (cut (base+24))' in actual and 'leftLow_le_one' in actual)
ck('original fifth11 corollary derives width internally','Terminal11LowWidthBoundary.caps_low11_width_six' in actual)
ck('all arithmetic omega confined to scalar helpers',all('capsB' not in r['type'] for r in own if 'omega' in r['body']))
for record in own:
    if record['name']=='caps_low11_high13_eleven_phase21_eight_cut_zero':
        ck('original caller retained',all(t in record['type'] for t in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1','(base+17) []).getD 4 0=11','(base+21) []).getD 4 0=8']))
        ck('no extra original caller gate',not any(t in record['type'] for t in ['(hw','(profile','(entry25','(cut21']))
for source in [algebra,actual]:
    ck('no proof bypass '+pin(source)['git_blob'],not any(re.search(p,source) for p in [r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'native_decide']))

accepted = []
for checkpoint, name in [(279,'phase25_other_fourth_algebra_first'),(279,'phase25_other_fourth_actual_first'),(280,'phase17_eleven_closed_first')]:
    directory = R/f'root_pending/checkpoint{checkpoint}/native'/name
    receipt_text = (directory/'RECEIPT.json').read_text()
    receipt = json.loads(receipt_text)
    stdout, stderr = (directory/'STDOUT.txt').read_text(), (directory/'STDERR.txt').read_text()
    source = lookup[receipt['module']]
    raw = pin(Path(receipt['object']).read_bytes())
    prints = re.findall(r'^#print axioms (\S+)$',source['source_text'],re.M)
    namespace = re.search(r'^namespace (\S+)$',source['source_text'],re.M).group(1)
    ck(name+' exact first successful original',receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['original_invocations']==1 and receipt['source_git_blob']==source['source']['git_blob'])
    ck(name+' exact raw identity',raw['bytes']==receipt['object_bytes'] and raw['sha256']==receipt['object_sha256'])
    ck(name+' complete clean audits',all("'"+namespace+'.'+n+"'" in stdout for n in prints) and 'sorryAx' not in stdout and stderr=='')
    ck(name+' exact stdout identity',pin(stdout)['sha256']==receipt['stdout_sha256'])
    accepted.append({'module':receipt['module'],'source':source['source'],'raw':raw,'raw_path':receipt['object'],
      'receipt':save('accepted/'+name+'/RECEIPT.json',receipt_text),'stdout':save('accepted/'+name+'/STDOUT.txt',stdout),
      'actual_print_count':len(prints),'original_driver_print_count':receipt['axiom_prints']})

trap_path = R/'runtime_pending/actual_continuation/return_seven_tail_trap/ACCEPTED_ORIGINALS.json'
trap_text = trap_path.read_text()
trap = next(r for r in json.loads(trap_text) if r['module']==PRE+'MovingColumnTrap')
ck('moving accepted row source exact',trap['source']==whole[5]['source'])
objects_root = R/'root_pending/checkpoint235/native/objects'
trap_raw = pin((objects_root/'P196/W20ScalarT240/MovingColumnTrap.olean').read_bytes())
ck('moving accepted row raw exact',trap_raw==trap['object'])
accepted.append({'module':trap['module'],'source':trap['source'],'raw':trap_raw,
 'raw_path':str(objects_root/'P196/W20ScalarT240/MovingColumnTrap.olean'),
 'accepted_original_row':save('accepted/MovingColumnTrap.json',trap),
 'retained_inventory':{'path':str(trap_path),'pin':pin(trap_text)}})
forward_raw = pin((objects_root/'P196/W20ScalarT240/ActualPrefixForward.olean').read_bytes())
ck('official Forward raw exact',forward_raw['bytes']==106968 and forward_raw['sha256']=='19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7')
accepted.append({'module':PRE+'ActualPrefixForward','source':whole[6]['source'],'raw':forward_raw,
 'raw_path':str(objects_root/'P196/W20ScalarT240/ActualPrefixForward.olean'),
 'qualification':'Existing official accepted object, identity rechecked read-only; no recompilation or new original endpoint.'})

prints = {w['module']:re.findall(r'^#print axioms (\S+)$',w['source_text'],re.M) for w in whole[:2]}
counts = {'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':sum(map(len,prints.values()))}
api = save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
boundary = save('NATIVE_BOUNDARY.json',{'status':'TWO_NEW_SOURCES_ALL_DIRECT_PARENTS_ACCEPTED',
 'subjects':[{'module':w['module'],'source':w['source'],'path':w['original_path'],
              'imports':re.findall(r'^import (\S+)$',w['source_text'],re.M),'prints':prints[w['module']],
              'status':'NOT_INVOKED'} for w in whole[:2]],
 'order':[w['module'] for w in whole[:2]],'accepted_direct_imports':accepted,
 'objects_root':str(objects_root),'full_transitive_count_claimed':False,'native_owner':'Root',
 'author_native_calls':0,'diagnostic_calls':0,'accepted_recompilations':0})
review = save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':[
 'The only new finite statements are the eight-assignment row25 shape and sixteen-assignment four-suffix implication. Root must perform their first Lean kernel verification. No numerical diagnostic or previous classifier is evaluated here.',
 'The accepted phase25 third14 Profile is projected to the six fourth/carry pairs. The new transport uses the actual phase21 cut5=1 and distinct actual22/23/24 cut5 suffixes; the actual phase25 cut4 is independently bounded and linked.',
 'The surviving symbolic target is phase24.take5=[14,3,18,5,9], H24cut5=H25cut4=1. The actual low normalization is zero for either physical initial bit, and the previous reverse digit is (9+1)%10=0.',
 'The moving24 trap uses actual edges23→24 and24→25, the destination cut5−1=4, and the same B24 scalar exit. The width5 boundary is explicitly included.',
 'The original fifth11 corollary adds only the actual phase21 fifth=8 condition. Width6 is derived internally. The coefficient recurrence makes phase21 cut4 zero, selecting the first accepted closed return branch, and the new obstruction excludes cut5 one.',
 'All accepted source and object identities remain unchanged. No proof in the new Actual uses omega with a caps or full-profile context. P196 and the remaining fifth11 alternatives remain open.'
 ],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files = {str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index = save('INDEX.json',{'files':files})
handoff = save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',
 'sources':[{k:w[k] for k in ['module','source','original_path']} for w in whole[:2]],
 'api':api,'review':review,'index':index,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),
 'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','native_calls':0,'diagnostic_calls':0})
print(json.dumps({'sources':[w['source'] for w in whole[:2]],'handoff':handoff,'index':index,'api':api,'native_boundary':boundary,'counts':counts,'checks':len(checks),'files':len(files)+2}))
