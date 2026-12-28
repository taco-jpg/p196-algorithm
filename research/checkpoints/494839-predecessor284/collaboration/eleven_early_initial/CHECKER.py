from pathlib import Path
import json, re, sys
R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase17_eleven_early_sixth'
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

names = [
 ('Terminal17ElevenEarlySixthAlgebra','5d318113a20b1f96d7bfb923ded8589403c50b66'),
 ('Terminal17ElevenEarlySixthActual','b1e5a9e4483615acdfeeaae45639a4ea992ffdf3'),
 ('Terminal17ElevenSixthEightNine','0cfa97ee4bd275073e7da446b5ae8f332066268c')]
subjects, own = [], []
for name,expected in names:
    path = D / 'source/P196/W20ScalarT240' / (name+'.lean')
    text = path.read_text()
    ck(name+':source identity',pin(text)['git_blob']==expected)
    ck(name+':no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',text,re.M))
    data = records(text,'P196.W20ScalarT240.'+name,str(path))
    own.extend(data)
    subjects.append({'module':'P196.W20ScalarT240.'+name,'path':str(path),'source':pin(text),
      'source_text':text,'declarations':data,'imports':re.findall(r'^import (.+)$',text,re.M),
      'options':re.findall(r'^set_option (.+)$',text,re.M),'audits':re.findall(r'^#print axioms (.+)$',text,re.M),
      'native_status':'NOT_INVOKED','native_owner':'Root'})
    save('source/'+name+'.lean.txt',text)

specs = [
 ('Terminal13TwelveSixthAlgebra','runtime_pending/high13_fifth12/source02/P196/W20ScalarT240/Terminal13TwelveSixthAlgebra.lean',['sixth14','sixth15','sixth16','fifth17']),
 ('Terminal17HighSixthAlgebra','root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal17HighSixthAlgebra.lean',['sourceFifth','row18','row19','row20','row21','row22','SixthCover']),
 ('Terminal25OtherFourthAlgebra','root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25OtherFourthAlgebra.lean',['Profile']),
 ('Terminal13FourteenSixthRefined','root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal13FourteenSixthRefined.lean',['caps_low11_high13_fourteen_cuts']),
 ('Terminal17ElevenSixthActual','semantic_pending/phase17_eleven_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthActual.lean',['caps_low11_high13_eleven_sixth_upper']),
 ('ShiftedColumnDualTrap','frontier_pending/phase5_six_four_dual/source/P196/W20ScalarT240/ShiftedColumnDualTrap.lean',['shifted_no_dual_trap']),
 ('Terminal17ElevenReturnClosed','semantic_pending/phase17_eleven_return_closed/source/P196/W20ScalarT240/Terminal17ElevenReturnClosed.lean',['ReducedProfile','ActualReducedProfile','ActualCutLinks','ActualClosedProfile','caps_low11_high13_eleven_return_cuts','caps_low11_high13_eleven_return_closed']),
 ('Terminal25OtherFourthActual','root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25OtherFourthActual.lean',['ActualProfile','caps_phase25_fourteen_profile']),
 ('Terminal13TwelveSixthActual','runtime_pending/high13_fifth12/actual_local_step_repair/source/P196/W20ScalarT240/Terminal13TwelveSixthActual.lean',['ActualProfile','caps_high13_sixth_seventh_profile']),
 ('Terminal17HighSixthActual','runtime_pending/high17_sixth/source/P196/W20ScalarT240/Terminal17HighSixthActual.lean',['ActualProfile','caps_low11_high13_sixth_profile']),
 ('Terminal17ElevenSixthAlgebra','semantic_pending/phase17_eleven_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthAlgebra.lean',['index_eleven']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/source/P196/W20ScalarT240/Terminal11LowWidthExtension.lean',['caps_low11_high13_width_seven']),
 ('ActualPrefixForward','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['lowCarryAt','highCarryAt','highDigitAt','edge_ports','highCarryAt_eq','highDigitAt_eq']),
 ('Terminal76BoundaryAlgebra','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Tail','runtime_pending/checkpoint266/accepted_third_graph/source/P196/W20ScalarT240/Tail.lean',['leftLow_le_one']),
 ('Spec','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['norm','capsB','edgeB','leftLow','scalarCarry'])]
whole, called = [], []
for name,relative,wanted in specs:
    path = R/relative
    text = path.read_text()
    module = 'P196.W20ScalarT240.'+name
    whole.append({'module':module,'path':str(path),'source':pin(text),'source_text':text})
    called.extend(records(text,module,str(path),wanted))
    save('reference/'+name+'.lean.txt',text)

native_dirs = {
 'Terminal13TwelveSixthAlgebra':'root_pending/checkpoint276/native/high13_twelve_sixth_algebra_first',
 'Terminal17HighSixthAlgebra':'root_pending/checkpoint278/native/phase17_high_sixth_cells_first',
 'Terminal25OtherFourthAlgebra':'root_pending/checkpoint279/native/phase25_other_fourth_algebra_first',
 'Terminal13FourteenSixthRefined':'root_pending/checkpoint278/native/high13_fourteen_record_first',
 'Terminal17ElevenSixthActual':'root_pending/checkpoint279/native/phase17_eleven_sixth_actual_first',
 'Terminal17ElevenReturnClosed':'root_pending/checkpoint280/native/phase17_eleven_closed_first',
 'Terminal25OtherFourthActual':'root_pending/checkpoint279/native/phase25_other_fourth_actual_first'}
accepted = []
by_module = {x['module'].rsplit('.',1)[1]:x for x in whole}
for name,directory in native_dirs.items():
    path = R/directory/'RECEIPT.json'
    rt = path.read_text()
    r = json.loads(rt)
    source = by_module[name]['source']
    ck(name+':accepted source receipt',r['source_git_blob']==source['git_blob'] and r['source_sha256']==source['sha256'])
    ck(name+':accepted original',r['status']=='PASS' and r['exit_code']==0)
    obj = Path(r['object']).read_bytes()
    ck(name+':accepted raw identity',len(obj)==r['object_bytes'] and pin(obj)['sha256']==r['object_sha256'])
    save('accepted/'+name+'.json',rt)
    accepted.append({'module':'P196.W20ScalarT240.'+name,'source':source,'receipt':pin(rt),'receipt_path':str(path),'raw':pin(obj),'object_path':r['object'],'mode':'RESTORE_ONLY'})
dual_path = R/'runtime_pending/actual_continuation/phase5_six_four_dual/ACCEPTED_ORIGINALS.json'
dual_rows = json.loads(dual_path.read_text())
dual = next(r for r in dual_rows if r['module'].endswith('.ShiftedColumnDualTrap'))
ck('ShiftedColumnDualTrap source row',dual['source']['git_blob']==by_module['ShiftedColumnDualTrap']['source']['git_blob'])
objpath = R/'root_pending/checkpoint235/native/objects/P196/W20ScalarT240/ShiftedColumnDualTrap.olean'
obj = objpath.read_bytes()
ck('ShiftedColumnDualTrap raw row',pin(obj)['sha256']==dual['object']['sha256'] and len(obj)==dual['object']['bytes'])
dual_pin = save('accepted/ShiftedColumnDualTrap.json',dual)
accepted.append({'module':dual['module'],'source':dual['source'],'accepted_row':dual_pin,'raw':pin(obj),'object_path':str(objpath),'mode':'RESTORE_ONLY'})

algebra, early, late = [s['source_text'] for s in subjects]
for label,text,tokens in [
 ('early real omitted suffixes',early,['13 (by decide) 7 (by decide) hw 7','14 (by decide) 7 (by decide) hw 7','15 (by decide) 7 (by decide) hw 7','16 (by decide) 7 (by decide) hw 6']),
 ('early same-row gates',early,['cut13six ecut.symm p.yval.symm','cut15six ccut.symm (take_value _ _ 7 6','Terminal13FourteenSixth.caps_low11_high13_fourteen_cuts']),
 ('early shifted14 exact tuple',early,['(scalarCarry ((base+14+1)%240)) 7=0','hw lo cut14 highC previous','rw [value14,cut14]']),
 ('late actual suffixes',late,['21 (by decide) 5 (by decide) hw 5','22 (by decide) 5 (by decide) hw 5','23 (by decide) 5 (by decide) hw 5','24 (by decide) 5 (by decide) hw 4']),
 ('late actual same-carry equality',late,['p.inner21.symm.trans (links.1.trans p.inner19)','Terminal25OtherFourth.caps_phase25_fourteen_profile']),
 ('final original caller',late,['caps_low11_high13_eleven_sixth_eight_or_nine','caps_low11_high13_eleven_sixth_cut_profile','caps_low11_high13_eleven_return_ten'])]:
    for token in tokens:
        ck(label+':'+token,token in text)
ck('exact audit counts',[len(s['audits']) for s in subjects]==[8,4,6])
ck('new finite certificates remain kernel proofs',algebra.count('decide +kernel')==7)
ck('actual files contain no numerical certificate',all('decide +kernel' not in s for s in [early,late]))
ck('three-source dependency order',all(imp not in {q['module'] for q in subjects[j+1:]} for j,s in enumerate(subjects) for imp in s['imports']))

all_direct = {imp for s in subjects for imp in s['imports']}
accepted_modules = {a['module'] for a in accepted}
new_modules = {s['module'] for s in subjects}
ck('all direct imports exactly bound',all_direct-new_modules == accepted_modules)
ck('eight accepted direct imports',len(accepted)==8)
for a in accepted:
    common = R/'root_pending/checkpoint235/native/objects'/Path(*a['module'].split('.')).with_suffix('.olean')
    ck(a['module']+':common restore identity',pin(common.read_bytes())==a['raw'])
    a['common_object_path'] = str(common)

history_source = (R/'runtime_pending/high13_fourteen/source02/P196/W20ScalarT240/Terminal13FourteenSixthRefined.lean').read_text()
history_receipt = (R/'root_pending/checkpoint278/native/high13_fourteen_refined_first/RECEIPT.json').read_text()
inverse = json.loads((R/'root_pending/checkpoint278/research/FOURTEEN_RECORD_REPAIR.json').read_text())
current_source = by_module['Terminal13FourteenSixthRefined']['source_text']
ck('fourteen inverse exact',history_source.replace(inverse['original_block'],inverse['successor_block'])==current_source)
old_call = records(history_source,'P196.W20ScalarT240.Terminal13FourteenSixthRefined','retained_7dbf',['caps_low11_high13_fourteen_cuts'])[0]
new_call = next(x for x in called if x['name']=='caps_low11_high13_fourteen_cuts')
ck('fourteen called theorem whole block unchanged',old_call['full']==new_call['full'])
save('history/Terminal13FourteenSixthRefined.7dbf.lean.txt',history_source)
save('history/FourteenFailedReceipt.json',history_receipt)
save('history/FourteenAcceptedProofOnlyInverse.json',inverse)

api = save('COMPLETE_API.json',{
 'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':subjects,'own_declarations':own,
 'called_declarations':called,'whole_suppliers':whole,
 'qualification':'Complete current source and called-interface binding. Accepted suppliers are restored only. No independent peer or new native outcome is asserted.'})

contract = save('CONTRACT.json',{
 'status':'SOURCE_ONLY_COMPLETE_NOT_INVOKED','api':api,
 'caller':'Original SAME caps/rows/base in {0,80,160}, low11 prefix [1,7,5*k11], actual H13cut4=1, actual Q17fifth=11. All needed widths are derived internally.',
 'conclusions':[
  'Actual Q17sixth belongs to {8,9}; the paired H17cut6 values are 1 and 0 respectively.',
  'Actual H19cut5=1, H21cut4=1 and H23cut4=0.',
  'The SAME actual return rows are Q21[9,5,13,8], Q22[18,11,6,18], Q23[16,11,8,15], Q24[14,3,18,10], Q25[8,12,10].'
 ],
 'proof_connections':[
  'The accepted early13 scalar profile plus the accepted sixth14 refinement restrict Q13sixth/H13cut6 to (12,1) or (17,0), and gives H15cut6=0. The new finite statement explicitly retains the other original suffix bits.',
  'Four actual edges13..16 use independent depth7 omitted carries and crop depths7,7,7,6. Recurrences at index6 supply the two gates from actual H13cut6 and H15cut6; the accepted late sixth upper bound supplies only the numeric upper9.',
  'The SeventhProfile gives lower5 and retains complete row14..16 literals for sixth5/6. Sixth5 gives Q14[17,12,12,17,5,15,9] with H14cut7=H15cut7=0. Shifted14 dual uses the SAME edges13->14 and14->15, B low1 and previous reflected digit9, C depth7 and the true destination scalarCarry.',
  'Sixth6 joins the accepted H21cut4=H19cut5 through the same95a witness. Its small scalar gate gives Q21[9,5,13,7,9] with H21cut5=0. Four independent actual edges21..24 give Q25[8,12,14,7+g23]. Accepted fourteen-fourth profile forces at least11, contradicting g23<2.',
  'Sixth7 has no scalar assignment compatible with that exact same-row H21cut4=H19cut5 equality. No future selection assumption is added.',
  'The remaining8/9 alternatives inherit their H17cut6 correlations from the accepted SixthCover; a four-assignment row19 identity forces H19cut5=1. The accepted full actual return then selects its high arm without reproducing the return proof.'
 ],
 'new_finite_scope':{'early_selection':304,'seventh_i0':304,'seventh_i1':304,'six_gate':32,'seven_incompatible':32,'nine_tail_rows':8,'eight_nine_cut19':4},
 'qualifications':[
  'These are new source-level kernel certificates and actual adapters. No Lean or numerical diagnostic has been run by the author.',
  'The conclusion is a restriction of the fifth11 arm, not a contradiction of the full arm or a P196 result.',
  'The draft receipt check caught historical7dbf as rejected. Current metadata binds accepted12ac and verifies the exact proof-only inverse and unchanged called theorem. No new source bytes changed in this correction.'
 ],
 'source_edits_after_freeze':0,'author_native_calls':0,'author_numerical_queries':0})

boundary = save('NATIVE_BOUNDARY.json',{
 'schema':'P196_NEW_NATIVE_SEQUENCE_WITH_EXACT_ACCEPTED_DIRECT_IMPORTS_V1',
 'status':'READY_FOR_ROOT_FIRST_NATIVE_INTAKE','native_owner':'Root',
 'new_sources':[{'module':s['module'],'source':s['source'],'path':s['path'],'imports':s['imports'],'audits':s['audits'],'native_status':'NOT_INVOKED'} for s in subjects],
 'new_source_count':3,'expected_source_audits':[8,4,6],'expected_total_audits':18,
 'accepted_direct_imports':accepted,'accepted_direct_count':8,
 'transitive_count':None,'transitive_count_qualification':'No fresh full transitive count is claimed. Root common objects already provide the accepted cones; this boundary binds every direct import and complete called source.',
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),
 'limits_unchanged':{'maxHeartbeats':8000000,'maxRecDepth':100000},
 'accepted_import_mode':'RESTORE_ONLY','author_native_calls':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files = {str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index = save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff = save('HANDOFF.json',{
 'status':'THREE_SOURCE_FIFTH11_EARLY_LATE_RESTRICTION_SOURCE_ONLY',
 'subjects':[{'module':s['module'],'source':s['source'],'path':s['path']} for s in subjects],
 'api':api,'contract':contract,'native_boundary':boundary,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,
 'own_declarations':len(own),'called_declarations':len(called),'whole_suppliers':len(whole),
 'exact_audits':18,'author_native_calls':0,'author_queries':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'contract':contract,'native_boundary':boundary,'checks':len(checks),'files':len(files)+2},ensure_ascii=False))
