from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_eleven_nine_ports';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
items=[
 ('ShiftedColumnDeadEnds',D/'source/P196/W20ScalarT240/ShiftedColumnDeadEnds.lean',None),
 ('Terminal17ElevenNinePortsAlgebra',D/'source/P196/W20ScalarT240/Terminal17ElevenNinePortsAlgebra.lean',None),
 ('Terminal17ElevenNinePortsActual',D/'source/P196/W20ScalarT240/Terminal17ElevenNinePortsActual.lean',None),
 ('ShiftedColumnDualTrap',R/'frontier_pending/phase5_six_four_dual/source/P196/W20ScalarT240/ShiftedColumnDualTrap.lean',['take_getD','getD_bound','destination_bound','nonmoving_cell','shifted_cell','shifted_no_dual_trap']),
 ('ShiftedColumnTrap',R/'root_pending/checkpoint252/source/P196/W20ScalarT240/ShiftedColumnTrap.lean',['actualState']),
 ('MovingColumnDeadEnds',R/'root_pending/checkpoint264/source/P196/W20ScalarT240/MovingColumnDeadEnds.lean',['LowDeadEnd','trace_no_dead_end']),
 ('Terminal17HighSixthAlgebra',R/'root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal17HighSixthAlgebra.lean',['sourceFifth','row18','row19','row20','row21','row22']),
 ('Terminal17HighSixthActual',R/'runtime_pending/high17_sixth/source/P196/W20ScalarT240/Terminal17HighSixthActual.lean',['ActualProfile','caps_low11_high13_sixth_profile']),
 ('Terminal17ElevenSixthAlgebra',R/'semantic_pending/phase17_eleven_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthAlgebra.lean',['index_eleven']),
 ('Terminal17ElevenSixthActual',R/'semantic_pending/phase17_eleven_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthActual.lean',['caps_low11_high13_eleven_cut5_zero']),
 ('Terminal17ElevenReturnClosed',R/'semantic_pending/phase17_eleven_return_closed/source/P196/W20ScalarT240/Terminal17ElevenReturnClosed.lean',['ActualCutLinks','caps_low11_high13_eleven_return_cuts']),
 ('ActualPrefixForward',R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization',R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['lowCarryAt','highCarryAt','highDigitAt','highCarryAt_eq','highDigitAt_eq','edge_ports','column_equations','lowCarryAt_le_one','highCarryAt_le_one','highDigitAt_lt_ten']),
 ('Terminal11LowWidthBoundary',R/'runtime_pending/low11_width_boundary/type_successor/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('Terminal76BoundaryAlgebra',R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Tail',R/'frontier_pending/phase5_six_four_dual/packet/reference/P196/W20ScalarT240/Tail.lean.txt',['rawWindow_getD']),
 ('Spec',R/'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['clock','advance','cut','scalarCarry','leftLow','edgeB','capsB'])]
own=[];called=[];whole=[]
for name,path,wanted in items:
 s=path.read_text();rel=('source/' if wanted is None else 'reference/')+name+'.lean.txt';save(rel,s)
 whole.append({'module':pre+name,'source':pin(s),'path':rel,'original_path':str(path),'source_text':s})
 rs=parse(s,pre+name,rel,wanted)[1]
 for r in rs:
  if '\nset_option ' in r['full']:
   full=r['full'].split('\nset_option ')[0].rstrip();r['full']=full;r['body']=full[len(r['type']+r['separator']):]
   r['span']['char_end']=r['span']['char_start']+len(full);r['span']['byte_end']=r['span']['byte_start']+len(full.encode())
   for f in ['full','type','body']:r[f+'_pin']=pin(r[f])
  n=r['source_scoped_id'];sp=r['span'];ck(n+':span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+':partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+':'+f,pin(r[f])==r[f+'_pin'])
 (own if wanted is None else called).extend(rs)
spec=whole[-1]['source_text'];start=spec.index('def norm :');end=spec.index('\ndef leftLow',start);full=spec[start:end].rstrip();split=full.index('\n  |')
norm={'module':pre+'Spec','name':'norm','qualified_name':'W20ScalarT240.norm','source_scoped_id':pre+'Spec:norm','kind':'def','visibility':'public','source_file':whole[-1]['path'],'source':pin(spec),'span':{'char_start':start,'char_end':start+len(full),'byte_start':len(spec[:start].encode()),'byte_end':len(spec[:start+len(full)].encode())},'full':full,'type':full[:split],'separator':'\n','body':full[split+1:]}
for f in ['full','type','body']:norm[f+'_pin']=pin(norm[f])
ck('norm equation partition',norm['type']+norm['separator']+norm['body']==norm['full']);called.append(norm)
generic,algebra,actual=[w['source_text'] for w in whole[:3]];lookup={w['module']:w for w in whole}
ck('exact accepted shiftedDual',whole[3]['source']['git_blob']=='8cd1f60955da861be20a684a6ba09e900ad109be')
ck('exact accepted dead ends',whole[5]['source']['git_blob']=='1916a7f10d400c18816cf4be71c6e6ab73ffc8b4')
ck('exact accepted high-sixth Algebra',whole[6]['source']['git_blob']=='0c3af5256248ea0555823a79cec4e6e7cdc0ccf8')
ck('exact accepted high-sixth Actual',whole[7]['source']['git_blob']=='95a1ff809402f49b237edac33755dcd671f9e1eb')
ck('exact accepted closed11',whole[10]['source']['git_blob']=='3a07775e497d3e0cc4060f3f0d1288a830221db1')
accepted_helpers={r['name']:r for r in called if r['module']==pre+'ShiftedColumnDualTrap'}
for r in own:
 if r['module']==pre+'ShiftedColumnDeadEnds' and r['visibility']=='private':ck('retained accepted helper:'+r['name'],r['full']==accepted_helpers[r['name']]['full'])
old=whole[3]['source_text'];body=old[old.index('  rcases edge_ports',old.index('theorem shifted_no_dual_trap')):];body=body[:body.index('  have sharedExit')]
ck('retained exact actual column extraction body',body in generic)
ck('new bridge reuses accepted trace, no induction','MovingColumnDeadEnds.trace_no_dead_end width i' in generic and 'induction ' not in generic[generic.index('theorem shifted_columns'):])
ck('nonadvancing destination keeps cut i','(scalarCarry ((t+1)%240)) i=0' in generic)
ck('same A scalar endpoint','endA.trans exitA.symm' in generic and '(actualState t A B C width).loA=(actualState t A B C width).hiA' in generic)
ck('three small new kernel statements',algebra.count('decide +kernel')==3)
ck('exact new source family fixed','row21 1 9 0' in algebra and 'row19 1 9 0' in algebra)
ck('phase18 actual same row tuple',"edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw\n    lowA highA lowB cut18 highC previous" in actual)
ck('phase18 destination true scalar depth6','(scalarCarry ((base+18+1)%240)) 6=0' in actual)
ck('phase18 previous digit uses actual B cut','rw [value18,cut18]' in actual)
ck('new original caller derives width','Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry' in actual)
ck('phase22 suffix bound to inherited same actual f','Fin.ext (fcut.trans p.fcut.symm)' in actual)
ck('phase23 new cut separate actual g','let g : Fin 2 := ⟨highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5' in actual)
ck('cut21 and23 derived internally from accepted links','links.1.trans one19' in actual and 'remaining_zero _ _ links.2.1 one19' in actual)
ck('dead branch uses same captured cuts','q17 cut17 cut18 (p.ccut.symm.trans c0)' in actual)
ck('all full selected rows retained',all('q'+str(n)+' :' in actual for n in range(17,24)))
for r in own:
 if r['module']==pre+'Terminal17ElevenNinePortsActual' and 'omega' in r['body']:ck('small-only arithmetic:'+r['name'],'capsB' not in r['type'])
 if r['name']=='caps_low11_high13_eleven_sixth_nine_profile':
  ck('no added caller gate',not any(x in r['type'] for x in ['(hw','(cut','(gate','(profile']) and all(x in r['type'] for x in ['capsB width rows=true','[1,7,5*k11.val]','(base+17) []).getD 5 0=9']))
for w in whole[:3]:ck('no bypass:'+w['module'],not re.search(r'\bsorry\b|\badmit\b|^axiom\b|native_decide',w['source_text'],re.M))
accepted=[]
for label,path in [
 ('moving_dead_ends',R/'root_pending/checkpoint264/native/moving_dead_ends_first/RECEIPT.json'),
 ('high_sixth_algebra',R/'runtime_pending/high17_sixth/packet/accepted/0c3af5256248/RECEIPT.json'),
 ('closed_eleven',R/'root_pending/checkpoint280/native/phase17_eleven_closed_first/RECEIPT.json')]:
 rt=path.read_text();rec=json.loads(rt);w=lookup[rec['module']];raw=pin(Path(rec['object']).read_bytes())
 ck(label+':accepted exact source',rec['status']=='PASS' and rec['exit_code']==0 and rec['source_git_blob']==w['source']['git_blob'])
 ck(label+':accepted exact raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
 accepted.append({'module':rec['module'],'source':w['source'],'raw':raw,'raw_path':rec['object'],'receipt':save('accepted/'+label+'/RECEIPT.json',rt),'status':'ACCEPTED_RESTORE_ONLY'})
rows_path=R/'runtime_pending/actual_continuation/phase5_six_four_dual/ACCEPTED_ORIGINALS.json';rows=json.loads(rows_path.read_text());row=next(r for r in rows if r['module']==pre+'ShiftedColumnDualTrap')
objroot=R/'root_pending/checkpoint235/native/objects';obj=objroot/'P196/W20ScalarT240/ShiftedColumnDualTrap.olean';raw=pin(obj.read_bytes())
ck('ShiftedDual accepted row matches',row['source']==whole[3]['source'] and raw==row['object'])
accepted.append({'module':row['module'],'source':row['source'],'raw':raw,'raw_path':str(obj),'original_row':row,'status':'ACCEPTED_RESTORE_ONLY'})
save('accepted/SHIFTED_DUAL_ROW.json',row)
prints={w['module']:re.findall(r'^#print axioms (\S+)$',w['source_text'],re.M) for w in whole[:3]};counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':sum(map(len,prints.values()))}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
boundary=save('NATIVE_BOUNDARY.json',{'status':'THREE_NEW_SOURCES_ACCEPTED_EXTERNAL_DIRECT_PARENTS','subjects':[{'module':w['module'],'source':w['source'],'path':w['original_path'],'imports':re.findall(r'^import (\S+)$',w['source_text'],re.M),'prints':prints[w['module']],'status':'NOT_INVOKED'} for w in whole[:3]],'order':[w['module'] for w in whole[:3]],'independent_leaves':[whole[0]['module'],whole[1]['module']],'accepted_direct_imports':accepted,'objects_root':str(objroot),'full_transitive_count_claimed':False,'native_owner':'Root','author_native_calls':0,'diagnostic_calls':0,'accepted_recompilations':0})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','findings':[
 'The generic nonadvancing bridge exports the exact accepted ShiftedColumnDualTrap column extraction under its original actualState. Five local extraction helpers and the complete column-body text remain exact. No new column equations, induction, finite catalogue or query are introduced.',
 'The low dead end reuses accepted1916 trace_no_dead_end with SAME A low/high scalar exit. The actual destination C uses index i, not moving i-1; the prior B reflected digit still uses i-1. Positive i<=width includes the final-width case.',
 'The phase18 adapter uses SAME actual17->18 and18->19 edges. Literal source Q17[10,7,8,11,11,9] and cut17zero give Q18[1,15,17,3,3,9]. Its true low carries are A1/B0 for either allowed initial low bit, and Bcut6zero fixes previous digit9.',
 'For the original low11/high13/fifth17=11/sixth17=9 caller, accepted fifth17 cut5zero fixes actual H17cut6zero. Existing actual high-sixth rows are reused, not recreated. The accepted closed-return links derive cut21fourone and cut23fourzero from the actual phase19 inner carry.',
 'The only new scalar gate fixes x17=9/a17=0, retains independent actual18..22 suffixes and a new actual23cut5 bit. It yields b18zero and either c19zero/e21one or c19one/e21zero. The first is excluded by the generic phase18 low dead end.',
 'The surviving source profile fixes actual cut17/18/19 at depth6 to0/0/1, cut21/23 at depth5 to0/0, and all literal prefixes17..23. Width6 and every late gate are derived internally. No additional public width, carry, selection or unrelated-row premise is added.',
 'Three small new kernel obligations have64,4,4 input tuples. They are Lean source statements only at this snapshot; no Python diagnostic or native evaluation was run by the author. Root retains sole first-native ownership.',
 'The generic bridge may independently serve Frontier phase22/cut4; that caller remains separately owned. This packet does not claim an entire fifth11 exclusion.'
 ],'counts':counts,'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('GENERATOR.py',(D/'generate_sources.py').read_text());save('GENERATOR_BINDING.json',(D/'GENERATOR_BINDING.json').read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','sources':[{k:w[k] for k in ['module','source','original_path']} for w in whole[:3]],'api':api,'review':review,'index':index,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','native_calls':0,'diagnostic_calls':0})
print(json.dumps({'sources':[w['source'] for w in whole[:3]],'handoff':handoff,'index':index,'api':api,'boundary':boundary,'counts':counts,'checks':len(checks),'files':len(files)+2}))
