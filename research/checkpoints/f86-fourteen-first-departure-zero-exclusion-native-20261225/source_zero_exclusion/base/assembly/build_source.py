from pathlib import Path
import json,re,hashlib
BASE=Path('/home/agent/uniform_u14four_zero_0001')
PRIOR=Path('/workspace/scratch/f86b97150128/current-recovery/four-fifteenth-full')
OUT=BASE/'packet'
OUT.mkdir(parents=True,exist_ok=True)
sources={
 'Fourth':(PRIOR/'prior_fourth/OuterElevenTenEightSeventeenFourteenFourthColumn.lean').read_text(),
 'Pruning':(PRIOR/'pending/Pruning/Source.lean.txt').read_text(),
 'Fifteenth':(PRIOR/'OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean').read_text(),
 'Nineteen':(BASE/'reference_inputs/Nineteen.lean.txt').read_text(),
 'Generic':(BASE/'reference_inputs/GenericNineCorridor.lean.txt').read_text(),
 'Fourteen':(BASE/'reference_inputs/Fourteen.lean.txt').read_text(),
}
copies=[]
def declaration(origin,name,record=True):
 s=sources[origin]
 m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s,re.M)
 if not m: raise ValueError((origin,name))
 n=re.search(r'^(?:(?:private )?(?:theorem|def)|#print|end )',s[m.end():],re.M)
 end=m.end()+n.start() if n else len(s)
 body=s[m.start():end].rstrip()+'\n\n'
 if record: copies.append({'origin':origin,'name':name,'start_utf8':len(s[:m.start()].encode()),'body':body,'sha256':hashlib.sha256(body.encode()).hexdigest()})
 return body
MODULE='OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion'
ENDPOINT='actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_zero_exclusion'
parts=[(BASE/'head.lean.part').read_text()]
for name in ['first_eight_coordinates','grand_width_fifteen','delayed_eleven_bound','incoming_nine_from_one','incoming_eight_from_eleven','delayed_six_fifteen','incoming_ninth_coupling','incoming_four_nine','grand_ninth_cases','grand_tenth_cases','delayed_two_eleven_bound','predecessor_four','grand_eleventh_cases','predecessor_five','predecessor_five_after_four','predecessor_four_or_thirteen']:
 parts.append(declaration('Fourth',name))
for name in ['back_equation','growth_identity']:
 parts.append(declaration('Generic',name))
parts.append((BASE/'zero_edge.lean.part').read_text())
incoming=declaration('Fourth','incoming_fourteenth_lower',False)
incoming=incoming[:incoming.index('  have hPLow14')]
incoming=incoming.replace('private theorem incoming_fourteenth_lower','private theorem incoming_zero_sixteenth_bound',1)
incoming=incoming.replace('(hV : 14 ≤ V) (hW : 15 ≤ W)','(hV : 14 ≤ V) (hW : 16 ≤ W)',1)
incoming=incoming.replace('(by decide : 14 < 15) hW','(by decide : 14 < 16) hW',1)
incoming=incoming.replace('(hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)','(hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)\n    (hP1 : P 1 = 6)',1)
incoming=incoming.replace('(hU10 : U 10 = 14) (hU11 : U 11 = 9) (hU12 : U 12 = 9) (hU13 : U 13 = 9) :\n    3 ≤ U 14 := by','(hU10 : U 10 = 14) (hU11 : U 11 = 9) (hU12 : U 12 = 9) (hU13 : U 13 = 9)\n    (hU14 : U 14 = 4) (hU15 : U 15 = 0) :\n    17 ≤ W ∧ U 16 ≤ 10 := by',1)
parts.append(incoming+(BASE/'incoming_tail.lean.part').read_text())
for name in ['nine_cut','residue_nine_cut','reflected_succ_index','reflected_previous_index','NineState','nine_state_step','growth_nine_impossible']:
 parts.append(declaration('Nineteen',name))
parts.append((BASE/'future_helpers.lean.part').read_text())
parts.append((BASE/'physical.lean.part').read_text())
for name in ['seven_index','actual_growing_data']:
 parts.append(declaration('Pruning',name))
parts.append((BASE/'actual.lean.part').read_text())
parts.append((BASE/'public.lean.part').read_text())
result=''.join(parts)
(OUT/(MODULE+'.lean')).write_text(result)
(BASE/'COPY_RECORDS_DRAFT.json').write_text(json.dumps(copies,indent=2)+'\n')
print(json.dumps({'source_bytes':len(result.encode()),'copied_declarations':len(copies),'source_sha256':hashlib.sha256(result.encode()).hexdigest()}))
