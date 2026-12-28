from pathlib import Path
import json,shutil
P=Path(__file__).resolve().parent
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(r['stages'])==3
h=P/'history/precompile_scope';h.mkdir(parents=True)
shutil.copy2(P/'SOURCE_SCOPE.json',h/'SOURCE_SCOPE.json')
s=json.loads((P/'SOURCE_SCOPE.json').read_text());s['status']='CHECKED_EXACT_CONDITIONAL_CORRELATED_ROW_EXCLUSION';s['source']=r['source'];s['literal_audit']=r['audit'];s['new_object']=r['object'];s['historical_uncompiled_scope']='history/precompile_scope/SOURCE_SCOPE.json';s['native_stage_repetitions']=0
(P/'SOURCE_SCOPE.json').write_text(json.dumps(s,indent=2)+'\n')
