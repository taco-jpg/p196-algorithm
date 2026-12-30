"""Intersect saved CP260 witnesses with the pending actual (13,17) exclusion.
No prefix transition or old enumeration is executed.
"""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research/eighth_saved_moving_intersection_result.json'
if OUT.exists():raise SystemExit('Use the retained saved-data intersection.')
src=ROOT.parent/'checkpoint260/research/return_five_eighth_result.json'
j=json.loads(src.read_text());records={};removed=[];choices={}
for key,case in j['cases'].items():
    y,z,w=map(int,key.split(','));keep=[];drop=[]
    for rec in case['survivors']:
        (drop if rec['phase5'][4:6]==[13,17] else keep).append(rec)
    records[key]={'before':len(case['survivors']),'after':len(keep),'removed':drop}
    if drop:removed.append({'prefix':key,'removed':len(drop),'remaining':len(keep)})
    if keep:choices.setdefault(f'{y},{z}',[]).append(w)
new_exclusions={k:[w for w in old if w not in choices.get(k,[])] for k,old in j['surviving_eighth'].items()}
answer={'status':'CONDITIONAL_SAVED_DATA_PROJECTION','input_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'pending_actual_source':'9d9d4a7510e6081840da89b6e1c57098b2587820',
        'old_query_replays':0,'new_transition_expansions':0,'cases':records,
        'conditional_eighth_choices':choices,'conditional_new_exclusions':new_exclusions,
        'scope':'Conditional on the separately invoked actual exclusion; this data projection is not a Lean certificate.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({'removed_cases':removed,'new_exclusions':{k:v for k,v in new_exclusions.items() if v}}))
