"""Project accepted phase5(13,13) carry feedback onto saved moving4 traces."""
from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parents[1];OUT=ROOT/'research/eighth_saved_thirteen_feedback_result.json'
if OUT.exists():raise SystemExit('Read the retained carry-feedback projection.')
src=ROOT.parent/'checkpoint260/research/return_five_eighth_result.json';j=json.loads(src.read_text())
defs=ROOT.parent/'checkpoint255/research/phase5_fourth9_fifth_head_query.py';text=defs.read_text();s={'Path':Path,'ast':ast,'re':re}
exec(text[text.index('spec='):text.index('cuts=')],s);norm,low=s['norm'],s['low']
cases={};choices={};removed=[]
for key,case in j['cases'].items():
    y,z,w=map(int,key.split(','));drop=[];keep=[]
    for rec in case['survivors']:
        f4=next(t for t in rec['trace'] if t['phase']==4);B=f4['src'];b=f4['inlet']
        candidate=rec['phase5'][4:6]==[13,13]
        state=[norm(B,low(4))[1],b,1,(B[6]+b)%10]
        if candidate and state==[0,1,1,0]:drop.append({'trace':rec,'moving4_state':state})
        else:keep.append(rec)
    cases[key]={'before':len(case['survivors']),'after':len(keep),'removed':drop}
    if drop:removed.append({'prefix':key,'removed':len(drop),'remaining':len(keep)})
    if keep:choices.setdefault(f'{y},{z}',[]).append(w)
exclusions={k:[w for w in v if w not in choices.get(k,[])] for k,v in j['surviving_eighth'].items()}
answer={'status':'SAVED_DATA_PROJECTION_ONLY','source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'accepted_phase5_carry_source':'9d9d4a7510e6081840da89b6e1c57098b2587820',
        'accepted_moving_trap_source':'082efd58680a06e5cf43e670dde75d8b01879c20',
        'cases':cases,'eighth_choices':choices,'new_exclusions':exclusions,
        'old_query_replays':0,'transition_expansions':0,
        'scope':'Uses accepted actual carry and trap suppliers, but a new finite/actual eighth certificate is still required.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({'removed':removed,'new_exclusions':{k:v for k,v in exclusions.items() if v}}))
