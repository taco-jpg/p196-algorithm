from pathlib import Path
import ast, hashlib, json, re
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'saved_dead_end_projection.json'
assert not OUT.exists(), 'Projection already exists; do not replay.'
BASE=ROOT.parents[1]
defs=BASE/'checkpoint255/research/phase5_fourth9_fifth_head_query.py'
text=defs.read_text(); core={'Path':Path,'ast':ast,'re':re}
exec(text[text.index('spec='):text.index('cuts=')],core)
norm,low=core['norm'],core['low']
def dead(a,ha,b,hb,hc,prev):
 if [a,ha,b,hb,hc,prev]==[0,1,1,1,1,0]:return 'high'
 if [a,ha,b,hb,hc,prev]==[1,0,0,0,0,9]:return 'low'
 return None

fourfile=BASE/'checkpoint263/research/phase9_fourth10_moving_result.json'
four=json.loads(fourfile.read_text());profiles={};matches=[]
for rec in four['cases']:
 if not all(rec['gates']) or rec['dual16']==[1,0,0,9]:continue
 p=rec['p']; bits=rec['bits']; rows=rec['all_rows'];hits=[]
 for t in (12,16):
  A=rows[str(t-1)];B=rows[str(t)];n=len(B)
  assert len(A)==n and len(rows[str(t+1)])==n-1
  vals=[norm(A,low(t-1))[1],bits[t-1-9],norm(B,low(t))[1],bits[t-9],bits[t+1-9],(B[-1]+bits[t-9])%10]
  kind=dead(*vals)
  if kind:hits.append({'phase':t,'cut':n,'kind':kind,'state_without_lowC':vals})
 s=profiles.setdefault(str(p),{'before':0,'after':0,'removed':0})
 s['before']+=1;s['after']+=not hits;s['removed']+=bool(hits)
 if hits:matches.append({'p':p,'bits':bits,'hits':hits,'rows':rows})

eightfile=BASE/'checkpoint260/research/return_five_eighth_result.json'
eight=json.loads(eightfile.read_text());ecases={};choices={};ematches=[]
for key,case in eight['cases'].items():
 y,z,w=map(int,key.split(','));before=len(case['survivors']);keep=0;removed=[]
 for rec in case['survivors']:
  if rec['phase5'][4:6] not in ([13,9],[13,13]):keep+=1;continue
  ta=rec['trace'][3];tb=rec['trace'][4];A=ta['src'];B=tb['src']
  assert len(A)==len(B)==7 and len(rec['phase5'])==6
  vals=[norm(A,low(3))[1],ta['inlet'],norm(B,low(4))[1],tb['inlet'],1,(B[-1]+tb['inlet'])%10]
  kind=dead(*vals)
  if kind:removed.append({'bits':rec['bits'],'phase5':rec['phase5'],'kind':kind,'state_without_lowC':vals,'trace':rec['trace']})
  else:keep+=1
 ecases[key]={'before':before,'after':keep,'removed':len(removed)}
 if removed:ematches.append({'key':key,'matches':removed})
 if keep:choices.setdefault(f'{y},{z}',[]).append(w)
exclusions={k:[w for w in vals if w not in choices.get(k,[])] for k,vals in eight['surviving_eighth'].items()}
result={'status':'SAVED_DATA_PROJECTION_ONLY','accepted_dead_source':'1916a7f10d400c18816cf4be71c6e6ab73ffc8b4',
 'inputs':{'fourth10':{'bytes':fourfile.stat().st_size,'sha256':hashlib.sha256(fourfile.read_bytes()).hexdigest()},'eighth':{'bytes':eightfile.stat().st_size,'sha256':hashlib.sha256(eightfile.read_bytes()).hexdigest()},'normalization_definitions_sha256':hashlib.sha256(defs.read_bytes()).hexdigest()},
 'fourth10':{'profiles':profiles,'removed':matches},
 'eighth':{'cases':ecases,'removed':ematches,'choices':choices,'new_exclusions':exclusions},
 'old_query_replays':0,'transition_expansions':0,
 'scope':'Applies the new accepted generic dead ends only to saved rows and inlets. Eighth H5cut6=1 is supplied by accepted actual phase5(13,9)/(13,13) theorems. Any new prefix exclusion still needs its own finite/actual certificate.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'fourth10':profiles,'fourth10_removed':len(matches),'eighth_removed':sum(len(x['matches']) for x in ematches),'eighth_new_exclusions':{k:v for k,v in exclusions.items() if v}},indent=2))
