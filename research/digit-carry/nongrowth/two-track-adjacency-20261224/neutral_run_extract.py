"""Filter the saved product; no original graph generation."""
import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent
raw=(root/'product.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='4ebb31ddbe805a262cc80cd0dcabd9e1760dcd9d266308cf3cb816471f2fca75'
saved=json.loads(raw)
code=lambda p:p[0]+4*p[1]
triples=[(e['x'],code(e['p']),code(e['q'])) for e in saved['edges']]
nine=sorted({(p,q) for x,p,q in triples if x==9})
square=sorted({(p,r) for p,q in nine for a,r in nine if q==a})
assert square==nine
w={}
for x,p,q in triples:
 for a,b in nine:
  if q!=a:continue
  for y,r,s in triples:
   if b==r:w.setdefault((x,y),(p,q,r,s))
pairs=sorted(w)
rows={str(x):[y for a,y in pairs if a==x] for x in range(19)}
out={'status':'COMPUTED_ONLY_PENDING_LEAN','input_sha256':hashlib.sha256(raw).hexdigest(),'input_commit':saved['base_commit'],'definition':'E_x ; E_9 ; E_y with SAME intermediate states','bounds':{'state':[0,15],'flanks':[0,18]},'nine_edges':nine,'nine_square':square,'flank_pairs':pairs,'flank_pair_count':len(pairs),'flank_rows':rows,'witnesses':[{'x':x,'y':y,'states':list(w[x,y])} for x,y in pairs],'qualification':'Necessary finite relation; no physical realizability or arbitrary-word sufficiency.'}
p=root/'neutral_run_flanks.json'
assert not p.exists(),'Preserve first result.'
p.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'nine_edges':nine,'pair_count':len(pairs),'rows':rows,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},indent=2))
