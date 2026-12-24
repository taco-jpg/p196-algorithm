"""W23 adapter using unchanged published Bits and finite table methods."""
from pathlib import Path
from types import SimpleNamespace
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
REUSED=HERE/'reused'
PINS={
'pinned_bits.py':'906c25eace39f7d476c3ba1e2f8ec379ea09d1c96b15a5601b68bb1f4699a636',
'compact_encoding.py':'76adf690f5dc64458b9c5f4e8bbab66213d7fc505df0c1e18e1246345f1c37c7',
'finite_encoding.py':'3ea2a4d650d30743bbf8e14d24b003cd364f4f2d19baf869e712ff1fb55405b8'}
for name,wanted in PINS.items():
 assert hashlib.sha256((REUSED/name).read_bytes()).hexdigest()==wanted,name
sys.path.insert(0,str(REUSED))
from compact_encoding import CompactEncoding,StreamBits
from finite_encoding import values,functional_arity

def completed_prefixes(frames):
 result=[]
 for i,f in enumerate(frames):
  limit=f['next']-(1 if i+1<len(frames) else 0)
  assert 0<=limit<=len(f['values'])
  prefix=[(g['v'],g['values'][g['next']-1]) for g in frames[:i]]
  result.extend(prefix+[(f['v'],x)] for x in f['values'][:limit])
 return result

def blocker_clause(enc,prefix):
 # Excluded old values must never be truncated into narrower new bit-vectors.
 if any(not(enc.model.dom[v]>>x&1) for v,x in prefix):return None
 binding={}
 for v,x in prefix:
  if v in binding and binding[v]!=x:return None
  binding[v]=x
 clause=[]
 for v,x in binding.items():
  assert x<1<<len(enc.bits[v])
  clause.extend(-bit if x>>i&1 else bit for i,bit in enumerate(enc.bits[v]))
 return clause

class W20Encoding(CompactEncoding):
 def __init__(self,model,clause_sink=None,add_blockers=True):
  self.model=model
  b=self.builder=StreamBits(clause_sink)
  self.bits=[]
  for mask in model.dom:
   ds=list(values(mask));assert ds and 0<=min(ds)<=max(ds)<=18
   width=max(1,max(ds).bit_length())
   if len(ds)==1:row=b.const(ds[0],width)
   else:
    row=[b.fresh() for _ in range(width)]
    for x in range(1<<width):
     if x not in ds:b.clause([-bit if x>>i&1 else bit for i,bit in enumerate(row)])
   self.bits.append(row)
  self.arities={r['name']:functional_arity(r['rows']) for r in model.rels}
  norm=[[x,c,(x+c)%10,(x+c)//10] for x in range(19) for c in range(2)]
  sums=[[x,y,x+y] for x in range(10) for y in range(10)]
  for number,(rid,vs,phase,kind) in enumerate(model.cons):
   rel=model.rels[rid];name=rel['name'];row=[self.bits[v] for v in vs]
   if name=='norm':
    assert rel['rows']==norm and len(vs)==4
    b.norm(row[0],row[1][0],row[2],row[3][0])
   elif name=='sum':
    assert rel['rows']==sums and len(vs)==3
    low,carry=b.add(row[0],row[1],4)
    b.eqbits(low+[carry],row[2])
   elif name.startswith('w20_pair_'):
    assert len(vs)==2 and all(len(r)==2 for r in rel['rows'])
    CompactEncoding.table_relation(self,rel,vs)
   else:raise ValueError('Uncontrolled W23 relation '+name)
   if number%1000==999:b.cache.clear()
  self.blocker_stats={'provided':0,'already_impossible':0,'emitted':0}
  if add_blockers:
   for prefix in getattr(model,'blockers',[]):
    self.blocker_stats['provided']+=1
    clause=blocker_clause(self,prefix)
    if clause is None:self.blocker_stats['already_impossible']+=1
    else:
     before=b.count;b.clause(clause)
     self.blocker_stats['emitted']+=b.count-before
  self.nv,self.clause_count=b.nv,b.count
  self.cnf=SimpleNamespace(nv=b.nv,clauses=b.clauses)
  b.cache.clear()

def load_model(path=HERE/'cdcl-model.json'):
 return SimpleNamespace(**json.loads(Path(path).read_text()))

def emit_cnf():
 model=load_model()
 assert model.metadata['frontier_nodes']==52425
 raw=(HERE/'paired-frontier.json').read_bytes()
 assert hashlib.sha256(raw).hexdigest()==model.metadata['frontier_sha256']
 frames=json.loads(raw)['frames']
 assert completed_prefixes(frames)==[[tuple(pair) for pair in p] for p in model.blockers]
 filename=HERE/'remaining.cnf'
 with filename.open('w+') as out:
  out.write(' '*127+'\n')
  enc=W20Encoding(model,lambda c:out.write(' '.join(map(str,c))+' 0\n'))
  header=f'p cnf {enc.nv} {enc.clause_count}'
  assert len(header)<127
  out.seek(0);out.write(header+' '*(127-len(header))+'\n')
 mapping={'bits':enc.bits,'blockers':enc.blocker_stats,'model_metadata':model.metadata}
 (HERE/'sat-mapping.json').write_text(json.dumps(mapping)+'\n')
 result={'status':'ENCODED_NOT_SOLVED','variables':enc.nv,'clauses':enc.clause_count,
  'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  'model_sha256':hashlib.sha256((HERE/'cdcl-model.json').read_bytes()).hexdigest(),
  'cnf_sha256':hashlib.sha256(filename.read_bytes()).hexdigest(),
  'cnf_bytes':filename.stat().st_size,'mapping_sha256':hashlib.sha256((HERE/'sat-mapping.json').read_bytes()).hexdigest(),
  'reused_sources':PINS,'blockers':enc.blocker_stats}
 (HERE/'encoding-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result),flush=True)
if __name__=='__main__':emit_cnf()
