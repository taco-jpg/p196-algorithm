"""Bounded new eleven-row diagnostic. No accepted graph is rerun; no Lean acceptance claimed."""
from pathlib import Path
import importlib.util, hashlib, json, time
SOURCE=Path('/workspace/scratch/4b38b451f007/nonfull_b_tenth_growth/explore_prefix_four.py')
sp=importlib.util.spec_from_file_location('accepted_feed_diagnostic',SOURCE)
f=importlib.util.module_from_spec(sp);sp.loader.exec_module(f)
CLOCK=(1,0,1,0,0,0,1,1,0,0,0)
def inputs(g):
 return [14] if g==0 else [1,10] if g==1 else [8,17] if g==2 else list(range(19))
def main():
 root=Path(__file__).resolve().parent
 started=time.monotonic(); layers=[[(tuple(f.initial(h) for h in CLOCK),0)]];edges=[]
 for depth in range(6):
  following=[]
  for ix,(ports,g) in enumerate(layers[-1]):
   for a in inputs(g):
    for y,ts in f.feed(ports,a):
     ng=f.next_g(g,y)
     if ng is not None and ng!=8:
      edges.append({'depth':depth,'source_index':ix,'target_index':len(following),'input':a,'output':y})
      following.append((ts,ng))
   if time.monotonic()-started>25 or len(following)>50000:
    raise RuntimeError('bounded diagnostic cap exceeded; no emptiness result')
  layers.append(following)
  print('layer',depth+1,'states',len(following),flush=True)
  if not following:break
 report={'status':'DIAGNOSTIC_ONLY_NATIVE_LEAN_PENDING','clock':list(CLOCK),'source_prefixes':[[14,1,8],[14,1,17],[14,10,8],[14,10,17]],'target_prefix':[11,11,0,0,0,0],'layer_lengths':[len(x) for x in layers],'edges':len(edges),'empty_depth':len(layers)-1 if not layers[-1] else None,'seconds':time.monotonic()-started,'source_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reused_feed_python_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'native_lean_processes':0}
 for name,obj in [('report.json',report),('layers.json',layers),('edges.json',edges)]:
  (root/name).write_text(json.dumps(obj,indent=2)+'\n')
 print(json.dumps(report))
if __name__=='__main__':main()
