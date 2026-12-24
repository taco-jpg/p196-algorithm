from pathlib import Path
import json,gzip,collections,hashlib
p=Path('/workspace/scratch/4b38b451f007/p196_fourteenth_prefix_products/result');e=json.loads(gzip.decompress((p/'branch0_edges.json.gz').read_bytes()))
prefix={(0,0):[]}
for x in e:
 k=(x['depth']+1,x['target_index']);assert k not in prefix;prefix[k]=prefix[(x['depth'],x['source_index'])]+[x['input']]
for d in [3,4]:print({'depth':d,'source_triples':dict(collections.Counter(str(v[:3]) for (k,_),v in prefix.items() if k==d)),'fourth_inputs':sorted(set(v[3] for (k,_),v in prefix.items() if k==d and len(v)>3))})
