from pathlib import Path
import hashlib,json,re
p=Path('/workspace/scratch/8614d5bda595/p196-r17-generic-eight-attempts/ci51676522964/work/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean')
b=p.read_bytes();ls=b.decode().splitlines();blocks=[]
for i,l in enumerate(ls):
 if re.match(r'(?:private )?(?:theorem|def) (canonical_columns_agree|Prefix)\b',l):
  j=i+1
  while j<len(ls) and not re.match(r'(?:private )?(?:theorem|def|namespace|end|structure) ',ls[j]):j+=1
  blocks.append({'line':i+1,'text':'\n'.join(ls[i:j])})
a=Path('/tmp/p196-root10-source/research/checkpoints/serotine10-one-nine-719-fourth-frontier-20261224/sources/OneNineSevenOneNineFrontier.lean.txt').read_text();old=Path('/tmp/p196-root10-source/research/checkpoints/serotine10-one-nine-seventeen-six-20261224/sources/OneNineSeventeenSixFrontier.lean.txt').read_text()
def private(s):return s[s.index('private theorem incoming_three_carries'):s.index('\n/--',s.index('private theorem incoming_three_carries'))].strip()
assert private(a)==private(old)
print(json.dumps({'prefix':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'blocks':blocks},'private_transport_byte_equal':True,'transport_sha256':hashlib.sha256(private(a).encode()).hexdigest(),'transport_bytes':len(private(a).encode()),'native_commands':0}))
