"""Static source/saved-literal review; no transition generator or Lean process."""
from pathlib import Path
from collections import defaultdict
from datetime import datetime,timezone
import gzip,hashlib,json,re
R=Path(__file__).resolve().parent
S=R/'BFourteenthComplementaryGrowthPrefix.lean.txt'
A=R/'BFourteenthComplementaryGrowthPrefix.ImportedAudit.lean.txt'
OLD=R/'BFourteenthComplementaryGrowthPrefix.failed_bbf29545.lean.txt'
D=R.parent/'p196_fourteenth_complementary_growth_product/result'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='8b5c228a4917fb4f0ba754fe5bfe78a12dcc90230f87cb4d9f202d76e1e8a04d'
assert sha(A)=='7fdeea79c4faaabf3d872cc4e40f35e785634a85c519a261c69dae1eb603bb6a'
assert sha(D/'layers.json.gz')=='342e0af3841f3cdd02a9585f796a78eb4e0818849079022e4292a8306abdc917'
assert sha(D/'edges.json.gz')=='d416eac5c7f42e95aa95baa7378a8516a9ddf0b49c232d263676931b90e9aa63'
s=S.read_text();old=OLD.read_text();audit=A.read_text()
names=['coupled_prefix_exact','next14_complete','four_column_physical_control','four_layer_counts_and_control']
header=lambda text,n:re.search(r'^theorem '+n+r'\b(.*?) := by',text,re.M|re.S).group(1)
for n in names:
    assert header(s,n)==header(old,n)
    assert audit.count('P196Research13.BFourteenthComplementaryGrowthPrefix.'+n)==2
assert re.findall(r'^theorem (\w+)',s,re.M)==names
assert re.findall(r'^#print axioms (\w+)',s,re.M)==names
assert re.findall(r'^import (\S+)',s,re.M)==re.findall(r'^import (\S+)',old,re.M)
assert not re.search(r'\b(sorry|admit|native_decide)\b|^(?:private\s+)?axiom\b',s,re.M)
strip=lambda t:re.sub(r'\s+',' ',re.sub(r'^#print axioms.*$','',t,flags=re.M)).strip()
assert strip(s[:s.index('theorem four_column_physical_control')])==strip(old[:old.index('theorem four_column_physical_control')])
layers=json.loads(gzip.decompress((D/'layers.json.gz').read_bytes()))
edges=json.loads(gzip.decompress((D/'edges.json.gz').read_bytes()))
ports={}
for k,h,l,u,de,st in re.findall(r'private def certificatePort(\d+) : FState := ⟨(\d+),(\d+),(\d+),(-?\d+),(true|false)⟩',s):
    ports[int(k)]=[int(h),int(l),int(u),int(de),st=='true']
assert len(ports)==36
states={}
for k,ps,g,b in re.findall(r'private def certificateState(\d+) : SearchState := ⟨⟨\[([^\]]*)\],(\d+)⟩,(\d+)⟩',s):
    states[int(k)]=[[ports[int(i)] for i in re.findall(r'certificatePort(\d+)',ps)],int(g),int(b)]
flat=[x for row in layers[:4] for x in row]
assert len(states)==225 and [states[i] for i in range(225)]==flat
offsets=[0,1,9,73]
for d in range(4):
    text=re.search(r'private def certificateLayer'+str(d)+r' : List SearchState :=\s*\[([^\]]*)\]',s).group(1)
    ids=[int(i) for i in re.findall(r'certificateState(\d+)',text)]
    assert ids==list(range(offsets[d],offsets[d]+len(layers[d])))
children=defaultdict(list)
for e in edges:children[e['depth'],e['source_index']].append(e['target_index'])
nexts=re.findall(r'private theorem certificateNext(\d+) : next14 certificateState(\d+) = \[([^\]]*)\] := by\s*decide \+kernel',s)
assert len(nexts)==73
for name,source,targets in nexts:
    n=int(source);assert int(name)==n
    d=0 if n==0 else 1 if n<9 else 2
    got=[int(i) for i in re.findall(r'certificateState(\d+)',targets)]
    assert got==[offsets[d+1]+j for j in children[d,n-offsets[d]]]
counts=re.findall(r'private theorem certificateCount(\d+) : \(next14 certificateState(\d+)\).length = (\d+) := by\s*decide \+kernel',s)
assert len(counts)==152
for name,source,count in counts:
    assert int(name)==int(source)
    assert int(count)==len(children[3,int(source)-73])
assert sum(int(x[2]) for x in counts)==912
