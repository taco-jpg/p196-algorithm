from pathlib import Path
exec(Path('targeted.py').read_text().split('for round in range(5):')[0])
import json
D=json.load(open('first-split.json'))
aug=augment(T,A,D['trans'],cap=1500)
if aug is None:print('raw product state cap unknown')
else:
 T1,A1=aug;print('unminimized first observer split states',len(T1));g=graph(T1,A1,cap=30000)
 if g is None:print('joint cap unknown')
 else:
  n,links,blocked,chain=g;print(n,len(links),len(blocked),chain)
  for x,y in zip(chain,chain[1:]):print('edge',x,y,links[x,y])
