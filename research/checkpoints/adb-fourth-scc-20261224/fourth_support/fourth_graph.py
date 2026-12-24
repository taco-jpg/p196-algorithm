import json
A=[3,4,5,6,7,10,11,12,13,14,15,16]
S={3:[0,1,2,3,4,5,6,10,11,12,13,14,15],4:[9],5:list(range(2,19)),6:[1,2,3,9],7:list(range(4,19)),10:[0,1,2,4,5,6,8,9],11:list(range(8,19)),12:[0,1,2,3,4,5,6,9,10,11],13:list(range(14,19)),14:list(range(14)),15:list(range(12,19)),16:list(range(16))}
V={(a,x,w) for a in A for x in S[a] for w in range(19)}
E=set()
for a,x,w in V:
 for R in range(2):
  r=(w+R)//10;b=a%10+(a+(x+r)//10)//10;y=(x+a//10)%10+(a+(x+r)//10)%10;v=(w+(x+a//10)//10)%10+(x+r)%10
  for T in range(2):
   s=(v+T)//10;d=(b+1)%10+(b+(y+s)//10)%10;z=(y+(b+1)//10)%10+(y+s)%10;u=(v+(y+(b+1)//10)//10)%10+(v+T)%10
   if b+(y+s)//10<=9 and (d,z,u) in V:E.add(((a,x,w),(d,z,u)))
# assign ranks to eliminated vertices using outgoing and incoming iterations separately, so can prove monotonic on any full cycle
out=set(V); ranks_out={};k=0
while True:
 new={u for u,v in E if v in out and u in out};dead=out-new
 if not dead:break
 k+=1
 for u in dead:ranks_out[u]=k
 out=new
inn=set(V);ranks_in={};k=0
while True:
 new={v for u,v in E if u in inn and v in inn};dead=inn-new
 if not dead:break
 k+=1
 for v in dead:ranks_in[v]=k
 inn=new
print(len(V),len(E),len(out),len(inn),len(out&inn),max(ranks_out.values()),max(ranks_in.values()))
json.dump({'vertices':sorted(V),'edges':sorted(E),'out':[[*u,k] for u,k in sorted(ranks_out.items())],'in':[[*u,k] for u,k in sorted(ranks_in.items())]},open('/tmp/p196next/fourth_graph.json','w'))
