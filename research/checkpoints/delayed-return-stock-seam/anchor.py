from slip import *
P=(10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9)
W=(6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8)

def roots(T,offset):
 q=P+(9,)*100+W+(18,)*10+W[::-1]+(9,)*100+tuple(18-x for x in W)+(0,)*20;c=-1
 for _ in range(offset):q,c,_,_=physical(q,c)
 rows=[(q,c)];states=[];gs=[]
 for t in range(T):z,cz,g,s=physical(*rows[-1]);states.append(s);gs.append(g);rows.append((z,cz))
 graph=Graph(tuple(gs));D=graph.D;assert D>0 and sum(gs)%2==0
 a=70;B=(9,)*D;assert rows[0][0][:a]==rows[-1][0][:a] and rows[0][0][a:a+D]==B and rows[-1][0][a:a+D]==B
 m=0
 for i in range(a+D):
  for t in range(T):m|=graph.flag(t,rows[t][0][i])
 s=tuple(row[a] for row in states);assert s==tuple(row[a+D] for row in states)
 assert m==graph.full # safety from real exterior alone at all phases
 return graph,rows[0][0][:a],B,s,m

def search(T,offset,cap):
 graph,A,B,s,m=roots(T,offset);j=(s,B);S={j:(None,None)};todo=deque([j]);print('anchor',T,offset,'prefix',len(A),'D',len(B),'calendar',graph.g,flush=True)
 while todo and len(S)<cap:
  j=todo.popleft();s,fifo=j;c=graph.close(s,fifo,m)
  if c is not None:
   C=[];cursor=j
   while S[cursor][0] is not None:cursor,a=S[cursor];C.append(a)
   C=tuple(C[::-1]);verify(A,B,C,c,graph.g);print('CERTIFICATE',dict(A=A,B=B,C=C,c=c,g=graph.g),flush=True);return True
  for ns,a,b,u in graph.edges(s):
   if b!=fifo[0]:continue
   jj=(ns,fifo[1:]+(a,))
   if jj not in S:S[jj]=(j,a);todo.append(jj)
 print('anchor result',len(S),'unexpanded',len(todo),dict(graph.stats),flush=True);graph.edges.cache_clear();return False
if __name__=='__main__':search(*map(int,sys.argv[1:]))
