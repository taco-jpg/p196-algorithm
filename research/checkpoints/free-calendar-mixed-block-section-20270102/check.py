import json,sys,collections
L=(1,0,0,1,0,1,0,1,1,0,1,0)
def decode(x,w):
 q=[]
 for i in range(w):x,r=divmod(x,19);q.append(r)
 return q,x
def step(q,d,t,p):
 # Independent reference: normalize the entire symmetric inner row.
 g=int(t%4==0);s=p*g;l=L[t%12];h=1-l;z=(9*(1-l) if s else 9*l) if g else -1
 row=q+([2*d] if p else [])+q[::-1];digits=[];c=l
 for a in row:c,b=divmod(a+c,10);digits.append(b)
 if c!=h:return None
 if not g:out=[a+b for a,b in zip(digits,digits[::-1])]
 elif not s:
  # Retain low half and true center only; artificial last digit ignored.
  out=[a+b for a,b in zip(digits+[0],[z]+digits[::-1])]
 else:
  if digits[0]!=z:return None
  X=digits[1:];out=[a+b for a,b in zip(X,X[::-1])]
 n=p^g
 assert len(out)==2*len(q)+n
 if n:assert out[len(q)]%2==0
 return out[:len(q)],out[len(q)]//2 if n else 0,n
def block(x,w,p):
 q,d=decode(x,w)
 for t in range(24):
  r=step(q,d,t,p)
  if r is None:return t,None
  q,d,p=r
 a=d
 for v in reversed(q):a=19*a+v
 return 24,a
def main():
 stats=[json.loads(l) for l in open(sys.argv[1])];E=collections.defaultdict(dict)
 for l in open(sys.argv[2]):
  tag,w,p,a,b=l.split();assert tag=='EDGE';w,p,a,b=map(int,(w,p,a,b));assert block(a,w,p)==(24,b);assert a not in E[w,p];E[w,p][a]=b
 count=0
 for x in stats:
  w,p=x['w'],x['ep'];e=E[w,p];assert len(e)==x['edges'];max_blocks=0
  for a in e:
   seen=set()
   while a in e:
    assert a not in seen;seen.add(a);a=e[a]
   max_blocks=max(max_blocks,len(seen))
  if w<=3:
   passcount=[0]*24;actual={}
   for a in range(x['N']):
    t,b=block(a,w,p)
    for j in range(t):passcount[j]+=1
    if t==24:actual[a]=b
   assert passcount==x['pass'] and actual==e;count+=x['N']
  print(w,p,len(e),max_blocks)
 print('independent complete initial rows',count,'edge phase checks',24*sum(map(len,E.values())))
if __name__=='__main__':main()
