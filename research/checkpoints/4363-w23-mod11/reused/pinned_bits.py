"""Unchanged Bits class reused from3543 solve_cap_circuits.py.
Source SHA15b5f91008b8bafe324114b4a23d8086da336603a850df4e15a36c610bfa05b7.
"""
class Bits:
 def __init__(self):self.nv=1;self.clauses=[[1]];self.cache={}
 def fresh(self):self.nv+=1;return self.nv
 def clause(self,c):
  s=set(c)
  if 1 in s or any(-x in s for x in s):return
  s.discard(-1);self.clauses.append(sorted(s,key=lambda x:(abs(x),x)))
 def equal(self,a,b):
  self.clause([-a,b]);self.clause([a,-b])
 def land(self,*args):
  s=set(args)
  if -1 in s or any(-x in s for x in s):return -1
  s.discard(1)
  if not s:return 1
  if len(s)==1:return next(iter(s))
  key=('and',tuple(sorted(s)))
  if key in self.cache:return self.cache[key]
  z=self.fresh();self.cache[key]=z
  for x in s:self.clause([-z,x])
  self.clause([z]+[-x for x in s]);return z
 def lor(self,*args):return -self.land(*[-x for x in args])
 def xor(self,a,b):
  if a==b:return -1
  if a==-b:return 1
  if a==1:return -b
  if a==-1:return b
  if b==1:return -a
  if b==-1:return a
  key=('xor',tuple(sorted((a,b))))
  if key in self.cache:return self.cache[key]
  z=self.fresh();self.cache[key]=z
  for c in ([-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]):self.clause(c)
  return z
 def maj(self,a,b,c):
  if a==b or a==c:return a
  if b==c:return b
  if a==-b:return c
  if a==-c:return b
  if b==-c:return a
  if a==1:return self.lor(b,c)
  if b==1:return self.lor(a,c)
  if c==1:return self.lor(a,b)
  if a==-1:return self.land(b,c)
  if b==-1:return self.land(a,c)
  if c==-1:return self.land(a,b)
  key=('maj',tuple(sorted((a,b,c))))
  if key in self.cache:return self.cache[key]
  z=self.fresh();self.cache[key]=z
  for x,y in ((a,b),(a,c),(b,c)):
   self.clause([-x,-y,z]);self.clause([x,y,-z])
  return z
 def add(self,a,b,n,carry=-1):
  out=[]
  for i in range(n):
   x=a[i] if i<len(a) else -1;y=b[i] if i<len(b) else -1
   out.append(self.xor(self.xor(x,y),carry));carry=self.maj(x,y,carry)
  return out,carry
 def eqbits(self,a,b):
  for i in range(max(len(a),len(b))):self.equal(a[i] if i<len(a) else -1,b[i] if i<len(b) else -1)
 def const(self,x,n):return [1 if (x>>i)&1 else -1 for i in range(n)]
 def norm(self,q,cin,d,cout):
  q=list(q)+[-1]*max(0,5-len(q))
  ge=self.lor(q[4],self.land(q[3],self.lor(q[2],q[1])))
  nine=self.land(-q[4],q[3],-q[2],-q[1],q[0])
  self.equal(cout,self.lor(ge,self.land(nine,cin)))
  s,_=self.add(q,[],4,cin)
  v,_=self.add(s,[-1,cout,cout,-1],4)
  self.eqbits(v,d)
