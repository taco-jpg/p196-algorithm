import ctypes as ct,re,time
z=ct.CDLL('libz3.so.4')
z.Z3_mk_config.restype=ct.c_void_p
z.Z3_mk_context.argtypes=[ct.c_void_p];z.Z3_mk_context.restype=ct.c_void_p
z.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];z.Z3_eval_smtlib2_string.restype=ct.c_char_p
z.Z3_del_context.argtypes=[ct.c_void_p];z.Z3_del_config.argtypes=[ct.c_void_p]
cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg)
D=[54+t//4 for t in range(25)]
E0=[1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
E=[E0[t%12] for t in range(25)]
lines=['(set-logic QF_BV)','(set-option :timeout 120000)','(set-option :produce-models true)']
def bv(x): return f'(_ bv{x} 5)'
def p(t,i): return f'p_{t}_{min(i,D[t]-1-i)}'
def c(t,i): return f'c_{t}_{i}'
def v(t,i): return f'v_{t}_{i}'
def bval(c): return f'(ite {c} {bv(1)} {bv(0)})'
def mul10(c): return f'(ite {c} {bv(10)} {bv(0)})'
def eq(a,b): lines.append(f'(assert (= {a} {b}))')
for t,d in enumerate(D):
 for i in range((d+1)//2):
  lines.append(f'(declare-const {p(t,i)} (_ BitVec 5))')
  lines.append(f'(assert (bvule {p(t,i)} {bv(18)}))')
for t in range(24):
 d=D[t];flip=E[t]!=E[t+1]
 for i in range(d+1):lines.append(f'(declare-const {c(t,i)} Bool)')
 eq(c(t,0),'false');eq(c(t,d),'false' if flip else 'true')
 for i in range(d):
  target=8 if (flip and i==0) else 9
  S=f'(bvadd {p(t,i)} {bval(c(t,i))})'
  eq(c(t,i+1),f'(bvugt {S} {bv(target)})')
  # Overflow and underflow cannot occur after the explicit carry equation.
  ent=f'(bvadd (bvsub {bv(target)} {S}) {mul10(c(t,i+1))})' if flip else f'(bvsub {S} {mul10(c(t,i+1))})'
  lines.append(f'(define-fun {v(t,i)} () (_ BitVec 5) {ent})')
  lines.append(f'(assert (bvule {v(t,i)} {bv(9)}))')
 for i in range((D[t+1]+1)//2):
  j=D[t+1]-1-i
  left=v(t,i) if i<d else bv(0);right=v(t,j) if j<d else bv(0)
  eq(p(t+1,i),f'(bvadd {left} {right})')
for i in range(D[-1]//2):
 eq(p(24,i),bv(9) if i<3 else p(0,i-3))
lines.append('(check-sat)')
print('folded variables',sum((d+1)//2 for d in D),'binary carries',sum(d+1 for d in D[:-1]),'SMT length',len('\n'.join(lines)),flush=True)
out=z.Z3_eval_smtlib2_string(ctx,'\n'.join(lines).encode()).decode().strip()
print('status:',out,flush=True)
if out=='sat':
 q='(get-value ('+' '.join(p(0,i) for i in range(D[0]//2))+'))'
 ans=z.Z3_eval_smtlib2_string(ctx,q.encode()).decode()
 print('raw model',ans,flush=True)
 p0={int(i):int(bits,2) for i,bits in re.findall(r'\(p_0_(\d+) #b([01]+)\)',ans)}
 if len(p0)!=D[0]//2: raise RuntimeError('Unexpected model formatting')
 dig=[0]*D[0]
 for i,vv in p0.items():
  dig[i]=min(9,vv);dig[D[0]-1-i]=vv-dig[i]
 W=1+sum(x*10**i for i,x in enumerate(dig))
 W0=W;Wrows=[W]
 for t in range(24):
  d=D[t];V=W-1;R=int(str(V).zfill(d)[::-1]);delta=10**d-R-W
  assert 0<W<10**d and delta!=0 and (delta>0)==(E[t]!=E[t+1])
  W=abs(delta);Wrows.append(W)
 v=W-1;v0=1000*W0-1
 assert v+int(str(v).zfill(60)[::-1])==v0+int(str(v0).zfill(60)[::-1])
 print('VERIFIED SCALAR',W0,Wrows,flush=True)
z.Z3_del_context(ctx);z.Z3_del_config(cfg)
