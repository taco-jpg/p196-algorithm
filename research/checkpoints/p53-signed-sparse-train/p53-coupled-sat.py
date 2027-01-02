import ctypes as ct,re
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
def p(t,i): return f'p_{t}_{i}'
def ca(t,i): return f'ca_{t}_{i}'
def cb(t,i): return f'cb_{t}_{i}'
def a(t,i): return f'a_{t}_{i}'
def e(t,i): return f'e_{t}_{i}'
def bval(c): return f'(ite {c} {bv(1)} {bv(0)})'
def mul10(c): return f'(ite {c} {bv(10)} {bv(0)})'
def eq(x,y): lines.append(f'(assert (= {x} {y}))')
def notall(names,v): lines.append('(assert (or '+' '.join(f'(distinct {n} {bv(v)})' for n in names)+'))')
for t,d in enumerate(D):
 for i in range(d):
  lines.append(f'(declare-const {p(t,i)} (_ BitVec 5))')
  lines.append(f'(assert (bvule {p(t,i)} {bv(18)}))')
notall([p(0,i) for i in range(D[0])],0)
notall([p(0,i) for i in range(D[0])],18)
for t in range(24):
 d=D[t];D1=D[t+1];pos=E[t+1]>0
 for i in range(d+1):
  lines.append(f'(declare-const {ca(t,i)} Bool)')
  lines.append(f'(declare-const {cb(t,i)} Bool)')
 eq(ca(t,0),'false' if pos else 'true')
 eq(cb(t,0),'false')
 eq(cb(t,d),'true' if pos else 'false')
 if D1==d:eq(ca(t,d),'false')
 for i in range(d):
  Sa=f'(bvadd {p(t,i)} {bval(ca(t,i))})'
  Sb=f'(bvadd {p(t,d-1-i)} {bval(cb(t,i))})'
  eq(ca(t,i+1),f'(bvugt {Sa} {bv(9)})')
  eq(cb(t,i+1),f'(bvugt {Sb} {bv(9)})')
  lines.append(f'(define-fun {a(t,i)} () (_ BitVec 5) (bvsub {Sa} {mul10(ca(t,i+1))}))')
  lines.append(f'(define-fun {e(t,i)} () (_ BitVec 5) (bvsub {Sb} {mul10(cb(t,i+1))}))')
  lines.append(f'(assert (bvule {a(t,i)} {bv(9)}))')
  lines.append(f'(assert (bvule {e(t,i)} {bv(9)}))')
 if pos or D1==d:
  notall([e(t,i) for i in range(d)],0)
 if pos and D1==d:
  notall([a(t,i) for i in range(d)],9)
 if D1>d:
  lines.append(f'(define-fun {a(t,d)} () (_ BitVec 5) {bval(ca(t,d))})')
  lines.append(f'(define-fun {e(t,d)} () (_ BitVec 5) {bv(0 if pos else 9)})')
 for i in range(D1):
  eq(p(t+1,i),f'(bvadd {a(t,i)} {e(t,D1-1-i)})')
for i in range(D[-1]):
 eq(p(24,i),bv(9) if i<3 else (p(0,i-3) if i<57 else bv(0)))
lines.append('(check-sat)')
print('asymmetric variables',sum(D),'binary carries',2*sum(d+1 for d in D[:-1]),'SMT length',len('\n'.join(lines)),flush=True)
out=z.Z3_eval_smtlib2_string(ctx,'\n'.join(lines).encode()).decode().strip()
print('status:',out,flush=True)
if out=='sat':
 q='(get-value ('+' '.join(p(0,i) for i in range(D[0]))+'))'
 ans=z.Z3_eval_smtlib2_string(ctx,q.encode()).decode()
 print('raw model',ans,flush=True)
 pd={int(i):int(bits,2) for i,bits in re.findall(r'\(p_0_(\d+) #b([01]+)\)',ans)}
 if len(pd)!=D[0]:raise RuntimeError('unexpected model formatting')
 p0=[pd[i] for i in range(D[0])]
 U0=1+sum(max(0,x-9)*10**i for i,x in enumerate(p0))
 E0v=sum(min(9,x)*10**(D[0]-1-i) for i,x in enumerate(p0))
 U=U0;V=E0v;rows=[(U,V)]
 assert 0<U<10**D[0] and 0<V<10**D[0]
 def R(x,d):return int(str(x).zfill(d)[::-1])
 for t in range(24):
  d=D[t];T=10**d;T1=10**D[t+1]
  aa=U-(V>0);ee=V+(T if V<0 else 0)
  U,V=aa+R(ee,d)+1,ee+R(aa,d)-T
  assert 0<U<T1 and 0<abs(V)<T1 and (V>0)==(E[t+1]>0)
  rows.append((U,V))
 d=D[24];T=10**d;aa=U-(V>0);ee=V+(T if V<0 else 0)
 aa0=1000*U0-1;ee0=1000*E0v
 assert aa+R(ee,d)==aa0+R(ee0,d)
 assert ee+R(aa,d)==ee0+R(aa0,d)
 print('VERIFIED COUPLED',U0,E0v,rows,flush=True)
z.Z3_del_context(ctx);z.Z3_del_config(cfg)
