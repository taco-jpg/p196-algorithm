"""QF_BV cap-free rec0 macro cycle with physical carries. UNKNOWN is not UNSAT."""
import ctypes as C,sys,time
from rec0_exact import W,LOW,HIGH,MARK,macro
class Formula:
    def __init__(self,timeout):self.lines=['(set-logic QF_BV)',f'(set-option :timeout {timeout})'];self.count=0
    def bv(self,x):return f'(_ bv{x} 5)'
    def var(self,p):
        self.count+=1;n=f'{p}{self.count}';self.lines.append(f'(declare-fun {n} () (_ BitVec 5))');return n
    def eq(self,a,b):self.lines.append(f'(assert (= {a} {b}))')
    def row(self,n,p,mid_even=False):
        h=[self.var(p) for _ in range((n+1)//2)]
        for a in h:self.lines.append(f'(assert (bvule {a} {self.bv(18)}))')
        if n%2 and mid_even:self.lines.append(f'(assert (= (bvand {h[-1]} {self.bv(1)}) {self.bv(0)}))')
        return h+h[:n//2][::-1]
    def phase(self,x,t):
        d=[];carry=self.bv(LOW[t]);b10=self.bv(10)
        for q in x:
            u=self.var('u');self.eq(u,f'(bvadd {q} {carry})')
            nxt=self.var('k');self.eq(nxt,f'(ite (bvuge {u} {b10}) {self.bv(1)} {self.bv(0)})')
            digit=self.var('d');self.eq(digit,f'(bvsub {u} (ite (= {nxt} {self.bv(1)}) {b10} {self.bv(0)}))')
            d.append(digit);carry=nxt
        self.eq(carry,self.bv(HIGH[t]));d.extend(self.bv(x) for x in MARK[t]);y=self.row(len(d),'p',True)
        for i in range((len(d)+1)//2):self.eq(y[i],f'(bvadd {d[i]} {d[-1-i]})')
        return y
    def edge(self,c,d,g):
        w=[self.bv(x) for x in W[0]];y=w+c+w[::-1]
        for t in range(8):y=self.phase(y,t)
        z=w*(1+g)+d+w[::-1]*(1+g);assert len(y)==len(z)
        for a,b in zip(y,z):self.eq(a,b)
    def solve(self):
        lib=C.CDLL('libz3.so.4');lib.Z3_mk_config.restype=C.c_void_p;lib.Z3_mk_context.argtypes=[C.c_void_p];lib.Z3_mk_context.restype=C.c_void_p;lib.Z3_del_config.argtypes=[C.c_void_p];lib.Z3_del_context.argtypes=[C.c_void_p];lib.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];lib.Z3_eval_smtlib2_string.restype=C.c_char_p
        config=lib.Z3_mk_config();ctx=lib.Z3_mk_context(config);lib.Z3_del_config(config)
        start=time.monotonic();r=lib.Z3_eval_smtlib2_string(ctx,('\n'.join(self.lines+['(check-sat)'])+'\n').encode()).decode();elapsed=time.monotonic()-start
        model=None
        if r.strip()=='sat':model=lib.Z3_eval_smtlib2_string(ctx,b'(get-model)').decode()
        lib.Z3_del_context(ctx);return r.strip(),elapsed,model
def planted():
    f=Formula(10000);h=W[0][:];h[2]=10;c=h+[8]+h[::-1];d,g=macro(c)
    f.edge([f.bv(x) for x in c],[f.bv(x) for x in d],g);r,t,_=f.solve();assert r=='sat';print('planted exact positive edge:',r,round(t,3),flush=True)
    f=Formula(10000);d=d[:];d[0]=d[-1]=18;f.edge([f.bv(x) for x in c],[f.bv(x) for x in d],g);r,t,_=f.solve();assert r=='unsat';print('mutated target:',r,round(t,3),flush=True)
def cycle(L,steps,timeout):
    assert steps%10==0
    f=Formula(timeout);rows=[f.row(L+4*(j%10),'c',True) for j in range(steps)]
    for j in range(steps):f.edge(rows[j],rows[(j+1)%steps],1 if j%10==9 else 0)
    print(f'cycle L={L} T={steps*8} variables={f.count} constraints={len(f.lines)} timeout_ms={timeout}',flush=True)
    r,t,m=f.solve();print('result',r,'seconds',round(t,3),flush=True)
    if m is not None:
        name=f'model_L{L}_T{steps*8}.txt';open(name,'w').write(m);print('model saved; independently extract and verify before claiming witness',flush=True)
if __name__=='__main__':
    planted()
    if len(sys.argv)>1:cycle(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
