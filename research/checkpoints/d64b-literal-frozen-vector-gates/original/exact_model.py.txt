"""Exact integer formulation of literal228 acceptance and closure.

No solver runs on import. Any numerical candidate must also pass the frozen
whole-word validator and, before an all-time claim, the Lean original checker.
"""
from pathlib import Path
import hashlib,json,sys
import numpy as np
from scipy.sparse import coo_array
from scipy.optimize import Bounds,LinearConstraint

BASE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(BASE/'p196_suffix19'))
from boundary_core import FRAMES,step,TABLE
from return_provenance import check_table_geometry

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def build(width,period=228):
    assert width>0 and period==228
    check_table_geometry(FRAMES)
    nq=width*period;nc=(width+1)*period;nv=nq+2*nc
    q=lambda t,j:(t%period)*width+j
    l=lambda t,j:nq+t*(width+1)+j
    h=lambda t,j:nq+nc+t*(width+1)+j
    vlo=np.zeros(nv);vhi=np.ones(nv);vhi[:nq]=18
    ir=[];jc=[];data=[];lower=[];upper=[];row_types=[]
    def add(terms,constant,lo,hi,kind):
        row=len(lower);combined={}
        for col,a in terms:combined[col]=combined.get(col,0)+a
        for col,a in combined.items():
            if a:ir.append(row);jc.append(col);data.append(a)
        lower.append(lo-constant);upper.append(hi-constant);row_types.append(kind)
    def plus(a,b):return a[0]+b[0],a[1]+b[1]
    for t in range(period):
        f=FRAMES[t%76]
        vlo[l(t,0)]=vhi[l(t,0)]=f['lowIn']
        vlo[h(t,width)]=vhi[h(t,width)]=f['highIn']
        if not f['prefix0']:vlo[h(t,0)]=1
        if not f['prefix1']:vhi[h(t,0)]=0
        if not f['suffix0']:vlo[l(t,width)]=1
        if not f['suffix1']:vhi[l(t,width)]=0
        dl=[];dh=[]
        for j in range(width):
            a=([(q(t,j),1),(l(t,j),1),(l(t,j+1),-10)],0)
            b=([(q(t,j),1),(h(t,j+1),1),(h(t,j),-10)],0)
            dl.append(a);dh.append(b)
            add(*a,0,9,'low_digit');add(*b,0,9,'high_digit')
        def padding(name,carry):
            x0,x1=f[name+'0'],f[name+'1'];assert len(x0)==len(x1)
            return [([(carry,b-a)],a) for a,b in zip(x0,x1)]
        low=dl+padding('lowHead',l(t,width))
        high=padding('highLeft',h(t,0))+dh+padding('highRight',l(t,width))
        assert len(low)==len(high)==width+1
        left,right=f['targetLeft'],f['targetRight'];assert len(left)+len(right)==1
        for j,(a,b) in enumerate(zip(low,high)):
            terms,c=plus(a,b)
            if j<len(left):target=left[j];kind='left_border'
            elif j>=len(left)+width:target=right[j-len(left)-width];kind='right_border'
            else:
                terms=terms+[(q(t+1,j-len(left)),-1)];target=0;kind='same_next_word'
            add(terms,c,target,target,kind)
    matrix=coo_array((np.asarray(data,dtype=np.int64),
        (np.asarray(ir,dtype=np.int32),np.asarray(jc,dtype=np.int32))),
        shape=(len(lower),nv)).tocsc()
    return {'width':width,'period':period,'nq':nq,'nc':nc,'nv':nv,
        'matrix':matrix,'lower':np.asarray(lower,dtype=np.int64),
        'upper':np.asarray(upper,dtype=np.int64),'vlo':vlo,'vhi':vhi,
        'row_types':row_types,'index':{'q':q,'l':l,'h':h}}

def exact_vector_checks(model,values):
    a=np.asarray(values)
    if a.shape!=(model['nv'],) or not np.all(np.isfinite(a)):
        return {'accepted':False,'reason':'bad_shape_or_nonfinite'}
    z=np.rint(a).astype(np.int64)
    if not np.all(np.abs(a-z)<1e-5):
        return {'accepted':False,'reason':'nonintegral_solver_values'}
    r=model['matrix']@z
    ok=(np.all(z>=model['vlo']) and np.all(z<=model['vhi'])
        and np.all(r>=model['lower']) and np.all(r<=model['upper']))
    return {'accepted':bool(ok),'reason':'exact_integer_rows' if ok else 'integer_constraint_failure',
        'vector':z if ok else None}

def validate_words(words):
    assert len(words)==228 and words[0]
    width=len(words[0]);trace=[]
    for t,Q in enumerate(words):
        if len(Q)!=width or any(type(x)is not int or not 0<=x<=18 for x in Q):
            return {'accepted':False,'first_failed_phase':t,'reason':'natural_word_bound'}
        Z,info=step(Q,t%76);same=Z==words[(t+1)%228]
        trace.append({'phase':t,'checks':info['checks'],'low_exit':info['low_exit'],
                      'high_exit':info['high_exit'],'same_next_word':same})
        if Z is None or not same:
            return {'accepted':False,'first_failed_phase':t,'reason':'original_bridge_guard_or_word_mismatch','trace':trace}
    return {'accepted':True,'period':228,'width':width,'literal_endpoint_equal':True,
            'root_mass':sum(words[0]),'trace':trace,'lean_witness_supplied':False}

def as_scipy(model):
    return Bounds(model['vlo'],model['vhi']),LinearConstraint(
        model['matrix'].astype(float),model['lower'],model['upper'])
