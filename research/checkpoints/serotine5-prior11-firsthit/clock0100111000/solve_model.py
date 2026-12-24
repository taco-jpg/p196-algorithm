#!/usr/bin/env python3
"""One fixed ordinary reverse-and-add MILP; no proof execution."""
from pathlib import Path
import hashlib,json,math,os,resource,time
ROOT=Path(__file__).resolve().parent
SPEC_SHA="8d24d20aa4232fb722a8ac7e0f9df9334ec539f21a4ab74e890361465f6d80df"
def dump(name,doc):
    raw=(json.dumps(doc,indent=2,sort_keys=True,allow_nan=False)+"\n").encode()
    (ROOT/name).write_bytes(raw)
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def main():
    raw=(ROOT/"spec.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()==SPEC_SHA
    spec=json.loads(raw);limits=spec["solver"]
    os.environ.update(OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",NUMEXPR_NUM_THREADS="1")
    available=sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{available[0]})
    resource.setrlimit(resource.RLIMIT_AS,(limits["address_space_bytes"],limits["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU,(limits["cpu_limit_seconds"],limits["cpu_limit_seconds"]))
    import numpy as np
    import scipy
    from scipy.optimize import Bounds,LinearConstraint,milp
    from scipy.sparse import csc_matrix
    widths=spec["widths"];clock=spec["carry_clock"]
    assert len(widths)==11 and len(clock)==10 and widths[0]==12
    assert all(widths[t+1]==widths[t]+clock[t] for t in range(10))
    names=[];lower=[];upper=[];rows=[]
    def variable(name,lo,hi):
        k=len(names);names.append(name);lower.append(lo);upper.append(hi);return k
    def fix(k,value):
        assert lower[k]<=value<=upper[k]
        lower[k]=upper[k]=value
    def constraint(terms,lo,hi,label):
        accum={}
        for k,a in terms:accum[k]=accum.get(k,0)+a
        rows.append({"name":label,"terms":[[k,a] for k,a in sorted(accum.items()) if a],"lower":lo,"upper":hi})
    digits=[[variable(f"d[{t},{i}]",0,9) for i in range(w)] for t,w in enumerate(widths)]
    for t,w in enumerate(widths):lower[digits[t][w-1]]=1
    carries=[[variable(f"c[{t},{i}]",0,1) for i in range(w+1)] for t,w in enumerate(widths[:-1])]
    for t,w in enumerate(widths[:-1]):
        fix(carries[t][0],0);fix(carries[t][w],clock[t])
        for i in range(w):
            constraint([(digits[t+1][i],1),(digits[t][i],-1),(digits[t][w-1-i],-1),
                        (carries[t][i],-1),(carries[t][i+1],10)],0,0,f"addition[{t},{i}]")
        if clock[t]:fix(digits[t+1][w],1)
    prefix_choices=[]
    def pair_terms(t,i):return [(digits[t][i],1),(digits[t][widths[t]-1-i],1)]
    for text_t,prefix in spec["paired_prefixes"].items():
        t=int(text_t)
        for i,allowed in enumerate(prefix):
            terms=pair_terms(t,i)
            if len(allowed)==1:target=allowed[0]
            else:
                assert len(allowed)==2 and allowed[1]-allowed[0]==9
                b=variable(f"prefix_choice[{t},{i}]",0,1);prefix_choices.append(b)
                terms.append((b,-9));target=allowed[0]
            constraint(terms,target,target,f"paired_prefix[{t},{i}]")
    for item in spec["additional_coefficients"]:
        t,i,v=item["time"],item["index"],item["value"]
        constraint(pair_terms(t,i),v,v,f"additional_coefficient[{t},{i}]")
    for item in spec["reflected_carry_cuts"]:
        t,k,i,v=item["time"],item["offset"],item["index"],item["value"]
        assert widths[t]-k==i
        constraint([(carries[t][i],1)],v,v,f"reflected_cut[{t},{k}]")
    for i in range(widths[10]//2):
        constraint([(digits[10][i],1),(digits[10][widths[10]-1-i],-1)],0,0,f"terminal_palindrome[{i}]")
    mismatch=[]
    for t in range(10):
        selectors=[]
        for i in range(widths[t]//2):
            mirror=widths[t]-1-i
            p=variable(f"mismatch_plus[{t},{i}]",0,1)
            m=variable(f"mismatch_minus[{t},{i}]",0,1)
            selectors.extend([p,m]);mismatch.append({"time":t,"index":i,"plus":p,"minus":m})
            constraint([(digits[t][i],1),(digits[t][mirror],-1),(p,-10)],-9,None,f"positive_difference[{t},{i}]")
            constraint([(digits[t][i],-1),(digits[t][mirror],1),(m,-10)],-9,None,f"negative_difference[{t},{i}]")
        constraint([(k,1) for k in selectors],1,1,f"nonpalindrome_witness[{t}]")
    model={"schema":1,"spec_sha256":SPEC_SHA,"variables":[{"name":n,"lower":lo,"upper":hi,"integrality":1}
          for n,lo,hi in zip(names,lower,upper)],"constraints":rows,"objective":[0]*len(names),
          "digit_variables":digits,"carry_variables":carries,"prefix_choice_variables":prefix_choices,
          "mismatch_variables":mismatch}
    model_pin=dump("milp_model.json",model)
    rr=[];cc=[];vv=[]
    for r,row in enumerate(rows):
        for c,v in row["terms"]:rr.append(r);cc.append(c);vv.append(v)
    matrix=csc_matrix((np.array(vv,dtype=float),(np.array(rr),np.array(cc))),shape=(len(rows),len(names)))
    lo=np.array([-np.inf if row["lower"] is None else row["lower"] for row in rows],dtype=float)
    hi=np.array([np.inf if row["upper"] is None else row["upper"] for row in rows],dtype=float)
    options={"disp":True,"presolve":limits["presolve"],"time_limit":limits["time_limit_seconds"],
             "node_limit":limits["node_limit"],"mip_rel_gap":limits["mip_rel_gap"]}
    with (ROOT/"milp_invocation.json").open("x") as stream:
        json.dump({"schema":1,"model":model_pin,"spec_sha256":SPEC_SHA,"solver_calls":1,
                   "scipy_version":scipy.__version__,"options":options,
                   "affinity":sorted(os.sched_getaffinity(0))},stream,indent=2)
    start=time.monotonic();cpu=time.process_time()
    result=milp(np.zeros(len(names)),integrality=np.ones(len(names),dtype=np.uint8),
                bounds=Bounds(np.array(lower),np.array(upper)),
                constraints=LinearConstraint(matrix,lo,hi),options=options)
    def finite(value):
        if value is None:return None
        value=float(value)
        return value if math.isfinite(value) else str(value)
    raw_result={"schema":1,"status":int(result.status),"success":bool(result.success),"message":str(result.message),
                "fun":finite(getattr(result,"fun",None)),"mip_node_count":finite(getattr(result,"mip_node_count",None)),
                "mip_dual_bound":finite(getattr(result,"mip_dual_bound",None)),"mip_gap":finite(getattr(result,"mip_gap",None)),
                "wall_seconds":time.monotonic()-start,"cpu_seconds":time.process_time()-cpu,
                "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                "model":model_pin,"variables":len(names),"constraints":len(rows),"scipy_version":scipy.__version__,
                "x":None if result.x is None else [float(x) for x in result.x],
                "solver_calls":1,"lean_verified":False,"scope":"Fixed initial width12 only"}
    dump("milp_result.json",raw_result)
    if result.x is not None:
        integer=[int(round(float(x))) for x in result.x]
        errors=[]
        for k,(x,z) in enumerate(zip(result.x,integer)):
            if not math.isfinite(float(x)) or abs(float(x)-z)>1e-6:errors.append(f"noninteger:{k}")
            if not lower[k]<=z<=upper[k]:errors.append(f"variable_bound:{k}")
        for r,row in enumerate(rows):
            value=sum(a*integer[k] for k,a in row["terms"])
            if row["lower"] is not None and value<row["lower"]:errors.append(f"row_lower:{r}")
            if row["upper"] is not None and value>row["upper"]:errors.append(f"row_upper:{r}")
        dump("integer_solution_check.json",{"schema":1,"status":"PASS" if not errors else "FAIL","errors":errors,
             "checked_variables":len(names),"checked_constraints":len(rows),"assignment":integer,"solver_calls":1})
        if not errors:
            dr=[[integer[k] for k in line] for line in digits]
            cr=[[integer[k] for k in line] for line in carries]
            vals=[str(sum(d*10**i for i,d in enumerate(line))) for line in dr]
            dump("candidate.json",{"schema":1,"status":"INTEGER_MODEL_CANDIDATE_PENDING_INDEPENDENT_VERIFICATION",
                 "spec_sha256":SPEC_SHA,"values":vals,"digits":dr,"carries":cr,"widths":widths,"carry_clock":clock})
    print(json.dumps({k:raw_result[k] for k in ["status","success","message","wall_seconds","variables","constraints"]}))
if __name__=="__main__":main()
