#!/usr/bin/env python3
import hashlib,json,math,pathlib,re,sys,traceback
ROOT=pathlib.Path(sys.argv[2]); DATA=json.loads(pathlib.Path(sys.argv[1]).read_text())
CHECKS=[]; CERTIFICATES=[]
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def norm(s): return re.sub(r"\s+","",s)
def check(label,value,detail=None):
    CHECKS.append({"check":label,"pass":bool(value),"detail":detail})
    if not value: raise AssertionError(label)
def binder_count(header):
    s=header.strip(); i=0; names=[]
    while i<len(s) and s[i]=="(":
        depth=0; j=i
        while j<len(s):
            if s[j]=="(": depth+=1
            if s[j]==")":
                depth-=1
                if depth==0: break
            j+=1
        if j==len(s): raise ValueError("unclosed binder")
        names.extend(s[i+1:j].split(":",1)[0].split())
        i=j+1
        while i<len(s) and s[i].isspace(): i+=1
    return names
def private_body(src,name):
    start=src.index("private theorem "+name)
    m=re.search(r"\n(?:private theorem|theorem|end) ",src[start+1:])
    return src[start:start+1+m.start()] if m else src[start:]
def normalize_inequality(v):
    v=tuple(int(x) for x in v)
    g=math.gcd(abs(v[0]),abs(v[1]))
    if g>1: return (v[0]//g,v[1]//g,v[2]//g),g
    return v,1
def prove_unsat(base,label):
    trace=[]; known={}
    def add(v,reason):
        raw=tuple(v); nv,g=normalize_inequality(raw)
        key=nv[:2]
        if key in known and known[key][2]<=nv[2]: return known[key]
        known[key]=nv
        trace.append({"result":list(nv),"raw":list(raw),"integer_rounding_divisor":g,"reason":reason})
        return nv
    for i,row in enumerate(base): add(row,{"premise":i})
    for variable in [0,1]:
        bad=next((v for v in known.values() if v[0]==0 and v[1]==0 and v[2]<0),None)
        if bad is not None:
            CERTIFICATES.append({"label":label,"premises":[list(x) for x in base],"contradiction":list(bad),"steps":trace})
            return True
        rows=list(known.values())
        positive=[v for v in rows if v[variable]>0]
        negative=[v for v in rows if v[variable]<0]
        kept={v[:2]:v for v in rows if v[variable]==0}
        known=kept
        for a in positive:
            for b in negative:
                ma=-b[variable]; mb=a[variable]
                add([ma*a[k]+mb*b[k] for k in range(3)],{"eliminate":variable,"left":list(a),"right":list(b),"multipliers":[ma,mb]})
    bad=next((v for v in known.values() if v[0]==0 and v[1]==0 and v[2]<0),None)
    CERTIFICATES.append({"label":label,"premises":[list(x) for x in base],"contradiction":list(bad) if bad else None,"steps":trace})
    return bad is not None
def scalar_header(c):
    l,B,y=c["low"],c["back"],c["out"]
    q="x / 10" if l==0 else "(x + 1) / 10"
    lhs=("10 * a" if B==0 else "10 * (a + 1)")
    if y: lhs=str(y)+" + "+lhs
    rhs="2 * x"+(" + 1" if l else "")+" + b"
    x,a,b=c["target"]
    return "(x a b : Nat) (hb : b ≤ 1) (hl : a = "+q+") (hr : "+str(B)+" = (x + b) / 10) (he : "+lhs+" = "+rhs+") : x = "+str(x)+" ∧ a = "+str(a)+" ∧ b = "+str(b)
def main():
    s=DATA["selected"]["source"]; a=DATA["selected"]["audit"]; build=DATA["build_input"]
    check("source_pin",pin(s.encode())==DATA["selected"]["source_pin"])
    check("audit_pin",pin(a.encode())==DATA["selected"]["audit_pin"])
    check("source_on_disk",(ROOT/("sources/"+build["module"].replace(".","/")+".lean")).read_text()==s)
    check("audit_on_disk",(ROOT/"audit/ImportedAudit.lean").read_text()==a)
    check("build_source_literal",build["source"]==s)
    check("build_audit_literal",build["audit"]==a)
    check("one_construction",DATA["build_receipt"]["source_constructions"]==1)
    check("no_native",DATA["build_receipt"]["native_attempts"]==0)
    check("exact_import",s.splitlines()[0]=="import P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound")
    check("no_proof_holes",not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",s))
    check("exact_public_names",re.findall(r"(?m)^theorem (\w+)",s)==[p["name"]for p in build["publics"]])
    check("eight_private_helpers",len(re.findall(r"(?m)^private theorem ",s))==8)
    for p in build["publics"]:
        check(p["name"]+":arity",binder_count(p["header"])==p["arguments"],p["arity"])
        check(p["name"]+":source_type",norm("theorem "+p["name"]+" "+p["header"]+" :=") in norm(s))
        check(p["name"]+":audit_type",norm("example "+p["header"]+" :=") in norm(a))
        call=build["module"]+"."+p["name"]+" "+" ".join(p["arguments"])
        check(p["name"]+":audit_application",norm(call)in norm(a))
        check(p["name"]+":axioms_query",("#print axioms "+build["module"]+"."+p["name"])in a)
    prov=DATA["providers"]
    check("accepted_source_pin",pin(prov["accepted_source"].encode())["git_blob"]==build["dependencies"]["accepted_source"])
    check("accepted_audit_pin",pin(prov["accepted_audit"].encode())["git_blob"]==build["dependencies"]["accepted_audit"])
    check("accepted_native_source",prov["accepted_result"]["selected"]["source"]["git_blob"]==build["dependencies"]["accepted_source"])
    check("accepted_native_audit",prov["accepted_result"]["selected"]["audit"]["git_blob"]==build["dependencies"]["accepted_audit"])
    check("accepted_three_stages",len(prov["accepted_result"]["stages"])==3 and all(x["status"]=="PASS"for x in prov["accepted_result"]["stages"]))
    check("literal_carry_helper",private_body(s,"fringe_carry_equations").strip()==private_body(prov["accepted_source"],"fringe_carry_equations").strip())
    ex=prov["foundation_excerpts"]
    check("back_index_definition","carry q (L - i)"in ex["backCarry"]["body"])
    check("admissible_symmetry","(∀ i, i < L → q i = q (L - 1 - i))"in ex["nextWidth_and_Admissible"]["body"])
    check("carry_initial_and_recurrence","| 0 => 0"in ex["carry"]["body"]and"/ 10"in ex["carry"]["body"])
    check("foundation_nongrowing_exact_call",norm("next_column_no_overflow q N i hi hq.2.2.2.1 hNG")in norm(s))
    check("foundation_index_conversion",norm("have hIndex : N - 1 - i = N - (i + 1) := by omega")in norm(s))
    check("canonical_admissibility_provider","(hc : Canonical n d L) : Admissible L (columnSum d L)"in ex["canonical_admissible"]["body"])
    for k,call in enumerate(DATA["calls"]):
        check("typed_call_"+str(k)+":operand_count",len(call["args"])==call["arity"],call["callee"])
        check("typed_call_"+str(k)+":literal_application",norm(call["callee"]+" "+" ".join(call["args"]))in norm(s),call["role"])
    for c in build["contracts"]:
        header=scalar_header(c)
        body=private_body(s,c["name"])
        check(c["name"]+":full_contract",norm("private theorem "+c["name"]+" "+header+" := by omega")==norm(body))
        check(c["name"]+":three_nat_vars",binder_count(header)==["x","a","b","hb","hl","hr","he"])
        l,B,y=c["low"],c["back"],c["out"]; tx,ta,tb=c["target"]
        check(c["name"]+":target_satisfies",ta==(tx+l)//10 and B==(tx+tb)//10 and y+10*(ta+B)==2*tx+l+tb and tb<=1)
        for b in (0,1):
            base=[(1,0,0),(0,1,0),(1,-10,l),(-1,10,9-l),(1,0,b-10*B),(-1,0,10*B+9-b),(2,-10,l+b-y-10*B),(-2,10,-l-b+y+10*B)]
            if b!=tb:
                check(c["name"]+":opposite_back_unsat",prove_unsat(base,c["name"]+":b="+str(b)))
            else:
                negations=[("x_lt",(-1,0,tx-1)),("x_gt",(1,0,-tx-1)),("a_lt",(0,-1,ta-1)),("a_gt",(0,1,-ta-1))]
                for label,neg in negations:
                    check(c["name"]+":"+label+"_unsat",prove_unsat(base+[neg],c["name"]+":"+label))
    check("exact_reflected_bit_partition",all(c["target"][2]in(0,1)for c in build["contracts"]))
    check("public_no_extra_room","(hN : 5 ≤ N)"in s and"(hO : 5 ≤ O)"in s and not re.search(r"\(h[NOP] : 6 ≤",s))
    check("no_fresh_witness",not any(x in s for x in ["canonical_exists","obtain ⟨p,","obtain ⟨o,"]))
    check("tail8_correlated",norm("Or.inl ⟨hEight, hQ4, hBack5⟩")in norm(s))
    check("tail9_correlated",norm("Or.inr ⟨hNine, hQ4, hBack5⟩")in norm(s))
    check("same_map_tail_rewrite",norm("rw [hMap 4 (hIndex 4 (by decide))] at hProfile")in norm(s))
    check("whole_width_map_profile_return",norm("exact ⟨hP5, hNG, hPO, hWidth, hMap, hProfile⟩")in norm(s))
    check("manual_twelve_findings",len(DATA["manual"]["findings"])==12 and all(x["result"]=="PASS"for x in DATA["manual"]["findings"]))
    check("uncompiled_qualification",DATA["manual"]["formal_verification"]["new_module_compiled"]is False)
    return {"status":"PASS_SOURCE_ONLY","checks":len(CHECKS),"findings":len(DATA["manual"]["findings"]),"new_scalar_contracts":6,"universal_affine_contradictions":len(CERTIFICATES),"call_sites":len(DATA["calls"]),"call_operands":sum(c["arity"]for c in DATA["calls"]),"audit_operands":sum(p["arity"]for p in build["publics"])}
try:
    summary=main()
except Exception as e:
    summary={"status":"FAIL_SOURCE_REVIEW","error":type(e).__name__+": "+str(e),"checks":len(CHECKS),"traceback":traceback.format_exc()}
report={"schema":"p196-support388-O10911089-author-report-v1","summary":summary,"selected":{"source":DATA["selected"]["source_pin"],"audit":DATA["selected"]["audit_pin"]},"input":pin(pathlib.Path(sys.argv[1]).read_bytes()),"checker":pin(pathlib.Path(__file__).read_bytes()),"checks":CHECKS,"manual":DATA["manual"],"certificates":CERTIFICATES,"native_attempts":0,"inverse_calls":0,"rank_calls":0,"old_proof_replays":0}
path=ROOT/"AUTHOR_REPORT.json"
if path.exists(): raise RuntimeError("Refuse to overwrite first comparison")
path.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(summary,indent=2))
sys.exit(0 if summary["status"]=="PASS_SOURCE_ONLY"else 1)
