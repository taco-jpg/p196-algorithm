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
    old=DATA["original"]; new=DATA["selected"]; build=DATA["build_input"]
    s=new["source"]; a=new["audit"]; r0=old["source"]
    check("selected_source_pin",pin(s.encode())==new["source_pin"])
    check("selected_audit_pin",pin(a.encode())==new["audit_pin"])
    check("R0_source_pin",pin(r0.encode())==old["source_pin"])
    check("selected_source_disk",(ROOT/("selected-r1/sources/"+build["module"].replace(".","/")+".lean")).read_text()==s)
    check("selected_audit_disk",(ROOT/"selected-r1/audit/ImportedAudit.lean").read_text()==a)
    report_bytes=(ROOT/old["failed_report_path"]).read_bytes()
    check("failed_report_exact",pin(report_bytes)==old["failed_report_pin"])
    prior=json.loads(report_bytes)
    check("failed_R0_preserved",prior["summary"]["status"]=="FAIL_SOURCE_REVIEW" and prior["summary"]["checks"]==117)
    check("failed_R0_location",prior["checks"][-1]["check"]=="column_nine_one_one:x_gt_unsat" and prior["checks"][-1]["pass"]is False)
    check("prior_passed_records",sum(c["pass"]for c in prior["checks"])==116)
    restored=s
    for j,e in enumerate(reversed(DATA["correction"]["edits"])):
        check("inverse_unique_"+str(j),restored.count(e["after"])==1)
        restored=restored.replace(e["after"],e["before"])
    check("complete_exact_inverse",restored==r0)
    check("audit_byte_literal",a==old["audit"])
    check("source_no_holes",not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",s))
    for p in build["publics"]:
        check(p["name"]+":literal_type",norm("theorem "+p["name"]+" "+p["header"]+" :=")in norm(s) and norm("theorem "+p["name"]+" "+p["header"]+" :=")in norm(r0))
        check(p["name"]+":arity",binder_count(p["header"])==p["arguments"])
        check(p["name"]+":full_applied_audit",norm("example "+p["header"]+" :=")in norm(a) and norm(build["module"]+"."+p["name"]+" "+" ".join(p["arguments"]))in norm(a))
        check(p["name"]+":axioms_query",("#print axioms "+build["module"]+"."+p["name"])in a)
    reused=[]
    for c in build["contracts"][:-1]:
        check(c["name"]+":unchanged_private_body",private_body(s,c["name"])==private_body(r0,c["name"]))
        certs=[x for x in prior["certificates"]if x["label"].startswith(c["name"]+":")]
        check(c["name"]+":five_existing_complete_certificates",len(certs)==5 and all(x["contradiction"]is not None for x in certs))
        reused.extend(x["label"]for x in certs)
    check("reused_certificates_count",len(reused)==25)
    check("unchanged_physical_helpers",all(private_body(s,k)==private_body(r0,k)for k in ["fringe_carry_equations","fringe_nongrowing_equation"]))
    for j,c in enumerate(DATA["original_calls"]):
        if c["callee"]=="column_nine_one_one": continue
        check("unchanged_application_"+str(j),norm(c["callee"]+" "+" ".join(c["args"]))in norm(s),c["role"])
    call=DATA["selected_call"]
    check("selected_tail_call_full8",len(call["args"])==8 and norm(call["callee"]+" "+" ".join(call["args"]))in norm(s))
    check("added_bound_exact_projection",call["args"][3]=="(hq.2.2.1 4 (hIndex 4 (by decide)))")
    check("existing_room",norm("have hIndex (i : Nat) (hi : i < 5) : i < N := Nat.lt_of_lt_of_le hi hN")in norm(s))
    check("bound_from_unchanged_public_admissible","(hq : Admissible N q)"in build["publics"][0]["header"])
    c=build["contracts"][-1]
    expected=scalar_header(c).replace("(hb : b ≤ 1)","(hx : x ≤ 18) (hb : b ≤ 1)")
    check("selected_tail_contract",norm("private theorem "+c["name"]+" "+expected+" := by omega")==norm(private_body(s,c["name"])))
    check("selected_tail_binders",binder_count(expected)==["x","a","b","hx","hb","hl","hr","he"])
    check("selected_tail_three_nat_only","(x a b : Nat)"in expected)
    x,a0,b=19,2,0
    check("R0_counterexample_premises",b<=1 and a0==(x+1)//10 and 1==(x+b)//10 and 9+10*(a0+1)==2*x+1+b)
    check("R0_counterexample_conclusion_false",not(x==14 and a0==1 and b==0))
    check("R1_excludes_only_inadmissible_counterexample",not(x<=18))
    l,B,y=c["low"],c["back"],c["out"]; tx,ta,tb=c["target"]
    check("R1_target_satisfies",tx<=18 and ta==(tx+l)//10 and B==(tx+tb)//10 and y+10*(ta+B)==2*tx+l+tb and tb<=1)
    for b in (0,1):
        base=[(1,0,0),(0,1,0),(-1,0,18),(1,-10,l),(-1,10,9-l),(1,0,b-10*B),(-1,0,10*B+9-b),(2,-10,l+b-y-10*B),(-2,10,-l-b+y+10*B)]
        if b!=tb:
            check("selected_tail:opposite_back_unsat",prove_unsat(base,"R1:tail9:b="+str(b)))
        else:
            for label,neg in [("x_lt",(-1,0,tx-1)),("x_gt",(1,0,-tx-1)),("a_lt",(0,-1,ta-1)),("a_gt",(0,1,-ta-1))]:
                check("selected_tail:"+label+"_unsat",prove_unsat(base+[neg],"R1:tail9:"+label))
    check("all_six_scalar_contracts_covered",len(reused)==25 and len(CERTIFICATES)==5)
    check("output_tail8_retained",norm("Or.inl ⟨hEight, hQ4, hBack5⟩")in norm(s))
    check("output_tail9_retained",norm("Or.inr ⟨hNine, hQ4, hBack5⟩")in norm(s))
    check("same_map_tail_rewrite",norm("rw [hMap 4 (hIndex 4 (by decide))] at hProfile")in norm(s))
    check("whole_width_map_profile_return",norm("exact ⟨hP5, hNG, hPO, hWidth, hMap, hProfile⟩")in norm(s))
    check("manual_repair_disclosed",len(DATA["manual"]["findings"])==13 and DATA["manual"]["findings"][-1]["id"]=="R0_private_counterexample_and_repair")
    check("no_compilation_claim",DATA["manual"]["formal_verification"]["new_module_compiled"]is False)
    return {"status":"PASS_SOURCE_ONLY_R1_FOCUSED","new_checks":len(CHECKS),"manual_findings":13,"new_universal_contracts":1,"new_universal_contradictions":len(CERTIFICATES),"reused_universal_contracts":5,"reused_contradictions":len(reused),"public_arities":[6,12],"new_tail_application_arity":8,"source_constructions_total":2,"author_executions_total":2,"prior_failed_author_executions":1,"native_attempts":0,"reused_certificate_labels":reused}
try:
    summary=main()
except Exception as e:
    summary={"status":"FAIL_FOCUSED_REVIEW","error":type(e).__name__+": "+str(e),"new_checks":len(CHECKS),"traceback":traceback.format_exc()}
report={"schema":"p196-support388-O10911089-focused-author-report-r1","summary":summary,"selected":{"source":DATA["selected"]["source_pin"],"audit":DATA["selected"]["audit_pin"]},"input":pin(pathlib.Path(sys.argv[1]).read_bytes()),"checker":pin(pathlib.Path(__file__).read_bytes()),"preserved_failure":DATA["original"]["failed_report_pin"],"checks":CHECKS,"manual":DATA["manual"],"new_certificates":CERTIFICATES,"native_attempts":0,"inverse_calls":0,"rank_calls":0,"old_proof_replays":0}
out=ROOT/"AUTHOR_REPORT_R1.json"
if out.exists(): raise RuntimeError("Refuse to overwrite focused comparison")
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(summary,indent=2))
sys.exit(0 if summary["status"]=="PASS_SOURCE_ONLY_R1_FOCUSED"else 1)
