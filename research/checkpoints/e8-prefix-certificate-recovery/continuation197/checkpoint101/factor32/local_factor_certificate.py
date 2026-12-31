#!/usr/bin/env python3
"""Literal positive certificate renderer. No solver, map, or Lean process calls."""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

RECURRENCE_PIN = json.loads(r'''{"git_blob":"86be1eab703c065825400a4e743263fec69409c1","bytes":9344,"sha256":"d7f96b1cfff967d9c3dff5680c43349aec1e77f2e8694c518f84856d529d1d3c"}''')
TERMINAL_ROWS = [[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]]

def require(ok,message):
    if not ok: raise ValueError(message)

def pin_bytes(raw):
    if isinstance(raw,str): raw=raw.encode("utf-8")
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def read_json(path):
    raw=Path(path).read_bytes()
    return json.loads(raw.decode("utf-8")),pin_bytes(raw)

def nat(x,upper):
    return type(x) is int and 0<=x<=upper

def array_nat(xs):
    return "#["+",".join(str(x) for x in xs)+"]"

def list_nat(xs):
    return "["+",".join(str(x) for x in xs)+"]"

def array_port(xs):
    return "#["+",".join("⟨"+",".join(str(x) for x in p)+"⟩" for p in xs)+"]"

def endpoint_types(depth):
    return {
        "arithmetic_certificate":"DonorCertificate 0 terminalBits allChoices",
        "joined":"""Joined allColumns (fun i : Time => donorPort 0 i.val) (terminalProfile terminalBits) ∧
    allColumns.length="""+str(depth),
        "physical":"""∀ i : Time,
    Valid i.val (donorPort 0 i.val) ∧
    compactOK i.val (donorPort 0 i.val) (assembledRows allColumns i)=true ∧
    compactStep i.val (donorPort 0 i.val) (assembledRows allColumns i)=
      assembledRows allColumns (tick i)""",
        "witness":"""Rec0Rotation.CompactArbitraryCycle.compactCycleCheck 0 3
    (sampleLaps (assembledRows allColumns))=true""",
        "core_data":"firstCore.length="+str(2*depth+2)+""" ∧ firstCore.reverse=firstCore ∧
    (∀ d ∈ firstCore, d≤18)""",
        "seed":"""∀ (q : Nat) (hq : 240≤q),
    0<val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧
    Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧
    wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =
      template 0 (q+3) (replaceCore 0 periodicDonor firstCore)"""
    }

COMMON_OPEN = """open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactDonorCarryRecurrence
set_option autoImplicit false
set_option Elab.async false
"""

def validate_inputs(candidate,validation,map_readback,contract,pins):
    c,v,m,k=candidate,validation,map_readback,contract
    require(k.get("schema")=="p196.local-factor.contract.v1" and k.get("status")=="QUALIFIED_INPUT_SOURCE",
            "Held source contract")
    require(pin_bytes(Path(__file__).read_bytes())==k["sources"]["renderer"],"Exact renderer source")
    require(v.get("status")=="TOTAL_MODEL_EVERY_CLAUSE_FULL_LINKS_SCALAR_TRACE_PASS" and
            v.get("candidate")==pins["candidate"] and v.get("sourceFiles")==k["sources"],"Validated candidate receipt")
    require(m.get("status")=="THREE_ORIGINAL80_MAPS_MATCH" and m.get("candidate")==pins["candidate"] and
            m.get("model_validation")==pins["validation"] and m.get("original_map_calls")==3,
            "Three exact original80-map calls")
    require(m.get("map_checker_source")==k["sources"]["mapChecker"],"Original-map checker source")
    require(all(x.get("contract")==pins["contract"] for x in (c,v,m)),"Same bound source contract")
    require(c.get("schema")=="p196.local-factor.candidate.v1" and
            c.get("status")=="VERIFIED_TOTAL_MODEL_LINKS_AND_SCALAR_TRACE_AWAITING_ORIGINAL_MAP_READBACK",
            "Candidate lifecycle")
    require(c["sourcePins"]["recurrence115"]==RECURRENCE_PIN and
            k["suppliers"]["recurrence115"]==RECURRENCE_PIN,"Accepted115 supplier")
    cfg=c["config"]
    r=cfg["depth"]
    require(nat(r,256) and r>=1 and cfg["u"]==0 and cfg["period"]==240,"Selected depth/u/time")
    require(k["scope"]["depth"]==r and k["scope"]["head_filter"] is None and
            k["scope"]["lap_distinctness_filter"] is None and k["scope"]["canonical_pruning"] is False,
            "Selected complete source scope")
    E,P,X,K=c["terminal_bits"],c["profiles_exterior_to_interior"],c["columns_exterior_to_interior"],c["choices_exterior_to_interior"]
    require(len(E)==240 and all(nat(x,1) for x in E),"Literal terminal bits")
    require(len(P)==r+1 and all(len(row)==240 for row in P),"Literal full profiles")
    for row in P:
        for p in row:
            require(isinstance(p,list) and len(p)==3 and nat(p[0],1) and nat(p[1],1) and nat(p[2],9),"Literal Port")
    require(len(X)==r and all(len(row)==240 and all(nat(x,18) for x in row) for row in X),"Literal columns")
    require(len(K)==r and all(len(row)==60 and all(nat(x,15) for x in row) for row in K),"Literal Fin16 choices")
    require(len(c["all241_rows"])==241,"All241 literal rows")
    for t,row in enumerate(c["all241_rows"]):
        left=[X[j][t%240] for j in range(r)]
        require(row==left+TERMINAL_ROWS[t%12]+list(reversed(left)),"Literal assembled row identity")
    require(c["all241_rows"][0]==c["all241_rows"][240],"Actual C240 return")
    require(c["checkpoints"]==[{"t":t,"row":c["all241_rows"][t]} for t in (0,80,160,240)],
            "Four exact checkpoints")
    return r,E,P,X,K

def render(candidate,validation,map_readback,contract,pins):
    r,E,P,X,K=validate_inputs(candidate,validation,map_readback,contract,pins)
    module="Root197LocalFactorR"+str(r)+"U0Candidate"
    types=endpoint_types(r)
    out=[
        "import CompactDonorCarryRecurrence\n",
        "/- Literal finite certificate; native acceptance is a separate Root-owned gate. -/\n",
        "namespace "+module+"\n",
        COMMON_OPEN,
        "set_option maxRecDepth 20000\nset_option maxHeartbeats 4000000\n\n",
        "private def terminalBitTable : Array Nat := "+array_nat(E)+"\n",
        "def terminalBits (i : Time) : Fin 2 :=\n",
        "  ⟨(terminalBitTable.getD i.val 0)%2,by omega⟩\n\n"
    ]
    # Level zero is the literal terminal. Each next level adds the SAME outer column.
    for level in range(r+1):
        out.append("private def profileTable_"+str(level)+" : Array Port := "+array_port(P[r-level])+"\n")
        out.append("private def profile_"+str(level)+" (i : Time) : Port :=\n"
                   "  profileTable_"+str(level)+".getD i.val ⟨0,0,0⟩\n\n")
    out.extend([
        "private def suffix_0 : List CarryChoice := []\n",
        "private def columns_0 : List Column := []\n",
        "private theorem terminal_table :\n"
        "    ∀ i : Time, terminalProfile terminalBits i=profile_0 i := by\n"
        "  decide +kernel\n",
        "private theorem profile_eq_0 :\n"
        "    computedProfile (terminalProfile terminalBits) suffix_0=profile_0 := by\n"
        "  exact funext terminal_table\n",
        "private theorem columns_eq_0 :\n"
        "    computedColumns (terminalProfile terminalBits) suffix_0=columns_0 := rfl\n",
        "private theorem arithmetic_0 : ArithmeticChain (terminalProfile terminalBits) suffix_0 :=\n"
        "  True.intro\n\n"
    ])
    for level in range(1,r+1):
        j=r-level
        a,b=str(level),str(level-1)
        out.extend([
            "private def choiceTable_"+a+" : Array Nat := "+array_nat(K[j])+"\n",
            "private def choice_"+a+" (b : Group) : Choice :=\n"
            "  ⟨(choiceTable_"+a+".getD b.val 0)%16,by omega⟩\n",
            "private def columnTable_"+a+" : Array Nat := "+array_nat(X[j])+"\n",
            "private def column_"+a+" (i : Time) : Nat := columnTable_"+a+".getD i.val 0\n",
            "private def suffix_"+a+" : List CarryChoice := choice_"+a+"::suffix_"+b+"\n",
            "private def columns_"+a+" : List Column := column_"+a+"::columns_"+b+"\n\n",
            "private theorem profile_table_"+a+" :\n"
            "    ∀ i : Time, predecessorProfile profile_"+b+" (chosenOdd choice_"+a+")\n"
            "      (chosenLow choice_"+a+") i=profile_"+a+" i := by\n"
            "  decide +kernel\n",
            "private theorem column_table_"+a+" :\n"
            "    ∀ i : Time, predecessorColumn profile_"+b+" (chosenOdd choice_"+a+") i=column_"+a+" i := by\n"
            "  decide +kernel\n",
            "private theorem compatible_"+a+" :\n"
            "    ∀ b : Group, GroupCompatible profile_"+b+" b (choice_"+a+" b) := by\n"
            "  unfold GroupCompatible ArithmeticAt\n"
            "  decide +kernel\n",
            "private theorem profile_eq_"+a+" :\n"
            "    computedProfile (terminalProfile terminalBits) suffix_"+a+"=profile_"+a+" := by\n"
            "  change predecessorProfile (computedProfile (terminalProfile terminalBits) suffix_"+b+")\n"
            "    (chosenOdd choice_"+a+") (chosenLow choice_"+a+")=profile_"+a+"\n"
            "  rw [profile_eq_"+b+"]\n"
            "  exact funext profile_table_"+a+"\n",
            "private theorem columns_eq_"+a+" :\n"
            "    computedColumns (terminalProfile terminalBits) suffix_"+a+"=columns_"+a+" := by\n"
            "  change predecessorColumn (computedProfile (terminalProfile terminalBits) suffix_"+b+")\n"
            "    (chosenOdd choice_"+a+") :: computedColumns (terminalProfile terminalBits) suffix_"+b+" =\n"
            "      column_"+a+"::columns_"+b+"\n"
            "  rw [profile_eq_"+b+",columns_eq_"+b+"]\n"
            "  exact congrArg (fun x : Column => x::columns_"+b+") (funext column_table_"+a+")\n",
            "private theorem arithmetic_"+a+" : ArithmeticChain (terminalProfile terminalBits) suffix_"+a+" := by\n"
            "  change ArithmeticChain (terminalProfile terminalBits) suffix_"+b+" ∧\n"
            "    ∀ b : Group, GroupCompatible (computedProfile (terminalProfile terminalBits) suffix_"+b+")\n"
            "      b (choice_"+a+" b)\n"
            "  refine ⟨arithmetic_"+b+",?_⟩\n"
            "  rw [profile_eq_"+b+"]\n"
            "  exact compatible_"+a+"\n\n"
        ])
    a=str(r)
    out.extend([
        "def allChoices : List CarryChoice := suffix_"+a+"\n",
        "def allColumns : List Column := columns_"+a+"\n",
        "def firstCore : List Nat := "+list_nat(candidate["all241_rows"][0])+"\n\n",
        "private theorem choices_length : allChoices.length="+a+" := rfl\n",
        "private theorem computed_columns_literal :\n"
        "    computedColumns (terminalProfile terminalBits) allChoices=allColumns := columns_eq_"+a+"\n",
        "private theorem donor_boundary : ∀ i : Time, profile_"+a+" i=donorPort 0 i.val := by\n"
        "  decide +kernel\n",
        "private theorem first_core : assembledRows allColumns (0 : Time)=firstCore := by\n"
        "  decide +kernel\n\n",
        "theorem arithmetic_certificate : "+types["arithmetic_certificate"]+" := by\n"
        "  change ArithmeticChain (terminalProfile terminalBits) suffix_"+a+" ∧\n"
        "    ∀ i : Time, computedProfile (terminalProfile terminalBits) suffix_"+a+" i=donorPort 0 i.val\n"
        "  refine ⟨arithmetic_"+a+",?_⟩\n"
        "  intro i\n"
        "  simpa only [profile_eq_"+a+"] using donor_boundary i\n\n",
        "theorem joined : "+types["joined"]+" := by\n"
        "  have h := Rec0Rotation.CompactDonorCarryRecurrence.certificate_chain\n"
        "    0 terminalBits allChoices arithmetic_certificate\n"
        "  rw [computed_columns_literal] at h\n"
        "  exact ⟨h.1,h.2.trans choices_length⟩\n\n",
        "theorem physical : "+types["physical"]+" := by\n"
        "  exact Rec0Rotation.CompactFiniteColumnCycle.joined_rows_physical\n"
        "    terminalBits allColumns (fun i : Time => donorPort 0 i.val) joined.1\n\n",
        "theorem witness : "+types["witness"]+" := by\n"
        "  have h := Rec0Rotation.CompactDonorCarryRecurrence.certificate_cycle\n"
        "    0 terminalBits allChoices arithmetic_certificate\n"
        "  simpa only [computed_columns_literal] using h\n\n",
        "theorem core_data : "+types["core_data"]+" := by\n"
        "  decide +kernel\n\n",
        "theorem seed : "+types["seed"]+" := by\n"
        "  intro q hq\n"
        "  have h := Rec0Rotation.CompactDonorCarryRecurrence.certificate_seed\n"
        "    0 (by omega) terminalBits allChoices arithmetic_certificate q hq\n"
        "  simpa only [computed_columns_literal,first_core] using h\n\n"
    ])
    for name in types:
        out.append("#print axioms "+name+"\n")
    out.append("end "+module+"\n")
    source="".join(out)
    audit=["import "+module+"\nnamespace "+module+"Audit\n",COMMON_OPEN,"open "+module+"\n\n"]
    for name,typ in types.items():
        audit.append("example : "+typ+" :=\n  @"+module+"."+name+"\n\n")
    for name in types:
        audit.append("#print "+module+"."+name+"\n#print axioms "+module+"."+name+"\n")
    audit.append("end "+module+"Audit\n")
    return module,source,"".join(audit),types

def main(argv=None):
    parser=argparse.ArgumentParser()
    for name in ("candidate","validation","map-readback","contract","out"):
        parser.add_argument("--"+name,required=True)
    args=parser.parse_args(argv)
    c,cp=read_json(args.candidate);v,vp=read_json(args.validation)
    m,mp=read_json(args.map_readback);k,kp=read_json(args.contract)
    pins={"candidate":cp,"validation":vp,"map_readback":mp,"contract":kp}
    module,source,audit,types=render(c,v,m,k,pins)
    output=Path(args.out)
    require(not output.exists(),"Fresh rendered output directory required")
    output.mkdir()
    source_raw=source.encode("utf-8");audit_raw=audit.encode("utf-8")
    with open(output/(module+".lean"),"xb") as f: f.write(source_raw)
    with open(output/(module+"Audit.lean"),"xb") as f: f.write(audit_raw)
    result={"schema":"p196.local-factor.literal-certificate.v1","status":"LITERAL_SOURCE_ONLY_NATIVE_PENDING",
            "module":module,"source":pin_bytes(source_raw),"audit":pin_bytes(audit_raw),
            "inputs":pins,"recurrence_supplier":RECURRENCE_PIN,
            "endpoints":[{"name":module+"."+name,"full_type":typ} for name,typ in types.items()],
            "all_group_codes":60*c["config"]["depth"],"all_terminal_bits":240,
            "renderer_calls":1,"solver_calls":0,"map_calls":0,"native_calls":0}
    raw=(json.dumps(result,indent=2)+"\n").encode("utf-8")
    with open(output/"RENDERED.json","xb") as f: f.write(raw)
    print(json.dumps({"status":result["status"],"source":result["source"],"audit":result["audit"],
                      "rendered":pin_bytes(raw)},sort_keys=True))

if __name__=="__main__":
    try:
        main()
    except Exception as error:
        print("REJECTED: "+str(error),file=sys.stderr)
        sys.exit(1)
