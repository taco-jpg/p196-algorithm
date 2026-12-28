import json,hashlib,pathlib,sys
inp=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);d=json.loads(inp.read_text())
def pin_bytes(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
for name,v in d["files"].items():
    p=pin_bytes(v["raw"].encode())
    assert p["git_blob"]==v["pin"]["git_blob"] and p["sha256"]==v["pin"]["sha256"],name
donor=d["files"]["ActualO"]["raw"]
a=donor.index("  obtain ⟨e, N, he⟩ := DecimalDigits.canonical_exists")
b=donor.index("  have hPair := numeric196_N_predecessor_supported",a)
block=donor[a:b]
source=d["prefix"]+d["firstHeader"]+" := by\n"+block+d["firstTail"]+d["secondHeader"]+d["secondProof"]
audit="import "+d["module"]+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen SevenColumnProjection SevenColumn.Certificate\nopen Direct196Nongrowth\nopen Direct196Nongrowth.FirstJSixColumnImmediatePCuts\nset_option autoImplicit false\nset_option Elab.async false\n\n"
for h in [d["firstHeader"],d["secondHeader"]]:
    name=h.split()[1]
    audit+=h.replace("theorem "+name,"example",1)+" := by\n  exact "+d["namespace"]+"."+name+" t ht d L hd hL hTarget\n\n"
audit+="#print axioms "+d["namespace"]+".numeric196_O_has_mixed_P\n#print axioms "+d["namespace"]+".numeric196_N_has_two_step_P\n"
out.mkdir(parents=True,exist_ok=False)
def save(name,s):
    p=out/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("x") as f:f.write(s)
    return {"path":str(p),**pin_bytes(s.encode())}
sp=save("sources/P196/Direct196Nongrowth/FirstJSixColumnActualPSupplier.lean",source)
ap=save("audit/FirstJSixColumnActualPSupplierAudit.lean",audit)
metadata={"schema":"direct386-actual-P-two-endpoint-build-v1","source":sp,"audit":ap,"input":pin_bytes(inp.read_bytes()),"builder":pin_bytes(pathlib.Path(__file__).read_bytes()),"public_names":["numeric196_O_has_mixed_P","numeric196_N_has_two_step_P"],"public_arities":[7,7],"audit_arguments":14,"canonical_block_donor":d["files"]["ActualO"]["pin"],"canonical_block":pin_bytes(block.encode()),"construction_count":1,"author_comparisons":0,"native_calls":0,"inverse_calls":0,"rank_proof_replays":0,"source_only":True}
mp=save("BUILD_METADATA.json",json.dumps(metadata,indent=2)+"\n")
print(json.dumps({"source":sp,"audit":ap,"metadata":mp,"canonical_block_bytes":len(block.encode()),"native_calls":0}))
