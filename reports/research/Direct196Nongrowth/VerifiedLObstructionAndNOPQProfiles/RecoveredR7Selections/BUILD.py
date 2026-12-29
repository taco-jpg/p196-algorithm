import hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).parent
BASE=Path("/workspace/scratch/p196-direct386-original8-L-native-v105")
INDEX=json.loads((BASE/"SOURCE_INDEX.json").read_text())
PAIRS=[
("e90","e90c75fa4fe238c633985171f91941d74daba52d","aa0d92db58a798c8eab8c1f5bb982b8eedfca71d"),
("ce70","ce70bcb6d22cd93197675b818c3d0b561183874d","6b56e6de551536208e7b21fdc7a5f5b983a23378"),
("6b760","6b7609a274ccde8e9ad2792578a6d7829f38d5f1","979f11ce860e1ea05821b5657f7d17a2a8f1f8c3"),
("9d852","9d852c4d6f456552b4980a7bc18a604fabc567fa","3b6d4e087eada05ff9786a74503936fc5d99da15"),
("36ee","36ee5aa81b2b35c8d9b62f5066566013bee440b1","1aa54b3e5d1e3badccdb8419f91e687355b122be")]
OLD="FirstJSixColumnPredecessors"
NEW="FirstJSixColumnFastPredecessors"
def ident(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest())
provider=Path("/workspace/scratch/p196-root370-first-j-six-fast-native-v103/attempt2-kernel-rows/sources/P196/Direct196Nongrowth/FirstJSixColumnFastPredecessors.lean").read_text()
assert ident(provider)["git_blob"]=="760eec9aeeceb34b9da611108a115951f3dc52dd"
original_table=INDEX["P196.Direct196Nongrowth.FirstJSixColumnPredecessors"]["raw"]
assert ident(original_table)["git_blob"]=="6515ac965543691edc59b95180601a67e7db9c0f"
def data(s):
 rows=re.search(r"def frontierRows[^:]*:.*?:=\s*(.*?)\ndef frontierTargets",s,re.S).group(1).strip()
 targets=re.search(r"def frontierTargets[^:]*:.*?:=\s*(.*?)\ndef frontierPairs",s,re.S).group(1).strip()
 return rows,targets
assert data(original_table)==data(provider)
native=Path("/workspace/scratch/p196-root370-first-j-six-fast-native-v103/attempt2-kernel-rows/RESULT.json").read_text()
assert json.loads(native)["status"]=="THREEPASS_EXACT_SELECTED_TARGET"
assert ident(native)["git_blob"]=="c60db56b3f1560f0d6d3aedffeeb85dbf9397f20"
inputs={"schema":"p196.first-j-fast-membership-substitution-input.v1","authority":"Root370 original8-L minimal native chain; explicit import/namespace-only substitution authorized","pairs":[],"original_table":{"raw":original_table,"pin":ident(original_table)},"selected_provider":{"raw":provider,"pin":ident(provider)},"provider_native":{"raw":native,"pin":ident(native)},"scope":"Exact five original8 sources e90 through36ee. No inverse computation, accepted proof replay, changed caller, new reflected-bit premise, or ordered-equality assertion."}
for label,sp,ap in PAIRS:
 found=[(m,v) for m,v in INDEX.items() if v.get("pin",{}).get("git_blob")==sp];assert len(found)==1
 module,v=found[0];src=v["raw"];aud=(ROOT/"history"/(label+".audit.lean")).read_text()
 assert ident(src)["git_blob"]==sp and ident(aud)["git_blob"]==ap
 inputs["pairs"].append(dict(label=label,module=module,source=src,source_pin=ident(src),audit=aud,audit_pin=ident(aud)))
(ROOT/"INPUT.json").write_text(json.dumps(inputs,indent=2)+"\n")
ledger=[]
for item in inputs["pairs"]:
 old=item["source"];new=old.replace(OLD,NEW);n=old.count(OLD)
 assert n>0 and NEW not in old and new.replace(NEW,OLD)==old
 header=lambda s:re.findall(r"(?m)^theorem (global_[\s\S]*?) := by",s)
 assert header(old)==header(new) and len(header(old))==1
 assert "sorry" not in re.sub(r"/\-.*?\-/","",new,flags=re.S) and not re.search(r"\badmit\b",new)
 target=ROOT/"selected"/(item["module"].replace(".","/")+".lean")
 target.parent.mkdir(parents=True,exist_ok=True);target.write_text(new)
 hist=ROOT/"history"/(item["label"]+".source.lean");hist.write_text(old)
 audit=ROOT/"audits"/(item["label"]+".audit.lean");audit.parent.mkdir(exist_ok=True);audit.write_text(item["audit"])
 ops=[dict(offset=m.start(),before=OLD,after=NEW) for m in re.finditer(OLD,old)]
 ledger.append({"label":item["label"],"module":item["module"],"old_source":item["source_pin"],"selected_source":dict(path=str(target),**ident(new)),"audit":dict(path=str(audit),**ident(item["audit"])),"replacement_count":n,"forward_ops":ops,"inverse":"Replace every FirstJSixColumnFastPredecessors token with FirstJSixColumnPredecessors; byte-exact original recovered.","public_global_full8_header_literal":True,"audit_literal":True,"all_other_source_bytes_literal":True})
assert sum(x["replacement_count"] for x in ledger)==13
result={"schema":"p196.first-j-fast-membership-substitution-result.v1","status":"EXACT_SOURCE_DATA_API_SUBSTITUTION_VALIDATED_UNCOMPILED","sources":ledger,"source_count":5,"audit_count":5,"total_namespace_tokens":13,"saved_frontierRows_literal_equal":True,"saved_frontierTargets_definition_literal_equal":True,"provider":ident(provider),"provider_native":ident(native),"new_native_calls":0,"inverse_computations":0,"old_author_or_mathematical_suites_replayed":0,"new_public_axioms":0,"original8_L_compiled":False,"historical_ordered_table":"Original6515 source and failed replay qualification preserved. No ordered equality used or asserted by this successor.","scope_limit":"This is a literal data/API migration. Native compilation of the actual chain remains pending its earlier provider closure."}
(ROOT/"RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"source_count":5,"tokens":13,"sources":[{"module":x["module"],"source":x["selected_source"]["git_blob"],"audit":x["audit"]["git_blob"]} for x in ledger],"input":ident((ROOT/"INPUT.json").read_bytes()),"result":ident((ROOT/"RESULT.json").read_bytes())}))
