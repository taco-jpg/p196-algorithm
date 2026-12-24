import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parents[3]
input_path=root/"research/checkpoints/serotine10-000-adjacent-20261224/product.json"
raw=input_path.read_bytes()
saved=json.loads(raw)
edges={(e["x"],tuple(e["p"]),tuple(e["q"])) for e in saved["edges"]}
def reflect_state(s):
    return tuple(2*(x%2)+x//2 for x in s)
rows=[]
for previous in [1,10,8,17]:
    for middle in range(19):
        actual_middle_carry=(middle+previous//10)//10
        flank=(middle+previous//10)%10+(previous+(middle+actual_middle_carry)//10)%10
        center=2*((middle+actual_middle_carry)%10)
        states=sorted({tuple(e["q"]) for e in saved["edges"]
            if e["x"]==flank and e["p"]==[1,1]
            and (center,tuple(e["q"]),reflect_state(e["q"])) in edges})
        rows.append({"previous":previous,"middle":middle,"actual_middle_carry":actual_middle_carry,
            "flank":flank,"center":center,"states":[list(s) for s in states]})
result={"status":"COMPUTATIONAL_SOURCE_FILTER_ONLY_NOT_LEAN_ACCEPTED",
    "input_path":str(input_path.relative_to(root)),"input_sha256":hashlib.sha256(raw).hexdigest(),
    "script_sha256":hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    "saved_edge_count":len(saved["edges"]),"controls":rows,
    "accepted_controls":[r for r in rows if r["states"]],
    "scope":"76 original four-class/middle inputs filtered through already saved166 edgeB edges. No regenerated graph or new orbit experiment. Actual-source binding and Lean proof pending researcher18."}
out=pathlib.Path(__file__).with_name("three_core_filter_result.json")
out.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"input_sha256":result["input_sha256"],
    "controls":len(rows),"allowed":result["accepted_controls"],
    "output_sha256":hashlib.sha256(out.read_bytes()).hexdigest()}))

