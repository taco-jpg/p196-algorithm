"""Complete immutable author-packet identity and coherence check."""
from review_common import *
import subprocess
R=Review("packet")
m=exact_manifest(R); idx=exact_index(R)
fi=R.json(AUTHOR/"FILE_INDEX.json",{"git_blob":"0cad724614ff3d2ac26fb13d0f32be746b7d04f8","bytes":30295,"sha256":"dc961317521a785a49278f5e761b7eca30c29127e0833bdb411464231313d6b9"})
handoff=R.json(AUTHOR/"HANDOFF.json",{"git_blob":"add535b7c84c2080099cf96b240743aa33fa7e64","bytes":2202,"sha256":"3de34683a43b81861f180bb8e98022871d88d6d06fab70539484f8bdc842054b"})
sizes={f["bytes"] for f in fi["files"]}
out=subprocess.run(["rg","--files",str(AUTHOR),str(ORIGINAL),str(PRIOR),str(HERE/"history")],
                   capture_output=True,text=True,check=True)
by_blob={}
for name in out.stdout.splitlines():
 path=Path(name)
 if path.stat().st_size not in sizes:continue
 data=path.read_bytes();p=pin(data)
 by_blob.setdefault(p["git_blob"],{"path":name,"pin":p})
R.eq("complete author path count",len(fi["files"]),117)
R.eq("unique logical paths",len({x["path"] for x in fi["files"]}),117)
bindings=[]
for entry in fi["files"]:
 R.eq("author file locally present "+entry["path"],entry["git_blob"] in by_blob)
 local=by_blob[entry["git_blob"]]
 R.eq("author complete bytes "+entry["path"],local["pin"],three_fields(entry))
 bindings.append({"logical_path":entry["path"],"local_path":local["path"],"pin":local["pin"]})
R.eq("all source paths preserved",
 [three_fields(x) for x in fi["files"] if x["path"].startswith("source/")],
 [three_fields(x) for x in idx["files"]])
R.eq("source count",m["counts"]["source_files"],63)
R.eq("full declaration count",m["counts"]["declarations"],640)
R.eq("parts and groups",[m["counts"]["parts"],m["counts"]["groups"]],[258,36])
R.eq("phase steps and prints",[m["counts"]["phase_steps"],m["counts"]["axiom_prints"]],[12,319])
R.eq("namespace",m["namespace"],NS)
R.eq("source-only author status",m["status"],"SOURCE_COMPLETE_PENDING_INDEPENDENT_FINITE_REVIEW_AND_NATIVE")
R.eq("same source index",m["source_index"],pin((AUTHOR/"SOURCE_INDEX.json").read_bytes()))
R.eq("same generator",idx["generator"],m["generation"]["source"])
R.eq("same generation boundary",idx["generation_boundary"],m["generation"]["boundary"])
R.eq("same extraction",idx["extraction"],m["extraction"]["raw"])
R.eq("same extraction transport",idx["extraction_transport"],m["extraction"]["transport"])
for key in ["Lean_invocations","query_replays","transition_model_replays"]:R.eq("author no invocation "+key,m[key],0)
R.eq("initial negative count",m["initial_negative_count"],218)
R.eq("terminal-empty qualification",m["terminal_empty"],True)
R.eq("positive key retained",m["positive_not_excluded"]["key"],[105,11,16,8])
R.eq("positive initial physical prefix retained",m["positive_not_excluded"]["initial_prefix"],[12,10,7,8,11,16,8])
R.eq("positive final partial prefix retained",m["positive_not_excluded"]["final_prefix"],[5,18,9,7])
transport=R.json(AUTHOR/"NEGATIVE_CLOSURE_GZIP_TRANSPORT.json",m["extraction"]["transport"])
out=R.finish("PACKET_COMPARISON.json",{
 "author_files":bindings,"preserved_author_paths":117,
 "qualification":"All117 original author files are full-byte verified. The already verified local raw extraction is used; no object transport or original endpoint is acquired. Existing source/data peer histories stay intact.",
 "extraction_transport_fields":list(transport),
})
print(json.dumps(out,indent=2))
