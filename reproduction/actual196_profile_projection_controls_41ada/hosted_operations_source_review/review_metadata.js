function checkControlPacketMetadata(d,H){
 let checks=0;const need=(x,m)=>{checks++;if(!x)throw Error(m)},canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const rows=d.tree.tree.filter(r=>r.type==="blob"),by=Object.fromEntries(rows.map(r=>[r.path,r]));
 need(rows.length===55&&d.manifest.files.length===54,"55 published files");
 for(const r of d.manifest.files){const t=by[r.path];need(t&&t.sha===r.git_blob&&t.size===r.bytes,"manifest "+r.path);if(d.raw[r.path]!==undefined)need(eq(H(d.raw[r.path]),{sha256:r.sha256,bytes:r.bytes}),"raw "+r.path)}
 const old=d.old.tree.filter(r=>r.type==="blob");need(old.length===31,"31 original controls");
 for(const r of old){const t=by["payload/"+r.path];need(t&&t.sha===r.sha&&t.size===r.size,"unchanged "+r.path)}
 need(d.payload.files.length===41,"41 inert payloads");for(const r of d.payload.files){const t=by[r.path];need(t&&t.sha===r.git_blob&&t.size===r.bytes,"payload "+r.path)}
 need(eq(rows.filter(r=>r.path.startsWith("payload/")||r.path.startsWith("accepted_controls/cutoff_init/")).map(r=>r.path).sort(),d.payload.files.map(r=>r.path).sort()),"complete payload coverage");
 for(const [k,p]of [["runner","run_controls.py"],["publisher","publish_result.py"],["workflow","workflow_draft.yml"],["hosted_plan","hosted_plan.json"]])need(eq(H(d.raw[p]),d.request[k]),"request "+k);
 for(const k of ["runner","publisher","workflow","payload_manifest"]){const r=d.plan[k];need(eq(H(d.raw[r.path]),{sha256:r.sha256,bytes:r.bytes}),"plan "+k)}
 need(d.plan.execution_enabled===false&&d.plan.status==="SOURCE_ONLY_UNBOUND_ROUTE_ACTUAL_ACCEPTANCE","disabled source packet");
 for(const k of ["primary_sha256","primary_git_blob","primary_bytes","object_sha256","object_bytes","compile_receipt_sha256","official_receipt_sha256","invocation_receipt_sha256"])need(d.plan.actual_binding.groups.rc[k]===null,"typed pending "+k);
 need(d.plan.actual_binding.sha256===null&&d.plan.actual_binding_review.sha256===null&&d.plan.independent_operations_review.present===false,"no fabricated review");
 const a=d.raw["history/run_controls.initial_hash_literal.py.txt"],b=d.raw["run_controls.py"],oldLine=a.split("\n").filter(s=>s.startsWith("SOURCE_REVIEW_SHA = ")),newLine=b.split("\n").filter(s=>s.startsWith("SOURCE_REVIEW_SHA = "));
 need(oldLine.length===1&&newLine.length===1&&a.replace(oldLine[0],newLine[0])===b,"exact one-literal repair inverse");
 need(newLine[0]===`SOURCE_REVIEW_SHA = "${H(d.raw["payload/independent_review.json"]).sha256}"`,"genuine source review");
 need(b.split("subprocess.Popen(").length-1===1&&b.indexOf("proofs = accepted_proof_readback")<b.indexOf("child = subprocess.Popen"),"one child after proof checks");
 return {status:"PASS_SOURCE_METADATA_CHECKS",checks,files:55,retained_control_sources:31,retained_unit_files:8,raw_texts_checked:Object.keys(d.raw).length,Python_AST_parse:false,target_code_executed:false,control_invocations:0,proof_calls:0,final_binding_and_populated_reviews_required:true};
}
