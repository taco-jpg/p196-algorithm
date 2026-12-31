
const H=new Function(I.hash_helper)(),rows=[],check=(id,ok)=>rows.push({id,status:ok?"PASS":"FAIL"});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const k of ["original_source","selected_source","repair","old_plan","selected_plan","full","imported"])check("identity."+k,equal(H.pin(I[k].body),I[k].pin));
const old=I.original_source.body,now=I.selected_source.body,R=JSON.parse(I.repair.body),P=JSON.parse(I.selected_plan.body),O=JSON.parse(I.old_plan.body);
check("exact_original",I.original_source.pin.git_blob==="d7906c60f590e3eb9247b76359cfa139627065ed");
check("exact_selected",I.selected_source.pin.git_blob==="f894740007f227d4f45507d8b9ca9620a8dc8d90");
check("three_observed_lines",equal(R.edits.map(e=>e.original_line),[271,357,437]));
let lines=old.split("\n");
for(const e of R.edits){check("exact_original_line."+e.original_line,lines[e.original_line-1]===e.before);lines[e.original_line-1]=e.after;}
check("exact_forward",lines.join("\n")===now);
let inverse=now;
for(const [a,b] of [...new Map(R.edits.map(e=>[e.after,e.before]))])inverse=inverse.split(a).join(b);
check("exact_inverse",inverse===old);
const headers=s=>Array.from(s.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm),m=>m[1]+m[2]);
check("all_public_headers_literal",equal(headers(old),headers(now)));
check("imports_literal",equal(old.match(/^import .+$/gm),now.match(/^import .+$/gm)));
check("three_explicit_q_normalizations",(now.match(/change nextWidth q K=n at next/g)||[]).length===3);
check("full_audit_literal",I.full.pin.git_blob==="f21d5392eb9041492383341c9abfed14c792c039");
check("imported_audit_literal",I.imported.pin.git_blob==="239296db3951b3adbe01440302dfe2b40331337f");
check("all124_provider_rows_literal",equal(P.providers,O.providers)&&Object.keys(P.providers).length===124);
check("graph_and_order_literal",equal(P.graph,O.graph)&&equal(P.topological_order,O.topological_order)&&P.node_count===125&&P.project_import_edges===193);
check("target_only_source_changed",equal({...P.targets[0],source:O.targets[0].source},O.targets[0])&&equal(P.targets[0].source,I.selected_source.pin));
check("no_pending_provider_added",equal(P.pending_providers,O.pending_providers)&&P.pending_provider_count===0);
check("fresh_unentered_qualification",R.status==="FRESH_SOURCE_ONLY_UNCOMPILED"&&R.original_source_consumed===true&&R.original_reentry_allowed===false&&P.source_successor.distinct_successor_peer==="PENDING");
check("honest_failure_custody",I.failure_readback_history.status==="ORIGINAL_EVIDENCE_FETCH_ATTEMPTS_REJECTED_NO_FULL_READBACK"&&R.original_observed_failure.custody.includes("pending"));
return {schema:"p196.retained169.d790-q-normalization-author-checks.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"FAIL",passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status==="FAIL").length,rows,qualification:"Actual V8 source/identity checks only, no native compilation or independent peer credit."};
