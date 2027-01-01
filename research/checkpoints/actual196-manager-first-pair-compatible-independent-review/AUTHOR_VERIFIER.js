function verify(files, H) {
 const rows=[];
 const check=(name,ok,detail)=>{rows.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});};
 const read=n=>{if(typeof files[n]!=="string")throw Error("missing file "+n);return files[n];};
 const json=n=>JSON.parse(read(n));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const r=read("HOSTED_RUNNER.py"), old=read("references/ORIGINAL_SOURCE_SEVEN_RUNNER.py");
 const m=read("DATA_MATERIALIZER.py"), om=read("references/ORIGINAL_DATA_MATERIALIZER.py");
 const w=read("workflow/PROPOSED_WORKFLOW.yml.txt"), ow=read("references/ORIGINAL_SOURCE_SEVEN_WORKFLOW.yml.txt");
 const d=json("CONTROLLER_DELTA.json"),a=json("templates/ACTIVATION.template.json"),ts=json("TARGETS.json").targets;
 const cl=json("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),cu=json("ACCEPTED_PROVIDER_IDENTITIES_200.json");
 const orig=json("ORIGINAL_PROVIDER_AUTHORITY.json").records;
 const resources=json("transport/O7_ACQ_RESOURCES.json").resources;
 const containers=json("transport/O7_ACQ_CONTAINERS.json").containers;
 const outputs=json("transport/O7_ACQ_RECIPES.json").outputs;
 const inline=json("transport/O7_ACQ_INLINE_SOURCES.json").records;
 const R=new Map(resources.map(x=>[x.resource_id,x])), C=new Map(containers.map(x=>[x.container_id,x])), I=new Map(inline.map(x=>[x.inline_id,x]));
 function undo(s,changes){for(const x of [...changes].reverse()){const count=s.split(x.after).length-1;if(count!==(x.count??1))throw Error("inverse delta multiplicity "+x.label);s=s.split(x.after).join(x.before);}return s;}
 check("runner reversible exact original",undo(r,d.runner_frames)===old);
 check("materializer reversible exact original",undo(m,d.materializer_frames)===om);
 check("workflow reversible exact original",undo(w,d.workflow_frames)===ow);
 function body(s,name,indent=""){const lines=s.split("\n");const i=lines.findIndex(x=>x.startsWith(indent+"def "+name+"("));if(i<0)throw Error("missing function "+name);let j=i+1;while(j<lines.length){const x=lines[j];if(x.trim()&&x.match(/^\s*/)[0].length<=indent.length&&!x.startsWith("#"))break;j++;}return lines.slice(i,j).join("\n");}
 const runnerFunctions=["module_path","parse_queries","bind_raw","bind_file","fingerprint","safe_member","git_blob_sha1"];
 for(const n of runnerFunctions)check("literal original runner "+n,body(r,n)===body(old,n));
 for(const n of ["native_environment","stage","execute","download","fetch_source","stop_group","save","remaining","check_authorization_deadline"])check("literal original Run."+n,body(r,n,"    ")===body(old,n,"    "));
 for(const n of ["identity","check","unique_json","write_new","json_bytes","budget","hard_deadline","safe_path","pin_shape","regular_read","event","write_exact","json_access","resource_id","ordered_parts","open_response","response_bytes","capture_http_failure","read_resource","assemble_parts","exact_inflate","decode_object","historical_object","install_output","container_bytes","materialize_other","write_result"])check("literal original data codec "+n,body(m,n)===body(om,n));
 check("unchanged ec5 full identity",pinEq(H(read("references/ORIGINAL_EC5.py")),d.original_ec5_unmodified));
 check("unchanged resource limits",eq(a.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&a.runner_budget_seconds===750);
 check("original cumulative deadline",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 check("inactive template",a.enabled===false&&a.current_control_review_pin===null&&a.approved_preparation_commit===null&&a.owner_authorization.issued_at_ms===null);
 check("no live workflow path in packet",!Object.keys(files).some(n=>n.startsWith(".github/")||n.startsWith("activations/")));
 check("fresh two-source authorization",r.includes('len(files) == 3')&&r.includes('len(set(claim_paths)) == 2')&&r.includes('claim["bootstrap_failure_refunds_attempt"] is False')&&r.includes('len(history) == 1'));
 check("no consumed dispatch reuse",r.includes('["manager_consumed_dispatch_reused"] is False')&&r.includes('["original_source_seven_dispatch_reused"] is False'));
 check("source execution only two targets",ts.length===2&&a.maximum_new_targets===2&&eq(ts.map(x=>x.module),a.target_order));
 check("exact projected counts",resources.length===62&&containers.length===14&&outputs.length===400&&inline.length===29&&cu.providers.length===200&&cl.objects.length===200);
 check("raw111345854",outputs.reduce((n,x)=>n+x.expected.bytes,0)===111345854);
 check("payload53189752",resources.reduce((n,x)=>n+x.identity.bytes,0)===53189752);
 check("body66276441",resources.reduce((n,x)=>n+x.limits.http_response_limit_bytes,0)===66276441);
 check("metadata65537 retained",m.includes("ARTIFACT_METADATA_READ_BOUND = 65537")&&m.includes("TOTAL_HTTP_BODY_READ_BOUND = 66341978"));
 const kinds={}; const seen=new Set();
 for(const row of outputs){
  const id=row.module+"."+row.side,recipe=row.recipe,p=row.expected;
  check("exact role "+id,!seen.has(id)&&/^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(row.module)&&row.compile===0&&row.replay===0&&pinEq(recipe.expected,p));
  seen.add(id);kinds[recipe.kind]=(kinds[recipe.kind]||0)+1;
  const original=orig.find(x=>x.module===row.module);
  check("literal accepted bytes "+id,original&&pinEq(p,original[row.side]));
  if(recipe.kind==="INLINE_UTF8")check("literal inline "+id,I.has(recipe.inline_id)&&pinEq(H(I.get(recipe.inline_id).text),p));
  else if(recipe.kind==="EXACT_ZIP_MEMBER"||recipe.kind==="EXACT_TAR_GZIP_MEMBER"){
   const con=C.get(recipe.container),matches=con?.selected_members.filter(x=>x.member===recipe.member)||[];
   check("original archive member "+id,matches.length===1&&pinEq(matches[0].expected,p)&&matches[0].output===id);
  }else if(recipe.resource)check("original resource "+id,R.has(recipe.resource));
  else check("original ordered parts "+id,Array.isArray(recipe.parts)&&recipe.parts.length>0&&recipe.parts.every((x,i)=>x.order===i+1&&R.has(x.resource)));
 }
 const expectedKinds={INLINE_UTF8:29,CONCAT_BASE64_GZIP:12,EXACT_ZIP_MEMBER:336,EXACT_TAR_GZIP_MEMBER:5,RAW_UTF8:14,CONCAT_RAW_BASE64:3,RAW_BYTES:1};
 check("all seven original codecs",Object.keys(kinds).length===7&&Object.entries(expectedKinds).every(([k,v])=>kinds[k]===v));
 for(const x of resources)check("resource bound "+x.resource_id,x.resource_id==="sha256:"+x.identity.sha256+":"+x.identity.bytes&&x.limits.http_response_limit_bytes===(x.primary_request.kind==="git_blob"?2*x.identity.bytes+4096:x.identity.bytes+1));
 for(const x of containers)check("container identity "+x.container_id,x.container_id==="container:"+x.identity.sha256&&x.selected_members.every(v=>outputs.some(o=>o.recipe.container===x.container_id&&o.recipe.member===v.member&&pinEq(o.expected,v.expected))));
 check("341 original archive members",containers.reduce((n,c)=>n+c.selected_members.length,0)===341);
 for(const x of cu.providers){
  const original=orig.find(y=>y.module===x.module), cr=cl.objects.find(y=>y.module===x.module);
  check("provider original triple "+x.module,original&&pinEq(x.source,original.source)&&pinEq(x.object,original.object)&&eq(x.imports,original.imports)&&eq(x.original_authority,original.authority));
  check("provider closed manifest "+x.module,cr&&cr.bytes===x.object.bytes&&cr.sha256===x.object.sha256&&cr.git_blob_sha1===x.object.git_blob&&eq(cr.imports,x.imports)&&eq(cr.admission,x.original_authority));
 }
 const graph=new Map(cu.providers.map(x=>[x.module,x.imports])); for(const t of ts)graph.set(t.module,t.source_imports);
 const visited=new Set(),active=new Set();let cycle=false,holes=[];
 function visit(n){if(n==="Std")return;if(active.has(n)){cycle=true;return;}if(visited.has(n))return;if(!graph.has(n)){holes.push(n);return;}active.add(n);for(const dep of graph.get(n))visit(dep);active.delete(n);visited.add(n);}
 ts.forEach(t=>visit(t.module));
 check("exact reachable202 graph",!cycle&&!holes.length&&visited.size===202&&cu.providers.every(x=>visited.has(x.module)));
 check("source graph338 project edges", [...graph.values()].flat().filter(x=>graph.has(x)).length===338);
 check("source graph6 runtime edges", [...graph.values()].flat().filter(x=>!graph.has(x)).length===6);
 const originalFiles=["Adjacent","Interior"];
 for(let i=0;i<ts.length;i++){
  const t=ts[i],s=read(t.source_archive_path),au=read(t.audit_archive_path),ns=t.module.slice(5),source=H(s),audit=H(au);
  check("target source exact "+t.module,eq(t.source_pin,[source.bytes,source.sha256])&&t.source_git_sha1===source.git_blob);
  check("target audit exact "+t.module,eq(t.audit_pin,[audit.bytes,audit.sha256])&&t.audit_git_sha1===audit.git_blob);
  for(const[k,txt]of [["source",s],["audit",au]]){
   const commands=txt.split("\n").filter(x=>x.trimStart().startsWith("#"));
   const qs=commands.map(x=>{const m=x.match(/^\s*#(check|print axioms)\s+([A-Za-z0-9_.]+)\s*$/);if(!m)throw Error("query");return[m[1]==="check"?"check":"axioms",m[2].includes(".")?m[2]:ns+"."+m[2]];});
   check("ordered exact "+k+" queries "+t.module,eq(commands,t[k+"_commands"])&&eq(qs,t[k+"_queries"]));
   const names={};let ambiguous=false;for(const[,full]of qs){for(const alias of [full,full.split(".").pop()]){if(names[alias]&&names[alias]!==full)ambiguous=true;names[alias]=full;}}
   check("unambiguous original query parser "+k+" "+t.module,!ambiguous);
   const imports=[...txt.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
   check("literal "+k+" imports "+t.module,eq(imports,t[k+"_imports"])&&imports.every(x=>graph.has(x)||x==="Lean.PrivateName"));
  }
  check("complete literal declarations "+t.module,[...au.matchAll(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)].length===t.literal_declarations);
 }
 check("original source peer counts",ts[0].source_review_passed===265&&ts[1].source_review_passed===429);
 const peer=H(read("IMPORTED_AUDIT_REVIEW.json"));
 check("closed imported-audit708",peer.git_blob==="c05ff439b51a55ed7455e3bfa7c60f07acb50220"&&eq(a.imported_audit_review_pin,[peer.bytes,peer.sha256]));
 check("runtime PrivateName original",json("STANDARD_LIBRARY_PINS.json").files.some(x=>x.path==="lib/lean/Lean/PrivateName.olean"&&x.bytes===84280&&x.sha256==="01331d62033f1a153ccfce0e26b19eec216989653b9170e09690f3f30017cd9e"));
 check("all1471 runtime files retained",json("STANDARD_LIBRARY_PINS.json").files.length===1471);
 check("fresh workflow runner binding",w.split(H(r).sha256).length-1===2&&a.approved_runner_sha256===H(r).sha256&&a.approved_workflow_sha256===H(w).sha256);
 check("fresh workflow limits retained",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("timeout-minutes: 1"));
 check("source seven physical recovery",outputs.some(x=>x.module==="Actual196FirstHitElevenReturnSourceSevenCore"&&x.side==="object"&&x.expected.git_blob==="4b564a95dace57e92ea4863b3cfca3d07eebe5d3"&&x.recipe.kind==="RAW_BYTES"));
 return {schema:"p196-first-pair-compatible-proposal-static-control-v1",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,scope:"Static metadata, exact delta and retained-function checks only. No Python/Lean/native execution.",native:0,provider_compile:0,provider_replay:0,ref_updates:0};
}
module.exports={verify};