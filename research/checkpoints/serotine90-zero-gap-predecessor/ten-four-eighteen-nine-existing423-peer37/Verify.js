"use strict";

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}



function review(input){
 const checks=[];const ok=(name,pass,detail=null)=>{if(!pass)throw Error("FAIL "+name);checks.push({name,status:"PASS",detail});};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),count=(s,t)=>s.split(t).length-1;
 const get=k=>input.records[k].source;
 for(const [key,row]of Object.entries(input.records))if(gitBlob(row.source)!==row.git_blob)throw Error("identity "+key);
 ok("all supplied source and receipt records exact",true,{count:Object.keys(input.records).length});
 const before=get("original"),after=get("selected"),inv=JSON.parse(get("inverse")),api=JSON.parse(get("api")),oldApi=JSON.parse(get("old_api"));
 const types=JSON.parse(get("types")),oldTypes=JSON.parse(get("old_types")),delta=JSON.parse(get("metadata_delta")),compat=JSON.parse(get("compatibility"));
 const report=JSON.parse(get("report")),dependencies=JSON.parse(get("dependencies")),binding=JSON.parse(get("binding")),trace=JSON.parse(get("trace")),current=JSON.parse(get("current235_report"));
 ok("exact original and selected source bodies",inv.before.text===before&&inv.after.text===after&&inv.before.git_blob===input.records.original.git_blob&&inv.after.git_blob===input.records.selected.git_blob);
 ok("exact three substitution spans",inv.spans.length===3&&inv.source_edits===3&&inv.mathematical_body_changes===1);
 let reconstructed=before;
 for(const span of inv.spans){if(count(reconstructed,span.before)!==1)throw Error("unique old span");reconstructed=reconstructed.replace(span.before,span.after);}
 ok("whole source forward",reconstructed===after);
 for(const span of [...inv.spans].reverse()){if(count(reconstructed,span.after)!==1)throw Error("unique new span");reconstructed=reconstructed.replace(span.after,span.before);}
 ok("whole source inverse",reconstructed===before);
 const start=before.indexOf("theorem actual196_ten_four_eighteen_nine_age_at_least_twenty_six");
 const newStart=after.indexOf("theorem actual196_ten_four_eighteen_nine_age_at_least_twenty_six");
 ok("all mathematical body bytes except one exact theorem call unchanged",before.slice(start).replace(inv.spans[2].before,inv.spans[2].after)===after.slice(newStart));
 ok("nine caller inputs and complete result unchanged",eq(types.endpoints,oldTypes.endpoints)&&types.endpoints.length===1&&types.endpoints[0].explicit_argument_count===9&&eq(types.endpoints[0].argument_order,["k","d","L","hd","hL","h0","h1","h2","h3"]));
 ok("type metadata changes only source identity",eq(types,{...oldTypes,source_git_blob:input.records.selected.git_blob}));
 ok("retained canonical definition unchanged and nonempty",types.retained_complete_canonical_definition.length>0&&count(input.closure_sources["P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn"].source,types.retained_complete_canonical_definition)===1&&types.retained_complete_canonical_definition===oldTypes.retained_complete_canonical_definition&&api.retained_complete_canonical_definition===oldApi.retained_complete_canonical_definition);
 const header=types.endpoints[0].full_public_type,example=header.replace(/^theorem\s+\S+/,"example");
 ok("source and imported full declaration boundaries exact",count(after,header+" := by")===1&&count(get("audit"),example+" := by")===1&&api.full_imported_audit_git_blob===input.records.audit.git_blob);
 ok("unchanged source options and one axiom print",eq(after.split("\n").filter(s=>s.startsWith("set_option ")),before.split("\n").filter(s=>s.startsWith("set_option ")))&&eq(after.split("\n").filter(s=>s.startsWith("#print axioms ")),before.split("\n").filter(s=>s.startsWith("#print axioms "))));
 ok("new existing theorem full type has no age premise",get("supplier").includes("theorem orbit196_mod3_nonzero (k : Nat) : orbit 196 k % 3 ≠ 0 :=\n  orbit_mod3_nonzero 196 k (by decide)")&&api.exact_public_supplier_headers.existing_mod3==="theorem orbit196_mod3_nonzero (k : Nat) : orbit 196 k % 3 ≠ 0");
 ok("same actual older number closes same contradiction",after.includes("exact Agent423.TemporalResidues.orbit196_mod3_nonzero (k - 4) h3zero")&&after.includes("have h3zero : orbit 196 (k - 4) % 3 = 0 :="));
 ok("same canonical history returned",after.includes("have hRetained := hOld")&&after.includes("exact ⟨hRetained, hk26, hL15⟩")&&eq(api.proof_binding.retained_witnesses,oldApi.proof_binding.retained_witnesses)&&eq(api.proof_binding.retained_facts,oldApi.proof_binding.retained_facts));
 ok("modulo3 supplier sole import remains Foundation",eq(get("supplier").split("\n").filter(s=>s.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
 ok("metadata delta preserves complete old and new APIs",eq(delta.full_old_api,oldApi)&&eq(delta.full_new_api,api)&&delta.old_api===input.records.old_api.git_blob&&delta.new_api===input.records.api.git_blob);
 ok("metadata delta preserves complete old and new types",eq(delta.full_old_types,oldTypes)&&eq(delta.full_new_types,types)&&delta.old_types===input.records.old_types.git_blob&&delta.new_types===input.records.types.git_blob);
 ok("unchanged audit and frozen annex explicit",delta.unchanged_audit===input.records.audit.git_blob&&delta.frozen_nine_mutations===0&&delta.frozen_nine_index==="20d4e1f58b8c74b5feab5a76947c2d11c93065ab");
 ok("first three direct supplier metadata records unchanged",eq(api.dependencies.slice(0,3),oldApi.dependencies.slice(0,3)));
 ok("all unaffected API assertions unchanged",["status","module","endpoints","unchanged_caller_header","retained_complete_canonical_definition","source_prints","scope","native_status"].every(k=>eq(api[k],oldApi[k])));
 const graph=new Map(api.closure.nodes.map(r=>[r.module,r]));let visited=new Set();
 function visit(m){if(visited.has(m))return;const row=graph.get(m);if(!row)throw Error("missing graph node "+m);visited.add(m);for(const dep of row.direct_p196_imports)visit(dep);}
 visit(api.module);
 ok("exact complete nineteen-node closure",graph.size===19&&visited.size===19&&api.closure.node_count===19);
 for(const row of graph.values()){const record=input.closure_sources[row.module];if(!record||gitBlob(record.source)!==row.source_git_blob||utf8(record.source).length!==row.utf8_bytes)throw Error("closure identity "+row.module);const imports=record.source.split("\n").filter(s=>s.startsWith("import P196.")).map(s=>s.slice(7).trim());if(!eq(imports,row.direct_p196_imports))throw Error("closure imports "+row.module);}
 ok("all nineteen literal source imports and bytes match",true);
 ok("315 removed and423 enters exact Foundation-only position",!graph.has("P196.Agent315Orbit196Residues.Orbit196Mod3")&&graph.get("P196.Agent119EightFamilies.TemporalResidues").source_git_blob===input.records.supplier.git_blob);
 ok("separate reviewed d9 substitution explicit",graph.get("P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn").source_git_blob==="d9d1b930c997cff1b16d0fdfd2bed1e2713266f6"&&api.closure.explicit_source_delta.review==="98569e9f175196f0e3b82da0774d24a45c002d23");

 const supplierModule="P196.Agent119EightFamilies.TemporalResidues",foundation="P196.Foundations.LychrelDigitSums",key="757242e3702cd4152bc94137219aae1f63bc56a550170df64ee968ea2ff1be5d";
 ok("saved original report passed all recorded phases",report.status==="passed"&&eq(report.errors,[])&&["rules","build","kernel_replay","axioms"].every(p=>report.phases[p].status==="passed"));
 ok("original module key matches exact dependency receipt",report.phases.kernel_replay.accepted_module_keys[supplierModule]===key&&dependencies.records[supplierModule].key===key&&compat.accepted_module_key===key);
 ok("original replay completion is original evidence only",report.phases.kernel_replay.incomplete_count===0&&report.phases.kernel_replay.requested_replay_count===5&&report.phases.kernel_replay.module_count===5&&report.phases.kernel_replay.errors.length===0);
 ok("source hashes agree across original report and dependency records",report.source_modules_sha256[supplierModule]===compat.source.sha256&&dependencies.records[supplierModule].source_sha256===compat.source.sha256&&compat.source.computed_git_blob===input.records.supplier.git_blob);
 ok("same original and current compiler and toolchain",report.compiler_version===current.compiler_version&&report.toolchain===current.toolchain&&report.toolchain==="leanprover/lean4:v4.19.0");
 ok("same Foundation source identity and source hash",graph.get(foundation).source_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&report.source_modules_sha256[foundation]===current.source_modules_sha256[foundation]&&dependencies.records[foundation].source_sha256===current.source_modules_sha256[foundation]);
 ok("Foundation seven-product record and accepted key preserved",eq(compat.foundation,dependencies.records[foundation])&&compat.foundation.key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 const products=compat.complete_original_products, hashes={...dependencies.records[supplierModule].products,...dependencies.records[supplierModule].ir_products};
 ok("all seven supplier product metadata hashes agree",products.length===7&&new Set(products.map(r=>r.name)).size===7&&products.every(r=>{const suffix=r.name.split("/TemporalResidues")[1];return r.complete===true&&r.crc_pass===true&&hashes[suffix]===r.raw_identity.sha256;}));
 ok("exact original source theorem axiom evidence",trace.log.some(r=>r.level==="info"&&r.message.includes("'Agent423.TemporalResidues.orbit196_mod3_nonzero' depends on axioms: [propext, Quot.sound]"))&&!trace.log.some(r=>r.level==="error"));
 ok("original source and run binding are coherent",binding.source_commit===report.source_commit&&compat.original_source===report.source_commit&&binding.run_id===compat.original_run&&binding.job_id===compat.original_job&&binding.verification_report_sha256===binding.original_archive_members["_temp/r74-gate/verification.json"].sha256);
 ok("existing supplier acceptance scope not overstated",eq(Object.keys(report.endpoint_audits),["Incoming1000PredecessorControls"])&&compat.limitations.some(x=>x.includes("no new full imported audit"))&&compat.new_replays===0&&compat.new_native_invocations===0);
 ok("current runtime supplier admission stays unresolved",inv.runtime_admission===null&&api.mod3_selection.current_runtime_admission===null&&api.closure.current_runtime_admission===null&&api.dependencies[3].current_runtime_admission===null);
 ok("new consumer native status remains pending",api.native_status==="PENDING"&&types.status==="SOURCE_ONLY_NATIVE_PENDING"&&api.scope.native===0&&api.scope.provider===0&&api.scope.refs===0);
 return {schema:"p196-existing423-supplier-substitution-cg-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,source_edits:3,mathematical_call_edits:1,public_inputs:9,closure_nodes:19,selected_source:input.records.selected.git_blob,selected_api:input.records.api.git_blob,audit:input.records.audit.git_blob,old_supplier_source:"90e2cb4a18aa087866b0a8d9447a18132c1a53e7",selected_supplier_source:input.records.supplier.git_blob,limitations:["No original binary archive or product was acquired or independently decoded by this reviewer.","The accepted supplier provenance is checked against saved original report, source, trace, dependency and compatibility records.","No Lean/native proof or runtime admission was executed; the new full9 consumer remains pending.","Existing frozen6/frozen9 source inventories remain unchanged."]};
}
return review(input);
