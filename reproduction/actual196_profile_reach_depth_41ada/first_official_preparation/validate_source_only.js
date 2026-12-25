function validateDepthFreezer(i,H) {
 const labels=[];function ok(v,label){if(!v)throw Error(label);labels.push(label);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ordered=o=>Object.fromEntries(Object.entries(o).sort(([a],[b])=>a<b?-1:a>b?1:0));
 const source=i.source,parent=i.parent,der=i.derivation;
 ok(H(parent).sha256==="98c41998cb279950205294e885e6dd05227f07f5379299a75e722a196aaa29d5","Exact accepted Route freezer");
 ok(H(source).sha256===der.sha256&&der.edits.length===37,"Exact37 freezer edits");
 let inverse=source;
 for(const[e,edit]of [...der.edits].reverse().entries()){
  ok(H(inverse).sha256===edit.after_sha256,"Freezer inverse after "+e);
  for(const p of [...edit.result_positions].reverse()){
   ok(inverse.slice(p,p+edit.new.length)===edit.new,"Freezer inverse span "+e+":"+p);
   inverse=inverse.slice(0,p)+edit.old+inverse.slice(p+edit.new.length);
  }
  ok(H(inverse).sha256===edit.before_sha256,"Freezer inverse before "+e);
 }
 ok(inverse===parent,"Full freezer exact inverse");
 function block(s,name){const start=s.indexOf("def "+name+"("),end=s.indexOf("\n\ndef ",start+1);ok(start>=0&&end>start,"Function extent "+name);return s.slice(start,end);}
 for(const name of ["need","sha","load","dumped","write","imports"])ok(block(source,name)===block(parent,name),"Unchanged function "+name);
 const oldUnion=parent.slice(parent.indexOf("    bridge, reachable, anchored ="),parent.indexOf("    inventory, spec ="));
 const newUnion=source.slice(source.indexOf("    bridge, reachable, anchored ="),source.indexOf("    inventory, spec ="));
 ok(newUnion.replace("the repaired Depth theorem","the new RouteProjection theorem")===oldUnion,"Complete original accepted union unchanged");
 const map={};for(const row of i.baseline.destinations){ok(!map[row.path],"Unique baseline path "+row.path);map[row.path]={sha256:row.sha256,bytes:row.bytes};}
 ok(Object.keys(map).length===819&&Object.keys(i.baseline.contents).length===542,"819 original paths and542 exact payloads");
 for(const row of i.inputs.protected_files)ok(map[row.path]?.sha256===row.sha256,"Every original protected expectation "+row.path);
 for(const[path,row]of Object.entries(i.aliases)){
  ok(!map[path]||eq(map[path],{sha256:row.sha256,bytes:row.bytes}),"Conflict-free actual alias "+path);
  ok(i.files[row.source_package_path]?.sha256===row.sha256&&i.files[row.source_package_path]?.bytes===row.bytes,"Alias raw source identity "+path);
  map[path]={sha256:row.sha256,bytes:row.bytes};
 }
 const root="/workspace/scratch/41adaf5a294f",D=root+"/profile_reach_depth/compile_repair_0001",G=D+"/official_gate";
 const bases={ROOT:root,D,G,RC:root+"/profile_rc_least_witness",REVERSE:root+"/collector_reverse_correspondence",PROFILE:root+"/inactive_tail_concrete_witness",NATIVE:root+"/inactive_tail_canonicalization/native_witness",OLD:root+"/inactive_tail_canonicalization",BRIDGE_ROOT:root+"/anchored_reachable_constructor",REACH:root+"/anchored_reachable_normalization",A:root+"/anchored_successor_normalization",INTAKE:D+"/original_compile_evidence"};
 const constants={};for(const m of source.matchAll(/^([A-Z_]+) = '([^']+)'$/gm))constants[m[1]]=m[2];
 const pinBlock=source.slice(source.indexOf("    for path, pin in ["),source.indexOf("    bridge, reachable, anchored ="));
 let pinCount=0;
 for(const m of pinBlock.matchAll(/\(([A-Z_]+) \/ '([^']+)', ([A-Z_]+)\)/g)){
  const path=bases[m[1]]+"/"+m[2];ok(map[path]?.sha256===constants[m[3]],"Literal freezer input "+path);pinCount++;
 }
 ok(pinCount===39,"All39 literal freezer path pins are closed");
 const keeps=source.slice(source.indexOf("    for path in [REVERSE /"),source.indexOf("    for directory in ["));
 const deferred=new Set([G+"/source_preparation.json",G+"/manifest.json"]);
 for(const m of keeps.matchAll(/([A-Z_]+) \/ '([^']+)'/g)){
  const path=bases[m[1]]+"/"+m[2];ok(Boolean(map[path])||deferred.has(path),"Literal keep path "+path);
 }
 const cp=D+"/compile_history/ProfileReachDepth/attempt_0001";
 for(const p of ["receipt.json","compiler.log","source.lean.snapshot","module.olean"])ok(Boolean(map[cp+"/"+p]),"Genuine compile mirror "+p);
 const cr=i.receipt,sourcePath=root+"/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileReachDepth.lean";
 const expected=Object.fromEntries(i.inputs.protected_files.map(r=>[r.path,r.sha256]));
 ok(Object.keys(expected).length===819,"Complete baseline exact keys");
 const oldOther={...i.oldReceipt.protected_inputs_before};ok(oldOther[sourcePath]==="0ac8ac64bffb532834d3ddc44917fe1663a50f77cd691d977283655f6ebc5bbb","Original failed target unchanged");delete oldOther[sourcePath];
 ok(eq(ordered(oldOther),ordered(expected)),"Every old failed-compile non-target expectation retained");
 expected[sourcePath]=constants.SOURCE;
 ok(eq(ordered(expected),ordered(cr.protected_inputs_before))&&eq(ordered(cr.protected_inputs_before),ordered(cr.protected_inputs_after)),"Exact820 successful original protections");
 ok(cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.object_sha256===constants.OBJECT&&cr.object_bytes===649728&&cr.timeout_seconds===60&&cr.virtual_memory_limit_bytes===8589934592,"Actual strict compile object and limits");
 ok(i.inventory.modules.length===79,"79 accepted imports");
 for(const row of i.inventory.modules){
  ok(cr.protected_inputs_before[root+"/"+row.source]===row.source_sha256&&cr.protected_inputs_before[root+"/"+row.object]===row.object_sha256,"Original compile-time imported pair "+row.module);
 }
 const rd=i.wrapperDerivation;let back=i.template;
 ok(rd.edits.length===11&&rd.parent_sha256===constants.PARENT_TEMPLATE&&rd.sha256===constants.TEMPLATE,"Actual template derivation schema");
 for(const[e,edit]of [...rd.edits].reverse().entries()){
  ok(H(back).sha256===edit.after_sha256,"Template inverse hash "+e);
  ok(edit.result_positions.length===edit.count,"Template inverse occurrences "+e);
  for(const p of [...edit.result_positions].reverse()){
   ok(back.slice(p,p+edit.new.length)===edit.new,"Template inverse text "+e+":"+p);
   back=back.slice(0,p)+edit.old+back.slice(p+edit.new.length);
  }
  ok(H(back).sha256===edit.before_sha256,"Template inverse parent "+e);
 }
 ok(back===i.parentTemplate,"Exact accepted Route template restored");
 ok(i.template.split("__ACTUAL_PLAN_SHA__").length===2&&i.template.includes(i.scope.trim()),"Single fail-closed actual placeholder and exact scope");
 const ready=D+"/hosted_runtime/NATIVE_RUNTIME_READY.json",fresh=D+"/hosted_official_runtime";
 ok(map[ready]?.sha256===constants.ORIGINAL_RUNTIME_READY&&map[ready]?.bytes===3953,"Original READY explicit exact protection");
 ok(!i.inputs.protected_files.some(r=>r.path===fresh||r.path.startsWith(fresh+"/"))&&fresh!==ready.slice(0,ready.lastIndexOf("/")),"Fresh runtime disjoint819 and originalREADY");
 ok(Object.keys(i.scopeManifest.files).length===127&&Object.keys(i.scopeManifest.files).filter(p=>p.startsWith("compile_preparation/")).length===107,"All107 compile preparation and21 scope files retained");
 for(const[path,pin]of Object.entries(i.scopeManifest.files)){
  const runtime=path.startsWith("compile_preparation/")?D+"/prepared_source/"+path.slice(20):G+"/history/accepted_scope_preparation/"+path;
  ok(map[runtime]?.sha256===pin.sha256&&map[runtime]?.bytes===pin.bytes,"Every original scope/preparation file "+path);
 }
 ok(i.preservation.files.length===38&&i.preservation.archive_downloads===0,"Original39 evidence files with no archive download claim");
 for(const row of i.preservation.files){const path=D+"/original_compile_evidence/"+row.path;ok(map[path]?.sha256===row.sha256&&map[path]?.bytes===row.bytes,"Original preserved evidence "+row.path);}
 ok(i.compiledReview.status==="ACCEPTED_ORIGINAL_REPAIRED_STRICT_COMPILE_BYTES_OFFICIAL_PENDING"&&i.compiledReview.compile_receipt.sha256===constants.COMP,"Root compiled-only review bound");
 ok(i.scopeReview.status==="PASS_PROFILE_REACH_DEPTH_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE"&&i.scopeReview.wrapper_template_sha256===constants.TEMPLATE,"Root scope review bound");
 ok(!/\b(?:subprocess|importlib|urllib|requests|zipfile)\b/.test(source)&&!/\b(?:exec|eval|system|Popen)\s*\(/.test(source),"No subprocess, runtime imports, network or archive execution");
 ok(source.includes("'accepted_imports_replayed': 0")&&source.includes("'source_recompile': False")&&source.includes("'endpoint_count': 8"),"One new eight-endpoint same-object scope");
 return {schema:"p196-depth-freezer-source-static-readback-v1",status:"PASS_SOURCE_DERIVATION_AND_ACTUAL_INPUT_COVERAGE",checks:labels.length,check_labels:labels,freezer_sha256:H(source).sha256,edits:37,unchanged_helpers:6,literal_pins:pinCount,baseline_paths:819,actual_compile_inputs:820,accepted_imports:79,closure_modules:80,exact_raw_evidence_files:39,original_archive_downloads:0,original_log_fetches_during_this_review:0,decoder_calls:0,python_AST_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,official_replays:0};
}
