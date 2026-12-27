function verifyFourFifteenth(files, fp) {
  const checks = [], failures = [];
  function check(name, ok, detail) {
    const row = {name, pass: !!ok};
    if (detail !== undefined) row.detail = detail;
    checks.push(row); if (!ok) failures.push(row);
  }
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const json = p => JSON.parse(files[p]);
  function bound(name, text, binding) {
    check(name + ": present", typeof text === "string");
    if (typeof text !== "string") return;
    const actual=fp(text);
    for(const field of ["bytes","sha256","git_blob_sha1"])
      check(name + ": " + field, actual[field] === binding[field]);
  }
  const inputs=json("AUTHOR_DATA_INPUTS.json");
  for(const row of inputs.files) bound("input " + row.path,files[row.path],row);
  const con=json("SOURCE_CONTRACT.json"),scope=json("SOURCE_SCOPE.json");
  const source=files[con.source.file],audit=files[con.audit.file];
  bound("current source",source,con.source);bound("current full audit",audit,con.audit);
  check("P196 remains undecided",con.P196==="UNDECIDED");
  check("source remains uncompiled",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_acceptance===null&&scope.new_object===null);
  for(const [k,n] of Object.entries({accepted_inputs:51,pending_imports:2,new_modules:1,endpoints:1,total_nodes:54,project_edges:90,standard_edges:5,original_binders:17,original_premises:14,conclusion_implications:5}))
    check("scope " + k,scope[k]===n);
  for(const k of ["old_source_compilations","old_replays","project_native_processes","model_processes","original_provider_requests"])
    check("no execution " + k,scope[k]===0);
  const name=con.endpoint.split(".").at(-1);
  check("one public theorem",eq([...source.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]),[name]));
  check("public exact full type",source.includes("theorem "+name+con.full_public_type+" := by"));
  check("literal exact full audit",audit.includes("example"+con.full_literal_audit_type+" :=\n"));
  const oldsource=files["pending/Pruning/Source.lean.txt"],oldaudit=files["pending/Pruning/Audit.lean.txt"];
  const oldName="actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning";
  check("prior public type literal",oldsource.includes("theorem "+oldName+con.original_public_type+" := by"));
  check("prior full audit literal",oldaudit.includes("example"+con.original_literal_audit_type+" :=\n"));
  const marker="columnSum d L 9 = 17 →\n";
  function splitType(s) {const i=s.indexOf(marker);if(i<0)throw Error("Missing original implication marker");return [s.slice(0,i+marker.length),s.slice(i+marker.length)];}
  const [prefix,oldbody]=splitType(con.original_public_type),[newprefix,newbody]=splitType(con.full_public_type);
  check("original public telescope and all five implications",prefix===newprefix);
  const expectedBinders=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  check("all original 17 named binders",eq([...prefix.matchAll(/\((\w+) : /g)].map(x=>x[1]),expectedBinders));
  check("five original conclusion implications",(prefix.slice(prefix.indexOf(" :\n")+3).match(/→/g)||[]).length===5);
  check("whole prior public conclusion retained",newbody.startsWith("    (\n"+oldbody+"\n    ) ∧\n"));
  const [aprefix,abody]=splitType(con.original_literal_audit_type),[anewprefix,anewbody]=splitType(con.full_literal_audit_type);
  check("original literal telescope retained",aprefix===anewprefix&&aprefix===prefix);
  check("whole prior literal conclusion retained",anewbody.startsWith("    (\n"+abody+"\n    ) ∧\n"));
  const delta=json("PUBLIC_TYPE_DELTA.json");
  check("type delta before source exact",delta.source_type_before===con.original_public_type);
  check("type delta after source exact",delta.source_type_after===con.full_public_type);
  check("type delta before audit exact",delta.literal_type_before===con.original_literal_audit_type);
  check("type delta after audit exact",delta.literal_type_after===con.full_literal_audit_type);
  check("no new universal premises",delta.new_universal_hypotheses===0);
  check("new definition exact",source.includes(delta.full_definition));
  check("old conclusion supplied intact",source.includes("refine ⟨hOld, ?_⟩"));
  check("new branch hypotheses in conclusion",newbody.includes("columnSum d L 10 = 14 → columnSum d L 14 = 4 →"));
  check("same canonical history application",source.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("width is proved internally",source.includes("have hL17 : 17 ≤ L := actual_width_seventeen"));
  for(const [label,body] of [["source",source],["audit",audit]]) {
    check(label+" no forbidden proof escape",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(body));
    check(label+" no unsafe declaration",!/\bunsafe\b/.test(body));
  }
  const copies=json("COPIED_PRIVATE_SPANS.json");
  check("three exact private declarations",copies.exact_private_copies.length===3);
  for(const c of copies.exact_private_copies){
    bound("copied "+c.name,c.body,c);
    check("copy present in original "+c.name,oldsource.includes(c.body));
    check("copy present once in new source "+c.name,source.split(c.body).length-1===1);
  }
  const span=copies.exact_carry_span;
  bound("copied physical carry span",span.body,span);
  check("carry span in Fourth source",files["prior_fourth/OuterElevenTenEightSeventeenFourteenFourthColumn.lean"].includes(span.body));
  check("carry span in new physical theorem",source.includes(span.body));
  const apis=json("API_BINDINGS.json");
  check("eight exact API headers",apis.headers.length===8);
  for(const h of apis.headers) {
    const body=files[h.file];bound("API provider "+h.name,body,h.provider);bound("API header "+h.name,h.header,h);
    let index=-1;
    for(let n=0;n<=h.occurrence;n++) index=body.indexOf(h.header,index+1);
    check("API header exists "+h.name,index>=0);
    check("API UTF8 offset "+h.name,index>=0&&fp(body.slice(0,index)).bytes===h.utf8_offset);
  }
  const priorManifest=json("historical/Fifth_SOURCE_MANIFEST.json"),reuse=json("EXACT_PRIOR_REUSE.json");
  check("prior manifest fully retained",Array.isArray(priorManifest.files)&&priorManifest.files.length===56);
  for(const row of reuse.exact_reuses) {
    bound("exact historical reuse "+row.current_file,files[row.current_file],row);
    check("reuse has exact original paths "+row.current_file,row.prior_files.length>0);
    for(const p of row.prior_files) {
      const old=priorManifest.files.find(x=>x.path===p);
      check("reuse prior manifest match "+p,!!old&&["bytes","sha256","git_blob_sha1"].every(k=>old[k]===row[k]));
    }
  }
  const closure=json("EXACT_SOURCE_CLOSURE.json"),oldClosure=json("historical/Fifth_EXACT_SOURCE_CLOSURE.json");
  const accepted=json("authority/accepted_source_inputs51.json"),old50=json("authority/accepted_imports50.json");
  check("accepted51 count",accepted.accepted_count===51&&accepted.imports.length===51);
  check("accepted50 original records retained",old50.imports.length===50&&eq(accepted.imports.slice(0,50),old50.imports));
  check("same prior accepted graph",eq(closure.accepted_graph,oldClosure.accepted_graph));
  check("same prior pending graph",eq(closure.pending_graph,oldClosure.pending_graph));
  check("all 51 accepted source imports",Object.keys(closure.accepted_graph).length===51);
  for(const row of accepted.imports) check("accepted graph imports "+row.module,eq(closure.accepted_graph[row.module],row.imports));
  const third=json("authority/Third_ROOT_NATIVE_ACCEPTANCE.json"),last=accepted.imports.at(-1);
  check("Third genuine native admission",third.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&third.accepted_modules===1&&third.accepted_endpoints===1);
  check("Third exact branch count",third.accepted_inputs_before===50&&third.branch_closure_count_after===51);
  check("Third exact original source",last.source.sha256==="3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31");
  check("Third exact accepted object",last.object.sha256==="e7a2f6ee5dbea1cbe5eaf05d4c083528c747ccd60f1d6f723440c25afb8778ce"&&last.object.bytes===3217248);
  bound("Third original admission receipt",files[last.original_acceptance.file],last.original_acceptance);
  const pend=json("PENDING_DEPENDENCIES.json");check("two pending dependencies",pend.dependencies.length===2);
  for(const row of pend.dependencies) {
    bound("pending source "+row.module,files[row.source.file],row.source);
    bound("pending audit "+row.module,files[row.audit.file],row.audit);
    bound("pending genuine source review "+row.module,files[row.genuine_source_review.file],row.genuine_source_review);
    const rev=json(row.genuine_source_review.file);
    check("pending source review valid "+row.module,rev.status==="PASS_UNCOMPILED"&&rev.module===row.module&&rev.blocking_findings.length===0);
    check("pending native status unclaimed "+row.module,row.native_acceptance===null&&row.object===null);
    const imports=[...files[row.source.file].matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]);
    check("pending direct imports "+row.module,eq(imports,closure.pending_graph[row.module]));
  }
  const targetImports=[...source.matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]);
  check("one exact target",eq(Object.keys(closure.target_graph),[con.module]));
  check("target exact imports",eq(closure.target_graph[con.module],targetImports));
  check("whole graph exact union",eq(closure.graph,{...closure.accepted_graph,...closure.pending_graph,...closure.target_graph}));
  const order=closure.topological_order,graph=closure.graph;
  check("54 unique graph nodes",Object.keys(graph).length===54&&new Set(order).size===54&&order.length===54);
  check("topological order covers graph",eq([...order].sort(),Object.keys(graph).sort()));
  let project=0,standard=0;
  for(const [node,deps] of Object.entries(graph)) for(const dep of deps) {
    if(dep.startsWith("Std")) {standard++;check("Std import explicit "+node+" "+dep,dep==="Std"||dep.startsWith("Std."));}
    else {project++;check("dependency present "+node+" "+dep,Object.hasOwn(graph,dep));check("dependency precedes "+node+" "+dep,order.indexOf(dep)<order.indexOf(node));}
  }
  check("90 project edges",project===90&&closure.project_edges===90);check("5 Std edges",standard===5&&closure.standard_edges===5);
  check("closure remains source only",closure.native_acceptance===null&&closure.new_object===null);
  const early=json("EARLY_READBACK.json");
  check("exact early source parent",early.commit==="8313a23de78b00af38b079d42cd8668cbc92c4ae");
  for(const [p,b] of Object.entries(early.bindings)) bound("unchanged early file "+p,files[p],b);
  return {schema:1,status:failures.length?"FAIL_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",check_count:checks.length,failed_count:failures.length,failures,checks,scope:{accepted_inputs:51,pending_imports:2,new_modules:1,endpoints:1,nodes:54,project_edges:90,standard_edges:5},native_processes:0,model_processes:0,original_provider_requests:0,mathematical_proof_claim:false,P196:"UNDECIDED"};
}
