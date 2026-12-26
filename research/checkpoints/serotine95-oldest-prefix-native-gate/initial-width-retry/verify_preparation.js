function verifyOldestWidthRetry(input,H){
  const checks=[]; const check=(id,ok,details)=>{checks.push({id,status:ok?"PASS":"FAIL",details:details??null});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
  function topRegions(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length)]));}
  function nestedRegions(s,indent){const re=new RegExp("^ {"+indent+"}def ([A-Za-z_]\\w*)\\b","gm"),ms=[...s.matchAll(re)];return Object.fromEntries(ms.map(m=>{const tail=s.slice(m.index),lines=tail.split("\n");let end=lines[0].length+1;for(let i=1;i<lines.length;i++){const line=lines[i];if(line.trim()&&!line.trimStart().startsWith("#")&&/^ */.exec(line)[0].length<=indent)break;end+=line.length+1;}return[m[1],tail.slice(0,end)];}));}
  function applyText(s,p){check("controller.patch.before",s.slice(p.offset_before,p.offset_before+p.before.length)===p.before);return s.slice(0,p.offset_before)+p.after+s.slice(p.offset_before+p.before.length);}
  const b=input.baseline,c=input.current,t=c.scope.targets[0],r=JSON.parse(c.sourceReview),patch=c.controllerPatch;
  check("baseline.commit",input.baseline_commit==="da59e5d810be6f109bf929aa6209872e46b590d9");
  check("baseline.controller.pin",H(b.controller).git_blob==="b86547269aa354e4d10c1693e449b35249fcd4ef");
  check("baseline.workflow.pin",H(b.workflow).git_blob==="e492990b479ad5945c5bfbe5c117c16eefe1ff6f");
  check("controller.forward.full",applyText(b.controller,patch)===c.controller);
  check("controller.inverse.full",c.controller.slice(0,patch.offset_before)+patch.before+c.controller.slice(patch.offset_before+patch.after.length)===b.controller);
  check("controller.one.descriptor.literal",patch.before===`TARGET_DESCRIPTOR_SHA="${c.oldDescriptor}"`&&patch.after===`TARGET_DESCRIPTOR_SHA="${c.descriptor}"`);
  check("controller.length.unchanged",H(c.controller).bytes===H(b.controller).bytes);
  check("descriptor.baseline.canonical",H(JSON.stringify(canonical(b.scope.targets))).sha256===c.oldDescriptor);
  check("descriptor.current.canonical",H(JSON.stringify(canonical(c.scope.targets))).sha256===c.descriptor);
  check("descriptor.actual.python.ascii.domain",!/[\u0080-\uffff]/.test(JSON.stringify(c.scope.targets)));
  check("workflow.byte.identical",c.workflow===b.workflow);
  const spansB=topRegions(b.controller),spansC=topRegions(c.controller),methodsB=nestedRegions(spansB.NativeGate,4),methodsC=nestedRegions(spansC.NativeGate,4),closuresB=nestedRegions(spansB.NativeGate,8),closuresC=nestedRegions(spansC.NativeGate,8);
  check("top.region.names",same(Object.keys(spansB),Object.keys(spansC))&&Object.keys(spansC).length===26);
  for(const k of Object.keys(spansB))check("top.region."+k,spansB[k]===spansC[k]);
  check("native.method.names",same(Object.keys(methodsB),Object.keys(methodsC))&&Object.keys(methodsC).length===7);
  for(const k of Object.keys(methodsB))check("native.method."+k,methodsB[k]===methodsC[k]);
  check("native.closure.names",same(Object.keys(closuresB),Object.keys(closuresC))&&Object.keys(closuresC).length===2);
  for(const k of Object.keys(closuresB))check("native.closure."+k,closuresB[k]===closuresC[k]);
  check("scope.counts",c.scope.new_module_count===1&&c.scope.new_endpoint_count===2&&c.scope.new_native_stages===3&&c.scope.old_module_count===1&&c.scope.targets.length===1);
  check("scope.unfrozen",c.scope.status==="UNFROZEN");
  for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])check("scope.pending."+k,c.scope[k]===null);
  for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])check("scope.zero."+k,c.scope[k]===0);
  check("scope.no.pending.providers",same(c.scope.pending119_dependencies,[]));
  check("scope.fixed.activation.branch",c.scope.activation_branch===b.scope.activation_branch);
  check("scope.fixed.mode",c.scope.mode===b.scope.mode);
  check("scope.no.new.unguarded.fields",same(Object.keys(c.scope),Object.keys(b.scope)));
  const targetProtected=["module","endpoints","source_path","audit_path","audit_bytes","audit_sha256","audit_git_blob","imports","source_axiom_commands","audit_axiom_commands","source_axiom_namespace","source_axiom_resolved_endpoints","explicit_imported_types","source_or_audit_edited"];
  for(const k of targetProtected)check("target.preserved."+k,same(t[k],b.scope.targets[0][k]));
  check("source.author.copy",same(H(c.source),input.author_source_pin));
  check("audit.author.copy",same(H(c.audit),input.author_audit_pin));
  check("audit.inherited.local.blob",H(c.audit).git_blob===input.baseline_audit_metadata.sha&&H(c.audit).bytes===input.baseline_audit_metadata.size);
  check("review.author.copy",same(H(c.sourceReview),input.author_review_pin));
  check("review.standard.schema",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("review.exact.current.commit",r.reviewed_commit===input.source_pair);
  check("review.no.native.credit",r.native_acceptance===false&&r.checks_failed===0&&same(r.blockers,[]));
  check("review.full.expanded.flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){
    check(role+".origin.commit.current",t[role+"_origin_commit"]===input.source_pair&&r[role].commit===input.source_pair);
    check(role+".origin.path.current",t[role+"_origin_path"]===input.source_prefix+"/sources/"+(role==="source"?"OldestSeedFoldedPrefixImageObstruction.lean.txt":"ImportedAudit.lean.txt")&&r[role].path===t[role+"_origin_path"]);
    for(const k of ["bytes","sha256"])check(role+".review."+k,r[role][k]===t[role+"_"+k]);
    check(role+".review.git_blob",r[role].git_blob_sha1===t[role+"_git_blob"]);
  }
  const publicTypes={},expanded={};
  for(const m of c.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))publicTypes[t.module+"."+m[1]]=c.source.slice(m.index+m[0].length,c.source.indexOf(":=",m.index+m[0].length)).trim();
  const examples=[...c.audit.matchAll(/^example\b/gm)];
  check("audit.example.count",examples.length===2);
  for(let i=0;i<examples.length;i++)expanded[t.endpoints[i]]=c.audit.slice(examples[i].index+examples[i][0].length,c.audit.indexOf(":=",examples[i].index+examples[i][0].length)).trim();
  check("source.public.endpoint.order",same(Object.keys(publicTypes),t.endpoints));
  for(const endpoint of t.endpoints){
    check("type.source.peer."+endpoint,publicTypes[endpoint]===r.full_public_types[endpoint]);
    check("type.audit.peer."+endpoint,expanded[endpoint]===r.full_expanded_types[endpoint]);
    check("type.source.audit."+endpoint,publicTypes[endpoint]===expanded[endpoint]);
    check("type.inventory."+endpoint,publicTypes[endpoint]===input.type_inventory.modules[0].full_public_types[endpoint]);
  }
  for(const role of ["source","audit"]){const raw=role==="source"?c.source:c.audit;check(role+".literal.axiom.commands",same([...raw.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]),t[role+"_axiom_commands"]));}
  check("source.Foundation.import.only",same([...c.source.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  check("audit.module.import",same([...c.audit.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]),[t.module]));
  check("contract.schema",c.contract.required_schema==="p196-r126-oldest-prefix-control-review-v1"&&c.contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  check("contract.counts",c.contract.new_module_count===1&&c.contract.new_endpoint_count===2&&c.contract.new_native_stages===3&&c.contract.old_module_count===1);
  check("contract.pending.snapshot",c.contract.reviewed_commit===null&&c.contract.source_snapshot===null);
  check("contract.descriptor",c.contract.target_descriptor_sha256===c.descriptor);
  check("contract.current.origin.flags",c.contract.source_api_reviews_preserved===true&&c.contract.source_audit_changed===false&&same(c.contract.blockers,[]));
  for(const [role,raw] of Object.entries(input.role_texts)){
    check("contract.role."+role,same(H(raw),(({bytes,sha256,git_blob})=>({bytes,sha256,git_blob}))(c.contract.roles[role])));
    if(role!=="controller")check("contract.role.preserved."+role,same(c.contract.roles[role],b.contract.roles[role]));
  }
  check("original.graft.count",input.original_placements.length===4);
  for(const p of input.original_placements)check("original.metadata."+p.destination,input.baseline_directory.some(f=>f.path===p.destination&&f.sha===p.git_blob&&f.size===p.bytes));
  check("native.workflow.absent",!input.baseline_workflows.some(f=>f.name==="research-serotine95-oldest-prefix.yml"));
  check("prior.control.peer.authentic",same(H(input.prior_peer_text),(({bytes,sha256,git_blob})=>({bytes,sha256,git_blob}))(c.priorControls.independent)));
  check("prior.control.root.authentic",same(H(input.prior_root_text),(({bytes,sha256,git_blob})=>({bytes,sha256,git_blob}))(c.priorControls.root)));
  const records=Object.fromEntries(Object.entries(spansC).map(([name,raw])=>[name,{...H(raw),unchanged:raw===spansB[name]}]));
  const bindGroup=(a,b)=>Object.fromEntries(Object.entries(a).map(([name,raw])=>[name,{...H(raw),unchanged:raw===b[name]}]));
  return {schema:"p196-r134-oldest-prefix-initial-width-author-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,function_bindings:{top_level:records,native_methods:bindGroup(methodsC,methodsB),native_closures:bindGroup(closuresC,closuresB)},operations:{native_calls:0,original_binary_reads:0,original_artifact_requests:0,original_job_log_requests:0,original_intake_invocations:0}};
}
