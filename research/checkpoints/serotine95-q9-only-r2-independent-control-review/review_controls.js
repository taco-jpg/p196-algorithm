function reviewQ9Continuation(input, utilities) {
  const checks=[], same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const eq=(name,a,b)=>{const pass=same(a,b);checks.push({check:name,pass});if(!pass)throw Error(name);};
  const yes=(name,v)=>eq(name,!!v,true);
  const hash=s=>utilities.sha256(utilities.utf8encode(s));
  const pin=f=>({bytes:utilities.utf8encode(f.content).length,sha256:hash(f.content),git_blob_sha1:f.sha});
  const c=input.controller.content,b=input.baseline_controller.content,w=input.workflow.content,bw=input.baseline_workflow.content,d=input.delta,s=input.scope,t=s.targets[0],r=input.review;
  eq("Authentic baseline controller pin",pin(input.baseline_controller),d.baseline.controller && {bytes:d.baseline.controller.bytes,sha256:d.baseline.controller.sha256,git_blob_sha1:d.baseline.controller.git_blob_sha1});
  eq("Authentic baseline workflow pin",pin(input.baseline_workflow),{bytes:d.baseline.workflow.bytes,sha256:d.baseline.workflow.sha256,git_blob_sha1:d.baseline.workflow.git_blob_sha1});
  eq("Local original controller copy exact",input.local_baseline_controller.content,b);
  eq("Local original workflow copy exact",input.local_baseline_workflow.content,bw);
  eq("Current corrected controller pin",pin(input.controller),{bytes:59881,sha256:"783ed1205c0e57bc58ff883fdc6cbce649b82aed0719ec747fde805391addfeb",git_blob_sha1:"56f780ffdcffa1eafd0b8a902cf047c64f612b1d"});
  eq("Current workflow pin",pin(input.workflow),{bytes:3261,sha256:"b20f7957daac1b1906398a0c3c6cf04edfc4efa94b7e442a47662c67ca42d444",git_blob_sha1:"fc23ca4c22677ecd4814699ff9203e427f71e1a6"});
  for(const [role,before,after,expectedCount] of [["controller",b,c,25],["workflow",bw,w,21]]){
    const ps=d[role+"_patches"];eq(role+" exact patch count",ps.length,expectedCount);let x=before;
    for(const p of ps){eq(role+" forward preimage "+p.label,x.slice(p.character_offset,p.character_offset+p.before.length),p.before);eq(role+" UTF8 offset "+p.label,utilities.utf8encode(x.slice(0,p.character_offset)).length,p.utf8_byte_offset);x=x.slice(0,p.character_offset)+p.after+x.slice(p.character_offset+p.before.length);}
    eq(role+" whole forward reconstruction",x,after);
    for(const p of [...ps].reverse()){eq(role+" inverse preimage "+p.label,x.slice(p.character_offset,p.character_offset+p.after.length),p.after);x=x.slice(0,p.character_offset)+p.before+x.slice(p.character_offset+p.after.length);}
    eq(role+" whole inverse reconstruction",x,before);
  }
  const beforeCount='"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,';
  const afterCount='"strict_compilations":1,"official_same_object_replays":1,"native_processes":3,';
  eq("Reviewer-discovered defect fixed by sole executable literal",input.prior_controller.content.replace(beforeCount,afterCount),c);
  eq("Wrong prior cohort receipt literal removed",c.includes(beforeCount),false);
  yes("Correct one/one/three receipt literal present",c.includes(afterCount));
  function blocks(text,indent){
    const lines=text.split("\n"),out={};for(let i=0;i<lines.length;i++){
      const m=lines[i].match(new RegExp("^"+" ".repeat(indent)+"(?:def|class) ([A-Za-z0-9_]+)"));
      if(!m)continue;let j=i+1;for(;j<lines.length;j++){if(lines[j].trim() && !lines[j].startsWith(" ".repeat(indent+1)))break;}
      out[m[1]]=lines.slice(i,j).join("\n").trimEnd()+"\n";
    }return out;
  }
  const ob=blocks(b,0),nb=blocks(c,0);eq("Same complete top-level callable inventory",Object.keys(nb),Object.keys(ob));
  const changedNames=["load_scope","preflight","NativeGate","collect"];
  for(const name of Object.keys(ob).filter(n=>!changedNames.includes(n)))eq("Protected top-level block "+name,nb[name],ob[name]);
  const om=blocks(ob.NativeGate,4),nm=blocks(nb.NativeGate,4);eq("Same NativeGate method inventory",Object.keys(nm),Object.keys(om));
  for(const name of Object.keys(om).filter(n=>n!=="execute"))eq("Protected native method "+name,nm[name],om[name]);
  const mappedExecute=om.execute.replace('assert len(self.receipts)==12 and len(self.accepted)==4','assert len(self.receipts)==3 and len(self.accepted)==1').replace('"modules":self.accepted,"endpoint_count":10,"explicit_imported_types":10','"modules":self.accepted,"endpoint_count":6,"explicit_imported_types":6').replace(beforeCount,afterCount);
  eq("Native execute exactly three receipt/cardinality edits",nm.execute,mappedExecute);
  const module="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic";
  eq("Exactly one target",[s.new_module_count,s.targets.length],[1,1]);
  eq("Exactly six endpoints and three stages",[s.new_endpoint_count,t.endpoints.length,s.native_stage_count],[6,6,3]);
  eq("Exact module",t.module,module);
  eq("Fixed actual repaired source origin",s.source_commits,{[module]:"13191d6e78329053e67606473991c8906b217e94"});
  eq("Actual source snapshot",s.source_snapshot,"a26494b4f43839e188f82ae743d43900defade0f");
  eq("Inactive real root/base fields",[s.status,s.activation_base,s.root_control_review],["UNFROZEN",null,null]);
  eq("Root finite branch preserved",s.activation_branch,"research/serotine95-mixed-prefix-20261224");
  eq("No pending extra proof dependency",s.pending119_dependencies,[]);
  eq("All zero old-proof side effects",[s.old_builds,s.old_replays,s.new_tool_builds,s.new_trace_files,s.new_ledger_entries,s.canonical_verifier_invoked],[0,0,0,0,0,false]);
  eq("Four original old inputs",s.selected_old_modules,input.closure.project_order);
  eq("Old module count",s.old_module_count,4);
  eq("New imports only accepted Foundation",t.imports,["P196.Foundations.LychrelDigitSums"]);
  const constLine=name=>JSON.parse(c.match(new RegExp("^"+name+"=(.+)$","m"))[1]);
  eq("Fixed code target list",constLine("EXPECTED_MODULES"),[module]);
  eq("Fixed code endpoint list",constLine("EXPECTED_ENDPOINTS"),t.endpoints);
  eq("Fixed code source map",constLine("EXPECTED_SOURCE_COMMITS"),s.source_commits);
  eq("Fixed code import map",constLine("EXPECTED_IMPORTS"),{[module]:t.imports});
  eq("Three accepted original targets excluded",input.failure.accepted_modules_omitted_from_retry.map(v=>v.module),input.manifest.scope_exclusions);
  for(const old of input.manifest.scope_exclusions){
    yes("Accepted target absent from selected maps "+old,!constLine("EXPECTED_MODULES").includes(old)&&!Object.hasOwn(constLine("EXPECTED_SOURCE_COMMITS"),old));
  }
  const inventory=input.inventory.tree.filter(v=>v.type==="blob");
  eq("Only intended two new Lean source/audit files",inventory.filter(v=>v.path.startsWith("sources/")).map(v=>v.path).sort(),["sources/NineImportedAudit.lean.txt","sources/OuterElevenNineFifthTupleNineArithmetic.lean.txt"].sort());
  eq("Only original source review and baseline review copies",inventory.filter(v=>v.path.startsWith("reviews/")).map(v=>v.path).sort(),["reviews/Baseline.ROOT_CONTROL_REVIEW.json","reviews/Nine.COMBINED_REVIEW.json"].sort());
  eq("Source/authentic snapshot bytes",input.source.content,input.snapshot_source.content);
  eq("Audit/authentic snapshot bytes",input.audit.content,input.snapshot_audit.content);
  eq("Review/authentic snapshot bytes",input.review_file.content,input.snapshot_review.content);
  for(const role of ["source","audit"]){
    eq("Exact "+role+" pin",pin(input[role]),{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob_sha1:t[role+"_git_blob"]});
    eq("Immutable review "+role+" origin",r[role].commit,t.source_commit);
    eq("Immutable review "+role+" path",r[role].path,t[role+"_origin_path"]);
    eq("Immutable review "+role+" byte bindings",{bytes:r[role].bytes,sha256:r[role].sha256,git_blob_sha1:r[role].git_blob_sha1},pin(input[role]));
  }
  eq("Authentic independent review status/schema",[r.status,r.schema,r.reviewed_commit,r.module],["SOURCE_API_PASS_NATIVE_PENDING","p196-independent-source-api-review-v1",t.source_commit,module]);
  eq("Authentic source review has no redundant endpoint alias",Object.hasOwn(r,"endpoints"),false);
  eq("Authentic public_endpoints schema matches unchanged parser",r.public_endpoints,t.endpoints);
  eq("Authentic source review no blockers",[r.blockers,r.checks_failed],[[],0]);
  eq("Authentic full-audit flag",r.full_expanded_audit_matches_public_type_byte_for_byte,true);
  eq("Complete review pin",{bytes:pin(input.review_file).bytes,sha256:pin(input.review_file).sha256,git_blob:pin(input.review_file).git_blob_sha1},{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob});
  eq("Six complete source/audit type checks",input.type_checks.length,6);
  for(const v of input.type_checks)eq("Exact full source/example/review type "+v.endpoint,[v.exact,v.review_pin_equal],[true,true]);
  for(const role of ["source","audit"]){
    eq(role+" complete axiom-query inventory",[...input[role].content.matchAll(/^#print axioms (.+)$/gm)].map(v=>v[1]),t.endpoints);
  }
  eq("Six public declarations",[...input.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(v=>module+"."+v[1]),t.endpoints);
  eq("Six imported type examples",[...input.audit.content.matchAll(/^example\b/gm)].length,6);
  eq("Actual source imports",[...input.source.content.matchAll(/^import (.+)$/gm)].map(v=>v[1]),t.imports);
  eq("Actual audit imports",[...input.audit.content.matchAll(/^import (.+)$/gm)].map(v=>v[1]),[module]);
  eq("Private repair preserves original complete source identity after inverse",input.source_inverse,{bytes:28858,sha256:"dbb67cc7897d7bf4c2b65db3a44783f42f551218574eb7d52520176d8c3331c0",match:true,private_math_reproved:false});
  eq("Manifest targets and source origin agree",[input.manifest.targets,input.manifest.source_origin,input.manifest.source_snapshot],[s.targets,t.source_commit,s.source_snapshot]);
  eq("Manifest controller identity",{bytes:input.manifest.controller.bytes,sha256:input.manifest.controller.sha256,git_blob_sha1:input.manifest.controller.git_blob_sha1},pin(input.controller));
  eq("Manifest workflow identity",{bytes:input.manifest.workflow_template.bytes,sha256:input.manifest.workflow_template.sha256,git_blob_sha1:input.manifest.workflow_template.git_blob_sha1},pin(input.workflow));
  eq("Manifest intake hash matches source scope",hash(input.intake_file.content),s.intake_sha256);
  eq("Pinned old closure hash",hash(input.closure_file.content),"2f2fa1726265bbcb789ebdf44207c999ae2693f0d157222b783d818dedfcdb15");
  for(const copy of input.manifest.unchanged_old_context_copies){
    const oldPath=copy.original_path.slice(input.baseline_prefix.length+1),local=copy.destination_path.slice(input.prefix.length+1);
    const original=input.baseline_directory.find(v=>v.name===oldPath),placed=inventory.find(v=>v.path===local);
    yes("Actual original input exists "+oldPath,!!original&&!!placed);
    eq("Actual original input preserved "+local,[original.sha,original.size,placed.sha,placed.size],[copy.git_blob_sha1,copy.bytes,copy.git_blob_sha1,copy.bytes]);
  }
  for(const a of input.archives.archives){
    const oldName=a.original_path.slice(input.baseline_prefix.length+1),newName=a.destination_path.slice(input.prefix.length+1);
    const old=input.baseline_directory.find(v=>v.name===oldName),now=inventory.find(v=>v.path===newName);
    eq("Exact original archive placement "+newName,[old.sha,old.size,now.sha,now.size],[a.git_blob_sha1,a.bytes,a.git_blob_sha1,a.bytes]);
    eq("No reconstructed archive bytes "+newName,[a.destination_placement_performed,a.bytes_downloaded],[true,false]);
  }
  eq("Archive-only commit is sole child of original preparation",input.archive_commit.parents.map(v=>v.sha),["7ae7471fc84f7bd4668afb3de5f4f478b03492c3"]);
  eq("Archive-only commit has exactly three additions",input.archive_commit.files.map(v=>({path:v.filename,status:v.status,sha:v.sha})).sort((a,b)=>a.path.localeCompare(b.path)),input.archives.archives.map(v=>({path:v.destination_path,status:"added",sha:v.git_blob_sha1})).sort((a,b)=>a.path.localeCompare(b.path)));
  eq("Three original archives present",s.archive_placements_present,true);
  eq("Original failure record points to actual immutable bytes",[input.original_record_entry.sha,input.original_record_entry.size],[input.failure.original_record.git_blob_sha1,input.failure.original_record.bytes]);
  eq("Historical Q9 has no accepted object or replay/audit",[input.failure.failed_target.object,input.failure.failed_target.replay_attempted,input.failure.failed_target.audit_attempted],[null,false,false]);
  const required=[
    'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',
    'CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}',
    'assert len(os.sched_getaffinity(0))==1',
    'remaining=BUDGET-(time.monotonic()-self.started)',
    'command=[self.checker,"-v",module]',
    'assert after_object==before_object, "same-object replay/audit changed an object"',
    'assert set(compile_axioms)==set(target["endpoints"])',
    'assert audit_axioms==compile_axioms',
    'assert not list(CONTEXT.rglob("*.trace"))',
    'assert not list(CONTEXT.rglob("kernel-replay-ok.json"))',
    'assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}',
    'assert git("diff","--exit-code",base,"--","lean","tools")==b""',
    'assert "LEAN4CHECKER" not in os.environ',
    '"canonical_verifier_invoked":False,"ledger_written":False',
    'assert len(self.receipts)==3 and len(self.accepted)==1',
    '"modules":self.accepted,"endpoint_count":6,"explicit_imported_types":6',
    'for index in range(1,2):',
    'if target["module"]=="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic":\n            assert "endpoints" not in reviewed\n            assert reviewed["public_endpoints"]==target["endpoints"]'
  ];
  for(const text of required)yes("Preserved mandatory guard: "+text,c.includes(text));
  for(const text of ['branches: [research/serotine95-mixed-prefix-20261224]','contents: read','actions: read','cancel-in-progress: false','fetch-depth: 0','ulimit -v 8388608','ulimit -s 65536','ulimit -t 1200','taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200','if: always()','include-hidden-files: true','retention-days: 90'])yes("Workflow contract: "+text,w.includes(text));
  eq("Three artifact uploads retained",[...w.matchAll(/uses: actions\/upload-artifact@v4/g)].length,3);
  eq("Historical stdout protocol retained",[...c.matchAll(/R95_FIFTH_TUPLE_COVER4_[A-Z_]+/g)].sort(),[...b.matchAll(/R95_FIFTH_TUPLE_COVER4_[A-Z_]+/g)].sort());
  yes("Bulk TAR-base64 stdout absent",!c.includes("R95_B64")&&!c.includes("for offset in range(0,len(raw)"));
  eq("Current readiness root/base remain pending",[input.readiness.root_control_review,input.readiness.activation_base],[null,null]);
  eq("Review actions remain static",input.operations,{native_calls:0,payload_downloads:0,original_validator_invocations:0,source_math_reproofs:0,root_owned_ref_writes:0,gate_file_edits:0});
  return {status:"INDEPENDENT_CONTROL_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,top_level_blocks:Object.keys(nb).map(name=>({name,unchanged:ob[name]===nb[name],before:{bytes:utilities.utf8encode(ob[name]).length,sha256:hash(ob[name])},after:{bytes:utilities.utf8encode(nb[name]).length,sha256:hash(nb[name])}})),native_methods:Object.keys(nm).map(name=>({name,unchanged:om[name]===nm[name],before_sha256:hash(om[name]),after_sha256:hash(nm[name])})),blockers:[]};
}
