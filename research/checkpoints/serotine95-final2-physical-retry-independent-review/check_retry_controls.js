function reviewFinal2Retry(input, U, gitBlob) {
  const checks = [];
  const check = (name, ok, detail = null) => checks.push({name, pass:ok === true, detail});
  const stable = x => Array.isArray(x) ? x.map(stable) : x && typeof x==="object" ? Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])) : x;
  const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const pin=text=>{const b=U.utf8encode(text);return {bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b)}};
  const F=input.files, text=k=>F[k].content, obj=k=>JSON.parse(text(k));
  const c=input.case,d=obj("delta"),s=obj("scope"),oldS=obj("baseline_scope"),m=obj("manifest"),oldM=obj("baseline_manifest"),ready=obj("readiness");
  for(const [name,file]of Object.entries(F))check("complete UTF-8/Git identity: "+name,pin(file.content).git_blob_sha1===file.reported_git_blob,pin(file.content));
  check("reviewed exact commit",c.ref==="38ae6830bc142a1e5b02e7aeec3ab933b209ea65");
  check("reviewed exact tree",input.commit.tree.sha==="ad9ac20f3d5290e13d99ff1bf51e868c1b3e070c");
  check("authentic baseline commit",c.baseline==="9088505c8d5df1b273991668378326017a4a9b98");
  for(const[role,key]of[["controller","controller"],["scope","scope"],["source_manifest","manifest"],["workflow","workflow"]])check("current declared pin: "+role,same(pin(text(key)),d.current[role]));
  for(const[role,key]of[["controller","baseline_controller"],["scope","baseline_scope"],["source_manifest","baseline_manifest"]])check("baseline declared pin: "+role,same(pin(text(key)),d.baseline[role]));
  const p=d.controller_substitutions[0],base=text("baseline_controller"),current=text("controller");
  check("one literal controller patch",d.controller_substitutions.length===1);
  check("old snapshot occurrence exactly once",base.split(p.before).length-1===1);
  check("new snapshot occurrence exactly once",current.split(p.after).length-1===1);
  check("whole controller forward exact",base.replace(p.before,p.after)===current);
  check("whole controller inverse exact",current.replace(p.after,p.before)===base);
  check("sole changed statement is SOURCE_PACKET_COMMIT",p.before==='SOURCE_PACKET_COMMIT="8f70e56493f7bc6705bdbfbf07b3a74cb2dc33e7"'&&p.after==='SOURCE_PACKET_COMMIT="5a0b9c40e0c0e53fcd38717850ea5c227bfdb586"');
  check("workflow entire bytes unchanged",text("workflow")===text("baseline_workflow")&&d.workflow_substitutions.length===0);
  function blocks(t,re){const a=[...t.matchAll(re)];return Object.fromEntries(a.map((x,i)=>[x[1],t.slice(x.index,i+1<a.length?a[i+1].index:t.length)]))}
  const topOld=blocks(base,/^(?:def|class) ([A-Za-z0-9_]+)\b/gm),topNew=blocks(current,/^(?:def|class) ([A-Za-z0-9_]+)\b/gm);
  check("32 top-level blocks exactly",Object.keys(topNew).length===32&&same(Object.keys(topNew),d.unchanged_top_level_blocks));
  for(const n of Object.keys(topNew))check("unchanged top-level block: "+n,topNew[n]===topOld[n],pin(topNew[n]));
  const mo=blocks(topOld.NativeGate,/^    def ([A-Za-z0-9_]+)\b/gm),mn=blocks(topNew.NativeGate,/^    def ([A-Za-z0-9_]+)\b/gm);
  check("seven NativeGate methods exactly",Object.keys(mn).length===7&&same(Object.keys(mn),d.unchanged_native_methods));
  for(const n of Object.keys(mn))check("unchanged NativeGate."+n,mn[n]===mo[n],pin(mn[n]));
  function apply(initial,patches,reverse,label){
    const out=JSON.parse(JSON.stringify(initial));
    for(const[i,p]of(reverse?[...patches].reverse():patches).entries()){
      let parent=out;for(const k of p.path.slice(0,-1))parent=parent[k];
      const last=p.path.at(-1),from=reverse?"after":"before",to=reverse?"before":"after",has=Object.prototype.hasOwnProperty.call(parent,last);
      check(label+" patch precondition "+(reverse?"inverse ":"forward ")+i,has===p[from+"_exists"]&&(!has||same(parent[last],p[from])),{path:p.path});
      if(p[to+"_exists"])parent[last]=JSON.parse(JSON.stringify(p[to]));else delete parent[last];
    }return out;
  }
  function diffs(a,b,path=[]){
    if(same(a,b))return [];
    if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){
      const out=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)])){
        if(!Object.prototype.hasOwnProperty.call(a,k)||!Object.prototype.hasOwnProperty.call(b,k))out.push([...path,k]);else out.push(...diffs(a[k],b[k],[...path,k]));
      }return out;
    }return[path];
  }
  for(const[label,prior,now,patches,n,oldKey,newKey]of[["scope",oldS,s,d.scope_json_patches,21,"baseline_scope","scope"],["manifest",oldM,m,d.source_manifest_json_patches,17,"baseline_manifest","manifest"]]){
    check(label+" exact patch count",patches.length===n);
    check(label+" whole forward text",JSON.stringify(apply(prior,patches,false,label),null,2)+"\n"===text(newKey));
    check(label+" whole inverse text",JSON.stringify(apply(now,patches,true,label),null,2)+"\n"===text(oldKey));
    check(label+" exact changed field set",same(diffs(prior,now).map(x=>x.join("/")).sort(),patches.map(x=>x.path.join("/")).sort()));
  }
  check("source snapshot exact throughout",s.source_commit===c.snapshot&&s.source_snapshot_commit===c.snapshot&&d.current.source_snapshot===c.snapshot&&ready.source_snapshot===c.snapshot);
  check("fixed 2 modules/2 endpoints/6 stages/7 old",s.new_module_count===2&&s.new_endpoint_count===2&&s.new_native_stage_count===6&&s.old_module_count===7&&s.targets.length===2);
  check("all original execution counts zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","original_dependency_native_calls"].every(k=>s[k]===0));
  check("scope inactive/current acceptance null",s.status==="UNFROZEN"&&["activation_base","root_control_review","native_acceptance","produced_objects"].every(k=>s[k]===null));
  check("readiness fresh result fields null",["current_control_review","activation_base","root_control_review","new_native_acceptance","new_objects","new_run","new_job"].every(k=>ready[k]===null));
  check("correct branch retained",s.activation_branch===oldS.activation_branch&&s.activation_branch==="research/serotine95-mixed-prefix-20261224");
  check("Small45 entire target unchanged",same(s.targets[1],oldS.targets[1])&&same(m.targets[1],oldM.targets[1]));
  check("both public types unchanged",s.targets.every((t,i)=>t.public_source_type===oldS.targets[i].public_source_type));
  check("all source imports unchanged",s.targets.every((t,i)=>same(t.source_imports,oldS.targets[i].source_imports)&&same(t.imports,oldS.targets[i].imports)));
  check("all audit identities unchanged",s.targets.every((t,i)=>["audit_bytes","audit_sha256","audit_git_blob"].every(k=>t[k]===oldS.targets[i][k])));
  check("source review parser unchanged",topNew.preflight===topOld.preflight&&d.source_review_parser_changed===false);
  const types=[];
  for(let i=0;i<2;i++){
    const t=s.targets[i],src=text("source"+i),audit=text("audit"+i),rv=obj("review"+i);
    for(const role of["source","audit"]){
      const a=pin(text(role+i)),v=rv[role];
      check("target"+i+" "+role+" pins",a.bytes===t[role+"_bytes"]&&a.sha256===t[role+"_sha256"]&&a.git_blob_sha1===t[role+"_git_blob"],a);
      check("target"+i+" review "+role+" pins",v.bytes===a.bytes&&v.sha256===a.sha256&&v.git_blob_sha1===a.git_blob_sha1);
      check("target"+i+" review "+role+" origin path",v.path===t[role+"_origin_path"]);
    }
    const rp=pin(text("review"+i));
    check("target"+i+" full review pins",rp.bytes===t.review.bytes&&rp.sha256===t.review.sha256&&rp.git_blob_sha1===t.review.git_blob);
    check("target"+i+" reviewed origin/endpoints",rv.reviewed_commit===t.source_origin_commit&&same(rv.endpoints,t.endpoints));
    const short=t.endpoints[0].split(".").pop(),decl="theorem "+short+"\n",a=src.indexOf(decl),z=src.indexOf(" := by",a),full=src.slice(a,z),body=full.slice(decl.length);
    check("target"+i+" exact public declaration",a>=0&&z>a&&full===t.public_source_type);
    const e=audit.indexOf("example\n")+8,ez=audit.indexOf(" :=",e);
    check("target"+i+" full expanded audit equals type",body===audit.slice(e,ez));
    check("target"+i+" audit argument order",audit.includes("\n    s L ha hL hclock hheads hthird hterminal hs3 hq3\n"));
    check("target"+i+" actual import closure",same(src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),t.source_imports));
    check("target"+i+" exact source axiom query",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands));
    check("target"+i+" exact audit axiom query",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
    check("target"+i+" one full audit example",(audit.match(/^example\b/gm)||[]).length===1);
    if(i===0){
      const tp=pin("\n"+body);
      check("FourEight exact established schema",rv.schema==="p196-independent-physical-source-api-review-v1"&&rv.source_blocker_count===0&&same(rv.source_blockers,[])&&rv.source_full_read===true&&rv.expanded_audit_full_read===true);
      check("FourEight existing type-digest adapter exact",rv.full_expanded_type.bytes===tp.bytes&&rv.full_expanded_type.sha256===tp.sha256&&rv.full_expanded_type.equal_to_imported_example===true,tp);
      check("FourEight original review copied verbatim",text("review0")===text("review0_origin"));
      check("FourEight original source copied verbatim",src===text("source0_origin"));
      const prior=text("source0_prior"),pa=prior.indexOf(decl),pz=prior.indexOf(" := by",pa);
      check("FourEight public type unchanged from actual failed source",prior.slice(pa,pz)===full);
      check("FourEight genuine 70 checks/12 findings",rv.checks_passed===70&&rv.findings_passed===12&&rv.checks_failed===0);
      check("heartbeat fix remains unmeasured",rv.measured_heartbeat_resolution===false&&ready.heartbeat_resolution_verified===false);
    }else check("Small45 existing exact-type adapter",rv.schema==="p196-independent-source-api-review-v1"&&rv.checks_failed===0&&same(rv.blockers,[])&&rv.full_expanded_audit_matches_public_type_byte_for_byte===true&&rv.full_public_type.trim()===body.trim());
    types.push({module:t.module,endpoints:t.endpoints,source_full_declaration:full,source_declaration_pin:pin(full),binder_conclusion:body,binder_conclusion_pin:pin(body),audit_arguments:["s","L","ha","hL","hclock","hheads","hthird","hterminal","hs3","hq3"]});
  }
  const cd=new Map(input.dirs.current.map(x=>[x.name,x])),bd=new Map(input.dirs.baseline.map(x=>[x.name,x]));
  const allowed=new Set(["CHECKPOINT.md","CONTROL_DELTA.json","READINESS.json","SOURCE_MANIFEST.json","prepare_final2_physical_gate.py","reviews","scope.json","sources","REPAIR_BINDING_DELTA.json","REPAIR_BINDING_VALIDATION.json","REPAIR_PREPARATION_MANIFEST.json","REPAIR_PREPARATION_READBACK.json","REPAIR_SOURCE_SNAPSHOT_READBACK.json","SOURCE_REPAIR_BINDINGS.json","check_repair_binding.js"]),changed=[];
  for(const k of new Set([...bd.keys(),...cd.keys()])){const a=bd.get(k),b=cd.get(k);if(a?.sha!==b?.sha)changed.push(k);else check("unchanged packet entry: "+k,a?.sha===b?.sha&&a?.size===b?.size,{git_blob_or_tree:b?.sha,bytes:b?.size,type:b?.type});}
  check("exact top-level allowed overlay set",same(changed.sort(),[...allowed].sort()));
  for(const dn of["sources","reviews"]){
    const old=new Map(input.dirs["baseline_"+dn].map(x=>[x.name,x])),now=input.dirs["snapshot_"+dn];
    check("snapshot "+dn+" path set unchanged",same(now.map(x=>x.name).sort(),[...old.keys()].sort()));
    for(const x of now){const changed=x.name===(dn==="sources"?"OuterElevenNineSixthColumnFourEightPhysical.lean.txt":"FourEightPhysical.COMBINED_REVIEW.json");check("snapshot "+dn+" change scope: "+x.name,changed?old.get(x.name).sha!==x.sha:old.get(x.name).sha===x.sha);}
  }
  check("all active workflow entries unchanged",same(input.dirs.current_workflows.map(x=>[x.name,x.sha]).sort(),input.dirs.baseline_workflows.map(x=>[x.name,x.sha]).sort()));
  check("new active Final2 workflow absent",!input.dirs.current_workflows.some(x=>x.name==="research-serotine95-final2-physical.yml"));
  for(const[k,name,field]of[["additional","ADDITIONAL_INTAKES.json","additional_intakes_sha256"],["alignment","ALIGNMENT_INTAKE.json","alignment_intake_sha256"],["original_two","ORIGINAL_TWO_INTAKE.json","original_two_intake_sha256"],["closure","DEPENDENCY_CLOSURE.json","full_closure_sha256"]])check("unchanged genuine input pin: "+name,pin(text(k)).sha256===s[field]&&pin(text(k)).git_blob_sha1===bd.get(name).sha);
  const graph=obj("closure"),add=obj("additional"),align=obj("alignment"),two=obj("original_two");
  check("dependency graph exact7 old/2 new order",same(graph.old_modules,s.selected_old_modules)&&same(graph.new_modules,s.targets.map(t=>t.module))&&same(graph.project_order,[...s.selected_old_modules,...s.targets.map(t=>t.module)]));
  check("dependency graph exact endpoints",same(graph.new_endpoints,s.targets.flatMap(t=>t.endpoints))&&graph.old_native_calls===0);
  const seen=new Set(["Std"]);for(const module of graph.project_order){check("topological dependencies: "+module,graph.edges[module].every(x=>seen.has(x)));seen.add(module);}
  check("retained original Foundation/Prefix only",same(two.selected_old_modules,s.selected_old_modules.slice(0,2))&&two.old_module_builds===0&&two.old_module_replays===0);
  check("alignment then four additional modules exact",align.expected.module===s.selected_old_modules[2]&&same(add.modules.map(x=>x.expected.module),s.selected_old_modules.slice(3)));
  const archives=[{...two.archive,local_file:two.archive.file},align.archive,...add.modules.map(x=>x.archive)];
  for(const a of archives)check("original archive placement: "+a.local_file,cd.get(a.local_file)?.sha===a.git_blob&&cd.get(a.local_file)?.size===a.bytes,{bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob});
  check("five unique archives",new Set(archives.map(x=>x.local_file)).size===5);
  for(const x of[align,...add.modules])check("authentic old standalone descriptor: "+x.expected.module,x.object.bytes>0&&/^[a-f0-9]{64}$/.test(x.object.sha256)&&/^[a-f0-9]{40}$/.test(x.object.git_blob)&&x.trace===null&&x.canonical_replay_key===null&&x.old_builds===0&&x.old_replays===0);
  check("SixSupport partial original retained",add.modules[1].original_cohort_status==="FAILED"&&add.modules[1].cohort_receipt===null);
  check("Final2 old arithmetic accepted originals retained",add.modules.slice(2).every(x=>x.original_cohort_status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&x.cohort_receipt!==null&&x.expected.run_id===51770517340));
  const failure=obj("failure"),fd=d.original_failure;
  check("exact original failure report identity",same(pin(text("failure")),{bytes:fd.bytes,sha256:fd.sha256,git_blob_sha1:fd.git_blob_sha1}));
  check("actual failed run/head/conclusion",failure.original_run.id===fd.run_id&&failure.original_run.head_sha===fd.head&&failure.original_run.conclusion==="failure"&&failure.original_run.status==="completed"&&failure.original_run.run_attempt===1);
  const stages=failure.original_receipts.filter(x=>x.marker.endsWith("_STAGE")).map(x=>x.value);
  check("only first native compile ran",stages.length===1&&stages[0].name==="01-compile"&&stages[0].module===s.targets[0].module&&stages[0].status==="FAILED"&&stages[0].returncode===1);
  check("actual compile receipt time/log binding",stages[0].elapsed_seconds===304.39292926&&stages[0].log_sha256===fd.stage.raw_compiler_log_sha256&&stages[0].timed_out===false);
  check("no target object in actual failed receipt",Object.values(stages[0].object_hashes_before).every(x=>x===null)&&Object.values(stages[0].object_hashes_after).every(x=>x===null));
  check("Small45 truly unattempted/no accepted target",failure.interpretation.second_module_status==="UNATTEMPTED"&&failure.interpretation.accepted_modules.length===0&&failure.interpretation.target_objects_produced===0);
  check("actual failed source pin retained",stages[0].source_hashes_before[s.targets[0].module]===oldS.targets[0].source_sha256&&stages[0].source_hashes_before[s.targets[1].module]===s.targets[1].source_sha256);
  const marker="R95_TWO_SIX_PHYSICAL_STAGE ",emitted=failure.original_job_log.split("\n").filter(x=>x.includes(marker)).map(x=>JSON.parse(x.slice(x.indexOf(marker)+marker.length)));
  check("stored stage matches original emitted log JSON",same(emitted,stages));
  check("original actual diagnostics preserved",["530:4: error:","533:4: error:","536:4: error:","539:4: error:","551:41: error:","557:6: error:","232:34: error:"].every(x=>failure.original_job_log.includes(x)));
  check("rendered excerpt never substituted for raw compiler digest",failure.excerpt_identity.matches_original_stage_sha256===false&&fd.rendered_excerpt.matches_original_stage_sha256===false);
  const prior=obj("prior_review");
  check("authentic completed original control review",prior.reviewed_commit===c.baseline&&prior.checks_failed===0&&same(prior.blockers,[])&&prior.controller.git_blob_sha1===pin(base).git_blob_sha1&&prior.workflow.git_blob_sha1===pin(text("workflow")).git_blob_sha1);
  for(const q of['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','"old_source_object_files_unchanged":14','"native_processes":6','assert scope["status"]=="FROZEN"','VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"'])check("strict preserved control constant/guard: "+q,current.includes(q));
  check("workflow strict1CPU/8GiB/1200s unchanged",text("workflow").includes("ulimit -v 8388608")&&text("workflow").includes("ulimit -t 1200")&&text("workflow").includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
  return{schema:"p196-final2-physical-retry-independent-static-checks-v1",reviewed_commit:c.ref,baseline_commit:c.baseline,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,public_types:types,protected_top_level_blocks:Object.fromEntries(Object.entries(topNew).map(([k,v])=>[k,pin(v)])),protected_native_methods:Object.fromEntries(Object.entries(mn).map(([k,v])=>[k,pin(v)])),original_failure_status:failure.status,original_stage:stages[0],old_descriptor_bindings:[align,...add.modules].map(x=>({module:x.expected.module,source:x.expected.source,object:x.object,archive:x.archive,original_cohort_status:x.original_cohort_status,trace:x.trace,canonical_replay_key:x.canonical_replay_key})),original_input_revalidation:false,artifact_payload_downloads:0,native_executions:0,existing_validator_invocations:0,math_proofs_repeated:0};
}
