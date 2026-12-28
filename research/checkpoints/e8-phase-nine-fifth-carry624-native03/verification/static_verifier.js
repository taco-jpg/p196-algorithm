function verifyNative03(input,H,G){
 const rows=[],check=(name,ok,detail)=>{rows.push({check:name,result:ok?"PASS":"FAIL",detail});if(!ok){const e=Error(name);e.detail=detail;e.checks=rows;throw e;}};
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const txt=k=>{if(typeof input.bodies[k]!=="string")throw Error("missing input "+k);return input.bodies[k];},j=k=>JSON.parse(txt(k));
 const samePin=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 for(const [k,p]of Object.entries(input.pins))check("complete ordinary input "+k,samePin(G.textPin(txt(k)),p),p);
 const c=j("config"),o=j("outer"),old=j("baseline_outer"),p=j("frozen_plan"),oldp=j("baseline_frozen_plan"),inv=j("inverse"),api=j("api"),rt=j("runtime"),bind=j("bindings"),ad=j("actual_admission");
 const target=c.target_order[0],rec=p.modules[target],source=txt("source"),dep=j("source_dependencies"),req=j("required104"),historical=j("historical_required104"),map=j("input_map"),staging=j("staging");
 check("actual admission source-only authority",ad.status==="PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE03_CONTROL_REVIEW"&&eq(ad.source,c.actual_source.source)&&eq(ad.source_plan,c.actual_source.source_plan)&&eq(ad.source_genuine,c.actual_source.source_genuine),{status:ad.status,source:ad.source});
 check("executed baseline is failed source02 with successful restore",c.baseline.conclusion==="failure"&&c.baseline.restore_succeeded&&c.baseline.strict_source02_failed&&ad.native_baseline.candidate===c.baseline.commit&&ad.native_baseline.run===c.baseline.run,{baseline:c.baseline});
 check("failure evidence retained ordinary only",txt("source_strict_failure").includes("no goals to be solved")&&txt("source_strict_failure").includes("EightBulkPhaseNineFifthPredecessorBound")&&j("baseline_terminal").run.id===c.baseline.run,{terminal:input.pins.baseline_terminal,strict_failure:input.pins.source_strict_failure,ownlog_reacquired:false});
 for(const key of ["schema","repository","cohort_id","binding_status","pending_bindings","accepted_input","runtime_artifact","limits","intake_transport"])check("unchanged outer "+key,eq(o[key],old[key]),{value:o[key]});
 check("current branch and runtime workflow path",o.branch===c.branch&&o.workflow_path===c.workflow&&eq(o.scope.dispatch,{branch:c.branch,workflow:c.workflow,attempt:1,activation_owner:"ROOT"}),{branch:o.branch,workflow:o.workflow_path});
 const changedProof=new Set(["source_commit","source_tree","plan_path","plan_sha256","plan_bytes","source_bundle"]);
 for(const key of Object.keys(old.proof).filter(k=>!changedProof.has(k)))check("unchanged proof control "+key,eq(o.proof[key],old.proof[key]),{value:o.proof[key]});
 check("current exact LOCAL tuple",o.proof.source_commit===c.actual_source.commit&&o.proof.source_tree===c.actual_source.tree&&o.proof.plan_path===c.actual_source.source_plan_path&&o.proof.plan_sha256===c.actual_source.source_plan.sha256&&o.proof.plan_bytes===c.actual_source.source_plan.bytes,{proof:o.proof,LOCAL_remote_GETs:0});
 check("direct current bundle alias",eq(o.proof.source_bundle,{path:c.control_directory+"/assets/phase_nine_fifth_carry624_source.bundle",sha256:c.actual_source.bundle.sha256,bytes:c.actual_source.bundle.bytes}),o.proof.source_bundle);
 check("same kernel compiler checker utility identities",o.proof.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&o.proof.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&p.runner_sha256===o.proof.controller_sha256&&p.intake_sha256===o.proof.intake_sha256&&p.utility_sha256===o.proof.utility_sha256,{compiler:o.proof.compiler_sha256,checker:o.proof.checker_sha256,gate:o.proof.controller_sha256});
 check("frozen target cohort exactly1/2",eq(p.target_order,c.target_order)&&Object.keys(p.modules).length===1&&rec.endpoints.length===2&&eq(p.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:2,restored_endpoints:0,new_endpoints:2})&&eq(p.target_order,oldp.target_order),p.target_counts);
 check("same frozen resource ceilings",eq(p.limits,oldp.limits)&&eq(p.limits,o.limits.original_proof_stage_limits)&&eq(p.limits,{cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true}),p.limits);
 check("frozen source exact admitted repaired body",rec.sha256===c.actual_source.source.sha256&&rec.bytes===c.actual_source.source.bytes&&samePin(G.textPin(source),c.actual_source.source),rec);
 check("current target path and record propagated",eq(o.scope.mathematical_sources,[{...rec,git_blob:c.actual_source.source.git_blob,source_status:"SOURCE_REVIEWED_UNCOMPILED"}]),o.scope.mathematical_sources);
 check("same accepted direct import",eq(rec.imports,["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"])&&eq(rec.imports,oldp.modules[target].imports)&&source.includes("import P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"),rec.imports);
 check("source preflight raw-token policy passes",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source),{source:input.pins.source,policy_unchanged:true});
 for(const option of c.source_options)check("exact source option "+option,source.includes(option)&&rec.options.includes(option),{option});
 for(const pt of c.actual_source.public_types)check("exact current public type "+pt.name,source.includes(pt.header)&&samePin(G.textPin(pt.header),pt.pin)&&j("source_api").public_types.some(x=>eq(x,pt)),{name:pt.name,pin:pt.pin,header:pt.header});
 check("two exact printed endpoints",eq(rec.endpoints,c.actual_source.public_types.map(t=>t.name))&&eq(source.split("\n").filter(l=>l.startsWith("#print ")),rec.endpoints.map(name=>"#print axioms "+name.split(".").at(-1))),{endpoints:rec.endpoints,prints_are_within_original_namespace:true});
 check("current genuine reused without math rerun",j("source_genuine").compiled===false&&(j("source_genuine").source_corrections===0||eq(j("source_genuine").source_corrections,[]))&&eq(o.scope.source_review_roles[0].review,c.actual_source.source_genuine),{review:c.actual_source.source_genuine});
 check("input forest remains exactly624",Object.keys(map).length===624&&eq(p.native_input,o.accepted_input)&&eq(j("freeze").actual_input,o.accepted_input)&&eq(j("input_pack_receipt").accepted_input,o.accepted_input),o.accepted_input);
 check("current complete104 closure",req.count===104&&Object.keys(req.records).length===104&&eq(req.target_order,c.target_order)&&dep.accepted_record_count===104&&dep.pending_provider_count===0,{count:req.count,pending:dep.pending_provider_modules});
 const names=Object.keys(req.records).sort(),seen=new Set(),external=new Set();
 function visit(m){if(seen.has(m))return;if(!map[m]){external.add(m);return;}seen.add(m);for(const i of map[m].imports||[])visit(i);}
 for(const m of rec.imports)visit(m);
 check("transitive closure derives exact104",eq([...seen].sort(),names)&&eq(req.per_target[target],names),{names,external:[...external].sort()});
 for(const m of names){
   const r=req.records[m];
   check("whole accepted input record "+m,eq(r,map[m]),{module:m,source_sha256:r.source_sha256,object_sha256:r.object_sha256});
   check("historical container whole record "+m,eq(r,historical.records[m]),{module:m});
   check("source dependency whole record "+m,eq(r,dep.complete_accepted_records[m]),{module:m});
   check("actual staging whole record "+m,eq(r,staging.accepted_dependency_bindings[m]),{module:m});
 }
 check("historical Sixth annotation qualified externally",o.scope.historical_required_container_qualification===c.historical_required_container_qualification&&eq(o.scope.current_required_accepted_records,{path:c.checkpoint+"/input/CURRENT_REQUIRED_104.json",...c.required104})&&!names.some(n=>n.endsWith("SixthProfile")),{historical:c.historical_required104,current:c.required104});
 const oldRows=j("baseline_runtime").entries,newRows=rt.entries;
 check("runtime selector inventory exactly98",newRows.length===98&&new Set(newRows.map(r=>r.path)).size===98&&rt.count===98&&eq(rt.counts,{new_ordinary:8,new_opaque_source_alias:1,inherited_fixed_parent:89}),rt.counts);
 const wf=txt("workflow"),oldwf=txt("baseline_workflow");
 const sparse=wf.match(/          sparse-checkout: \|\n([\s\S]*?)\n\n      - name:/);
 check("sparse block present",!!sparse,{workflow:input.pins.workflow});
 const selectors=sparse[1].trim().split("\n").map(x=>x.trim().replace(/^\//,""));
 check("all sparse selectors exactly current consumers",eq([...selectors].sort(),newRows.map(x=>x.path).sort())&&selectors.length===98,{selector_count:selectors.length});
 const oldToNew=s=>s.replaceAll("e8_phase_nine_fifth_carry624_native02_v1","e8_phase_nine_fifth_carry624_native03_v1").replaceAll("e8-hosted-phase-nine-fifth-carry624-02","e8-hosted-phase-nine-fifth-carry624-03");
 const inherited=new Map(bind.inherited_runtime.map(r=>[r.path,r]));
 for(const row of newRows){
  check("runtime regular identity "+row.path,row.entry.type==="blob"&&row.entry.mode==="100644"&&row.entry.sha===row.pin.git_blob&&row.entry.size===row.pin.bytes&&/^[a-f0-9]{64}$/.test(row.pin.sha256),{pin:row.pin,kind:row.kind});
  const oldrow=oldRows.find(r=>oldToNew(r.path)===row.path);
  check("runtime exact path correspondence "+row.path,!!oldrow,{baseline_path:oldrow?.path,current_path:row.path});
  if(inherited.has(row.path))check("runtime inherited fixed-parent match "+row.path,inherited.get(row.path).entry.sha===row.pin.git_blob&&inherited.get(row.path).entry.size===row.pin.bytes,{root:c.fixed_parent.tree});
  check("runtime opaque read exclusion "+row.path,row.body_read===!/\.(?:bin|bundle)$/.test(row.path),{body_read:row.body_read});
 }
 const currentByPath=new Map(newRows.map(r=>[r.path,r]));
 for(const d of [o.wrapper,...Object.values(o.helpers),o.intake_transport.parts_manifest,o.intake_transport.delta_parts_manifest,o.intake_transport.original_delta_pack_receipt,o.intake_transport.inventory,o.proof.source_bundle]){
   const r=currentByPath.get(d.path);check("runtime consumed descriptor "+d.path,!!r&&r.pin.sha256===d.sha256&&r.pin.bytes===d.bytes,{descriptor:d});
 }
 for(const generated of rt.generated_files)check("generated archive precedes common "+generated.path,generated.before_common===true&&!!currentByPath.get(generated.producer.path)&&!!currentByPath.get(generated.source_manifest.path)&&!currentByPath.has(generated.path),generated);
 check("no old native02 active execution paths",![o.wrapper.path,...Object.values(o.helpers).map(x=>x.path),o.proof.source_bundle.path,o.workflow_path].some(s=>s.includes("e8_phase_nine_fifth_carry624_native02_v1")||s.includes("e8-hosted-phase-nine-fifth-carry624-02"))&&!wf.includes("e8_phase_nine_fifth_carry624_native02_v1")&&!wf.includes("e8-hosted-phase-nine-fifth-carry624-02"),{old_controls_historical_only:true});
 let f=JSON.parse(txt("baseline_outer"));
 for(const g of inv.outer_groups){
  const ps=g.path.split("."),last=ps.pop();let v=f;for(const s of ps)v=v[s];
  check("JSON forward precondition "+g.path,Object.prototype.hasOwnProperty.call(v,last)===g.before_exists&&(!g.before_exists||eq(v[last],g.before)),{path:g.path});
  v[last]=JSON.parse(JSON.stringify(g.after));
 }
 check("whole JSON forward exact",JSON.stringify(f,null,2)+"\n"===txt("outer"),{groups:inv.outer_groups.length});
 for(const g of [...inv.outer_groups].reverse()){const ps=g.path.split("."),last=ps.pop();let v=f;for(const s of ps)v=v[s];check("JSON reverse precondition "+g.path,eq(v[last],g.after),{path:g.path});if(g.before_exists)v[last]=JSON.parse(JSON.stringify(g.before));else delete v[last];}
 check("whole JSON inverse exact",JSON.stringify(f,null,2)+"\n"===txt("baseline_outer"),{groups:inv.outer_groups.length});
 let w=oldwf;
 for(const g of inv.workflow_groups){check("workflow exact group input "+g.before,samePin(G.textPin(w),g.before_pin)&&w.split(g.before).length-1===g.occurrences,{occurrences:g.occurrences});w=w.split(g.before).join(g.after);check("workflow exact group output "+g.after,samePin(G.textPin(w),g.after_pin),g.after_pin);}
 check("whole workflow forward exact",w===wf,{groups:inv.workflow_groups.length,regions:inv.workflow_groups.reduce((a,g)=>a+g.occurrences,0)});
 for(const g of [...inv.workflow_groups].reverse())w=w.split(g.after).join(g.before);
 check("whole workflow inverse exact",w===oldwf,inv.old_workflow);
 check("workflow binds current plan digest",wf.includes("WRAPPER_PLAN_SHA256: '"+G.textPin(txt("outer")).sha256+"'"),input.pins.outer);
 const budgets=[...wf.matchAll(/^\s+timeout-minutes: (\d+)$/gm)].map(m=>+m[1]);
 check("unchanged workflow stage and job budgets",budgets[0]===360&&budgets.slice(1).reduce((a,b)=>a+b,0)===359&&eq(budgets,[...oldwf.matchAll(/^\s+timeout-minutes: (\d+)$/gm)].map(m=>+m[1])),budgets);
 for(const literal of ["persist-credentials: false","sparse-checkout-cone-mode: false","fetch-depth: 1","PYTHONOPTIMIZE: '0'","LEAN_NUM_THREADS: '1'","assert os.environ['GITHUB_RUN_ATTEMPT']=='1'","test \"$GATE_OUTCOME\" = success","test \"$PACKAGE_OUTCOME\" = success","test \"$ARCHIVE_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success"])
 check("workflow preserved guard "+literal,wf.includes(literal)&&oldwf.includes(literal),{literal});
 const fm={wrapper:"baseline_wrapper",packer:"packer",assembler:"assembler",restore:"transport",diagnostic:"diagnostic"};
 let total=0;
 for(const group of api.function_API.groups){
  const body=txt(fm[group.file]);check("unchanged complete executable "+group.file,samePin(G.textPin(body),group.current_source)&&samePin(group.current_source,group.baseline_source),group.current_source);
  const actual=[...body.matchAll(/^def\s+([A-Za-z_][A-Za-z_0-9]*)\s*\(/gm)];
  check("complete top-level definitions "+group.file,actual.length===group.definition_count&&eq(actual.map(x=>x[1]),group.definitions.map(x=>x.name)),{count:actual.length});
  for(let i=0;i<group.definitions.length;i++){const d=group.definitions[i],text=body.slice(actual[i].index,i+1<actual.length?actual[i+1].index:body.length);check("whole function identical "+group.file+"."+d.name,text===d.current.text&&text===d.baseline.text&&samePin(G.textPin(text),d.current.pin)&&d.header_unchanged&&d.whole_bytes_unchanged,{pin:d.current.pin,header:d.current.header});for(const side of ["baseline","current"]){const span=d[side];check("exact signature substring "+group.file+"."+d.name+" "+side,span.start_utf16===actual[i].index&&span.header_end_utf16===span.start_utf16+span.header.length&&span.header_end_utf16<=span.end_utf16&&span.end_utf16===span.start_utf16+span.text.length&&body.slice(span.start_utf16,span.header_end_utf16)===span.header&&span.header.startsWith("def "+d.name+"(")&&span.header.endsWith(":")&&!span.header.includes("\n")&&(group.file!=="wrapper"||d.name!=="alarm"||span.header==="def alarm(signum, frame):"),{side,start_utf16:span.start_utf16,header_end_utf16:span.header_end_utf16,header:span.header});}total++;}
 }
 check("all65 executable bodies and headers unchanged",total===65&&api.function_API.changed===0&&api.function_API.whole_unchanged===65,{total});
 for(let i=0;i<api.workflow_python_blocks.current.length;i++){const b=api.workflow_python_blocks.baseline[i],n=api.workflow_python_blocks.current[i];check("complete workflow Python block "+i,wf.slice(n.start_utf16,n.end_utf16)===n.text&&oldwf.slice(b.start_utf16,b.end_utf16)===b.text&&n.text===oldToNew(b.text)&&samePin(G.textPin(n.text),n.pin),{baseline:b.pin,current:n.pin});}
 check("pinned gate utility validator and historical sibling unchanged",samePin(G.textPin(txt("gate")),c.current_helpers.gate)&&samePin(G.textPin(txt("utility")),c.current_helpers.utility)&&p.intake_sha256===G.textPin(txt("input_validator")).sha256&&p.phase_nine_fifth_carry624_staging.source_control_installations.some(x=>x.role==="mandatory_historical_after622"&&x.path==="research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py"&&x.sha256===G.textPin(txt("historical_validator")).sha256),{gate:c.current_helpers.gate,utility:c.current_helpers.utility});
 for(const install of p.phase_nine_fifth_carry624_staging.source_control_installations)check("frozen restoration helper staged "+install.role,staging.writes.some(w=>w.path===install.path&&w.sha256===install.sha256&&w.bytes===install.bytes),install);
 check("source plan and target are staged exact",staging.writes.some(w=>w.path===rec.path&&w.sha256===rec.sha256&&w.bytes===rec.bytes)&&staging.source_input_plan_sha256===c.actual_source.source_plan.sha256,{target:rec.path,plan:c.actual_source.source_plan});
 check("actual changed-file inventory covers same staged hashes",staging.writes.every(w=>j("source_changed").files.some(f=>f.path===w.path&&f.sha256===w.sha256&&f.bytes===w.bytes)),{staging:staging.writes.length,changed:j("source_changed").files.length});
 const ow=j("original_whole");
 check("original381 complete audit reused",ow.status==="PASS"&&ow.check_count===425&&ow.file_count===381&&ow.recursive.truncated===false&&ow.recursive.tree.filter(x=>x.type==="blob").length===381&&ow.original_downloads===0&&ow.opaque_body_reads===0,{whole:input.pins.original_whole,files:381});
 check("root original subtree exact",ow.graft===c.original_source.subtree.sha&&ow.prefix===c.original_source.subtree.path&&ow.recursive.sha===ow.graft&&bind.actual_source_origins.some(r=>r.path===ow.prefix&&r.entry.type==="tree"&&r.entry.sha===ow.graft),{path:ow.prefix,sha:ow.graft});
 for(const row of ow.checks)check("reused root original audit "+(row.name||row.check||JSON.stringify(row)),row.pass===true||row.result==="PASS",{root_authority:input.pins.original_whole});
 for(const node of bind.nodes)check("complete canonical existing node "+node.sha,G.treeHash(node.entries)===node.sha,{entries:node.entries.length});
 const nodeMap=new Map(bind.nodes.map(n=>[n.sha,n]));
 for(const group of [bind.baseline_runtime,bind.inherited_runtime])for(const b of group){let root=group===bind.baseline_runtime?c.baseline.tree:c.fixed_parent.tree;const comps=b.path.split("/");let valid=true;for(let i=0;i<comps.length;i++){const e=nodeMap.get(root)?.entries.find(e=>e.path===comps[i]);if(!e){valid=false;break;}if(i<comps.length-1&&e.type!=="tree"){valid=false;break;}root=e.sha;}check("fresh full canonical leaf "+(group===bind.baseline_runtime?"executed ":"parent ")+b.path,valid&&root===b.pin.git_blob,{pin:b.pin});}
 check("source03 producer log unrequested; originals and collector log consumed",c.original_source.producer.ownlog==="UNREQUESTED_UNNECESSARY"&&o.scope.original_preparation.own_log==="UNREQUESTED_UNNECESSARY"&&c.original_source.collector.ownlog==="CONSUMED_FOREVER"&&c.original_source.original_archives_consumed_forever&&c.original_source.collector_ownlog_consumed_forever&&c.original_source.producer_ownlog_unrequested_unnecessary&&c.baseline.saved_original_log_consumed,{producer:c.original_source.producer.ownlog,collector:c.original_source.collector.ownlog});
 check("no protected acquisitions or runtime actions",c.author_actions.original_requests===0&&c.author_actions.opaque_body_reads===0&&c.author_actions.LOCAL_remote_GETs===0&&c.author_actions.ref_writes===0&&c.author_actions.runtime_actions===0,c.author_actions);
 check("no current proof acceptance or map union",c.native_result===null&&!c.current_target_compiled&&!c.current_target_accepted&&!c.map_union&&o.scope.actual_native_result===null&&o.scope.new_targets_verified===0&&o.scope.new_gate_invoked===false,{current_result:null,accepted_proofs_replayed:false});
 return {schema:"p196.e8.fifth-carry624-native03.static-checks.v1",status:"PASS",check_count:rows.length,failed_checks:0,checks:rows,counts:{functions:65,JSON_groups:inv.outer_groups.length,workflow_groups:inv.workflow_groups.length,workflow_regions:inv.workflow_groups.reduce((a,g)=>a+g.occurrences,0),runtime_leaves:98,accepted_dependencies:104,new_targets:1,new_endpoints:2},compiler_invocations:0,checker_invocations:0,original_requests:0,opaque_body_reads:0,LOCAL_remote_GETs:0,ref_actions:0};
}
