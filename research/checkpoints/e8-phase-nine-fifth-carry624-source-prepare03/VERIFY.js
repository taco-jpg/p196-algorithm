function verifyFifthSource03Preparation(I, texts, H, G){
 const C=[],checks=(name,ok,detail={})=>{C.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const get=k=>{const p=I.refs[k];if(!p)throw Error("ref "+k);const t=texts[p.git_blob];checks("full body "+k,typeof t==="string"&&eq(G.textPin(t),p),p);return t;};
 const js=k=>JSON.parse(get(k)),driver=get("driver"),wf=get("workflow"),oldDriver=get("baseline_driver"),oldWf=get("baseline_workflow");
 const outer=js("outer"),plan=js("proof_plan"),stat=js("static"),desc=js("descriptor");
 const oldOuter=js("baseline_outer"),oldPlan=js("baseline_proof_plan"),oldStat=js("baseline_static"),oldDesc=js("baseline_descriptor");
 const inv=js("inverse"),api=js("control_api"),src=get("target_source"),srcApi=js("target_api"),packet=js("target_packet"),sinv=js("target_inverse"),draft=get("target_draft");
 const peer=js("source_review"),pc=js("source_checks"),custody=js("source_custody");
 const input=js("input_map"),complete=js("input_dependencies"),inputRoot=js("input_root"),inputReceipt=js("input_receipt"),inputPlan=js("input_plan"),originalPlan=js("original_localcolumns_plan");
 const ids=I.ids,sourcePin=I.refs.target_source;
 function applyText(t,gs,back){
  for(const g of back?[...gs].reverse():gs){
   const a=back?g.new_text:g.old_text,b=back?g.old_text:g.new_text,ps=back?g.new_offsets_utf16:g.old_offsets_utf16;
   checks("exact transform count "+g.label,ps.length===g.count);
   for(const at of [...ps].reverse()){checks("exact transform region "+g.label,t.slice(at,at+a.length)===a,{offset_utf16:at,reverse:!!back});t=t.slice(0,at)+b+t.slice(at+a.length);}
  }return t;
 }
 for(const[k,old,cur]of[["driver",oldDriver,driver],["workflow",oldWf,wf]]){
  checks("complete forward "+k,applyText(old,inv.text[k].groups,false)===cur);
  checks("complete inverse "+k,applyText(cur,inv.text[k].groups,true)===old);
 }
 for(const[k,d]of Object.entries(inv.json)){
  const a=JSON.parse(texts[d.old_pin.git_blob]),b=JSON.parse(texts[d.new_pin.git_blob]);
  function applyJson(v,back){const x=JSON.parse(JSON.stringify(v));for(const g of back?[...d.groups].reverse():d.groups){
   const p=back?g.new_present:g.old_present,value=back?g.new_value:g.old_value;
   checks("JSON root before "+k+" "+g.key,Object.hasOwn(x,g.key)===p&&(!p||eq(x[g.key],value)),{reverse:!!back});
   const np=back?g.old_present:g.new_present,nv=back?g.old_value:g.new_value;
   if(np)x[g.key]=nv;else delete x[g.key];
  }
  const keys=back?d.old_key_order:d.new_key_order;
  checks("JSON exact keys "+k,eq(Object.keys(x).sort(),[...keys].sort()));
  return Object.fromEntries(keys.map(q=>[q,x[q]]));
  }
  checks("JSON forward bytes "+k,JSON.stringify(applyJson(a,false),null,2)+"\n"===texts[d.new_pin.git_blob]);
  checks("JSON reverse bytes "+k,JSON.stringify(applyJson(b,true),null,2)+"\n"===texts[d.old_pin.git_blob]);
 }
 function functions(t){const mm=[...t.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return mm.map((x,i)=>({name:x[1],text:t.slice(x.index,i+1<mm.length?mm[i+1].index:t.length)}));}
 const bf=functions(oldDriver),nf=functions(driver),changed=[];
 checks("all 42 top-level functions",bf.length===42&&nf.length===42);
 for(let i=0;i<bf.length;i++){const a=bf[i],b=nf[i];checks("function identity "+a.name,a.name===b.name);checks("signature "+a.name,a.text.split("\n")[0]===b.text.split("\n")[0]);checks("API full before "+a.name,api.functions[i].before.text===a.text);checks("API full after "+a.name,api.functions[i].after.text===b.text);if(a.text!==b.text)changed.push(a.name);}
 checks("two bounded changed functions",eq(changed,["common","validate_primitive_plan"]));
 checks("40 whole functions unchanged",api.functions.filter(f=>f.whole_unchanged).length===40);
 for(const f of api.functions)for(const k of["before","after"]){const d=f[k],t=k==="before"?oldDriver:driver;checks("complete API signature containment "+f.name+" "+k,d.start_utf16<=d.header_start_utf16&&d.header_start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16&&t.slice(d.start_utf16,d.end_utf16)===d.text&&t.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&eq(G.textPin(d.text),d.pin)&&eq(G.textPin(d.header),d.header_pin));}
 checks("pinned exact keys and zero permitted",bf.find(f=>f.name==="pinned").text===nf.find(f=>f.name==="pinned").text&&/set\(binding\) == \{"path", "sha256", "bytes"\}/.test(nf.find(f=>f.name==="pinned").text)&&/>= 0/.test(nf.find(f=>f.name==="pinned").text));
 checks("source preparation caps unchanged",eq(outer.limits,oldOuter.limits)&&eq(outer.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}));
 checks("native limits unchanged",eq(plan.limits,oldPlan.limits)&&plan.limits.proof_action_cpu_seconds===1200&&plan.limits.proof_action_wall_seconds===1210);
 checks("compiler checker identities unchanged",eq(plan.runtime,oldPlan.runtime)&&plan.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&plan.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 for(const k of["helpers","artifacts","source","original_intake","accepted_input","limits"])checks("unchanged outer "+k,eq(outer[k],oldOuter[k]));
 checks("FIRST branch workflow identities",outer.branch===ids.branch&&outer.workflow_path===ids.workflow&&wf.includes("branches: ["+ids.branch+"]")&&wf.includes("refs/heads/"+ids.branch));
 checks("plan runner exact",outer.runner.path===ids.CI+"/hosted_primitive_two_prepare.py"&&outer.runner.sha256===I.refs.driver.sha256&&outer.runner.bytes===I.refs.driver.bytes);
 checks("workflow exact outer digest",wf.includes(I.refs.outer.sha256)&&!wf.includes(I.refs.baseline_outer.sha256));
 checks("all retained workflow actions pins",eq([...wf.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]),[...oldWf.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1])));
 checks("workflow limits unchanged",eq([...wf.matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1]),[...oldWf.matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1])));
 checks("FIRST attempt and no cancellation",driver.includes('GITHUB_RUN_ATTEMPT") == "1"')&&wf.includes("cancel-in-progress: false"));
 const ps=wf.split("\n").filter(l=>/^            \//.test(l)).map(l=>l.trim().slice(1));
 checks("129 exact distinct selectors",ps.length===129&&new Set(ps).size===129&&eq(ps,I.checkout_paths));
 checks("no historical incorrect Carry selector",!ps.some(p=>p.includes("AfterCarry624")));
 for(const p of ps)checks("runtime path selected by exact inherited-or-additive binding "+p,!!I.runtime_leaves[p]&&I.runtime_leaves[p].type==="blob"&&I.runtime_leaves[p].mode==="100644",I.runtime_leaves[p]||{});
 for(const f of stat.maintenance_files){const p=ids.CI+"/"+f.path,l=I.runtime_leaves[p];checks("new maintenance included "+p,ps.includes(p)&&l.sha===I.maintenance[f.path].git_blob&&eq(f,oldStat.maintenance_files.find(q=>q.path===f.path)));}
 checks("20 closed bundle files",stat.bundle_file_count===20&&stat.bundle_files.length===20&&stat.input_checkpoint_prefix===ids.CP);
 let bundleBytes=0;
 for(const f of I.bundle_files){const p=ids.CP+"/bundle/"+f.path,t=texts[f.pin.git_blob];checks("bundle exact "+f.path,typeof t==="string"&&eq(G.textPin(t),f.pin));const q=stat.bundle_files.find(x=>x.path==="bundle/"+f.path);checks("bundle manifest "+f.path,q?.sha256===f.pin.sha256&&q?.bytes===f.pin.bytes);checks("bundle checkout "+f.path,ps.includes(p)&&I.runtime_leaves[p].sha===f.pin.git_blob);bundleBytes+=f.pin.bytes;}
 checks("bundle byte total",stat.bundle_bytes===bundleBytes);
 checks("source descriptor and exact root source",eq(desc.target_order,[ids.module])&&desc.targets.length===1&&eq({git_blob:desc.targets[0].git_blob,sha256:desc.targets[0].sha256,bytes:desc.targets[0].bytes},sourcePin));
 checks("no source freeze or native result",desc.actual_source_freeze===null&&desc.native_result===null&&desc.targets[0].actual_acceptance===false);
 checks("two endpoint counts",[plan.target_counts.printed_endpoints,plan.target_counts.new_endpoints,plan.scope.printed_endpoints,desc.scope.endpoint_count,outer.staging.printed_endpoints].every(x=>x===2)&&eq(plan.scope.endpoint_counts,[2]));
 checks("sole source correct",eq(plan.target_order,[ids.module])&&eq(Object.keys(plan.modules),[ids.module])&&eq(plan.modules[ids.module].imports,["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"]));
 checks("exact raw source imports",eq([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),plan.modules[ids.module].imports));
 checks("exact source options",eq([...src.matchAll(/^set_option .+$/gm)].map(m=>m[0]),plan.modules[ids.module].options));
 checks("strict forbidden tokens absent",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src));
 const prints=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:ids.source_namespace+"."+x[1]);
 checks("two exact prints",eq(prints,plan.modules[ids.module].endpoints));
 checks("complete same public headers",eq(srcApi.public_types,peer.public_types)&&eq(srcApi.public_types,packet.public_types)&&eq(srcApi.public_types.map(x=>x.header),desc.targets[0].intended_types.map(x=>x.source_header)));
 for(const b of srcApi.public_type_bindings)checks("current complete public header "+b.name,src.slice(b.start_utf16,b.end_utf16)===b.header&&b.end_utf16<=b.declaration_end_utf16&&eq(G.textPin(b.header),b.header_pin));
 checks("bare current packet source and separate path",eq(packet.source,sourcePin)&&packet.source_path===plan.modules[ids.module].path&&eq(Object.keys(packet.source).sort(),["bytes","git_blob","sha256"]));
 checks("source03 frozen repair scope",packet.scope.source_change_regions===1&&packet.scope.unchanged_headers===8&&packet.scope.unchanged_public_types===2&&packet.scope.complete_accepted_records===104&&packet.scope.input_union===false);
 checks("no repair compilation assertion",packet.native.compiled===false&&packet.native.accepted===false&&packet.native.source_preparation===null&&packet.native.source_freeze===null);
 for(const d of srcApi.own_declarations)checks("exact own source declaration "+d.name,src.slice(d.start_utf16,d.end_utf16)===d.text&&src.split(d.header).length===2&&eq(G.textPin(d.text),d.pin));
 checks("eight declarations and two public",srcApi.own_declarations.length===8&&srcApi.public_types.length===2&&srcApi.own_declarations.filter(x=>!x.private).length===2);
 checks("exact preserved failed source",eq(sinv.failed_source,I.refs.target_draft)&&eq(sinv.current_source,sourcePin)&&sinv.group_count===1&&sinv.groups.length===1&&sinv.compiled===false);
 let v=applyText(draft,sinv.groups,false);checks("complete failed-to-repaired source",v===src);
 checks("complete repair inverse",applyText(src,sinv.groups,true)===draft);
 checks("preserved public statement imports options",sinv.public_statements_changed===false&&sinv.imports_options_prints_changed===false&&sinv.accepted_supplier_sources_changed===false);
 checks("exact independent source03 review schema",peer.schema==="p196.e8-fifth-predecessor-repair03-genuine-source-review.v1"&&peer.status==="PASS_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED"&&peer.reviewer==="/root/frontier_audit"&&eq(peer.source,sourcePin));
 checks("exact current independent checks",pc.schema==="p196.fifth-source03-genuine-checks.v1"&&pc.status==="PASS_SOURCE_REVIEW_ONLY_UNCOMPILED"&&pc.check_count===509&&pc.checks.length===509&&pc.checks.every(x=>x.result==="PASS")&&eq(pc.failed,[])&&peer.check_count===509&&peer.failed_checks===0);
 checks("no source corrections or acceptance",eq(peer.source_corrections,[])&&eq(peer.metadata_corrections,[])&&peer.compiled===false&&peer.new_native_acceptance===null&&peer.new_accepted_modules===0&&peer.new_accepted_endpoints===0&&eq(peer.blockers,[]));
 for(const k of ["original_requests","opaque_body_reads","local_remote_gets","compiler_invocations","accepted_proof_replays","ref_writes","runtime_actions"])checks("independent peer zero action "+k,peer.actions[k]===0);
 checks("source repair peer exact bindings",eq(peer.source_packet,I.refs.target_packet)&&eq(peer.source_api,I.refs.target_api)&&eq(peer.source_inverse,I.refs.target_inverse)&&eq(peer.failed_source,I.refs.target_draft)&&eq(peer.exact_strict_log,packet.exact_strict_log)&&eq(peer.saved_original_raw,packet.saved_original_raw)&&eq(peer.dependencies,packet.dependencies)&&eq(peer.root_delta,packet.root_delta)&&eq(peer.metadata_inverses,packet.metadata_inverses));
 checks("fresh published source peer binding",peer.fresh_source_binding.parent.commit===ids.parent&&peer.fresh_source_binding.parent.tree===ids.parent_tree&&peer.fresh_source_binding.path===ids.source_path&&eq(packet.parent,peer.fresh_source_binding.parent));
 checks("source review pin in every current input",eq(desc.current_source_review,I.refs.source_review)&&eq(desc.current_source_checks,I.refs.source_checks)&&outer.staging.source_review.git_blob===I.refs.source_review.git_blob&&outer.staging.source_checks.git_blob===I.refs.source_checks.git_blob&&outer.staging.source_custody.git_blob===I.refs.source_custody.git_blob);
 checks("complete current source custody",custody.schema==="p196.fifth-source03-genuine-full-custody.v1"&&custody.status==="CLOSED_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED"&&eq(custody.source,sourcePin)&&eq(custody.review,I.refs.source_review)&&eq(custody.checks,I.refs.source_checks)&&eq(custody.source_packet,I.refs.target_packet)&&eq(custody.source_api,I.refs.target_api)&&eq(custody.dependencies,packet.dependencies)&&custody.fixed_parent.commit===ids.parent&&custody.fixed_parent.tree===ids.parent_tree&&custody.published_source_path===ids.source_path&&custody.compiled===false&&custody.native_result===null);
 checks("exact source03 packet/API/inverse descriptors",eq(desc.source_packet,I.refs.target_packet)&&eq(desc.source_api,I.refs.target_api)&&eq(desc.source_inverse,I.refs.target_inverse));
 const fixedFields=(object,rows,label)=>{for(const [key,value]of rows)checks("runtime current predicate "+label+"."+key,eq(object[key],value));};
 fixedFields(packet.scope,[["source_modules",1],["public_endpoints",2],["own_declarations",8],["private_helpers",6],["unchanged_headers",8],["unchanged_public_types",2],["source_change_regions",1],["complete_accepted_records",104],["original_records",102],["accepted_tail_records",1],["accepted_carry_records",1],["full_input_records",624],["accepted_supplier_source_files",13],["complete_supplier_spans",53],["input_union",false],["separate_accepted_sixth_context_imported",false]],"packet.scope");
 fixedFields(packet.native,[["compiled",false],["accepted",false],["source_freeze",null],["source_bundle",null],["source_preparation",null],["native_result",null],["new_accepted_modules",0],["new_accepted_endpoints",0]],"packet.native");
 fixedFields(custody,[["check_count",509],["author_reproduction_count",263],["findings",12],["full_payload_count",13],["total_bytes",754322],["source_changes_requested",[]],["metadata_changes_requested",[]],["blockers",[]],["original_requests",0],["opaque_body_reads",0],["local_remote_gets",0],["compiler_invocations",0],["ref_writes",0],["runtime_actions",0]],"custody");
 fixedFields(peer,[["own_declarations",8],["unchanged_headers",8],["public_endpoints",2],["accepted_dependencies",104],["pending_providers",0],["complete_supplier_sources",13],["complete_supplier_spans",53]],"peer");
 checks("exact complete selected source guard",driver.split(get("source_schema_guard")).length===2);
 const dep=js("target_dependencies");
 checks("current dependency source binding",eq(dep.source,sourcePin)&&dep.accepted_record_count===104&&dep.original_record_count===102&&dep.accepted_tail_count===1&&dep.accepted_carry_count===1&&dep.logical_count_including_target===105&&dep.pending_provider_count===0&&dep.input_map_union===false);
 checks("all complete repair dependencies equal inherited accepted104",eq(dep.complete_accepted_records,complete.records));
 checks("exact Carry624 map count",Object.keys(input).length===624&&Object.keys(complete.records).length===104&&complete.count===104);
 checks("actual input pins",outer.accepted_input.modules_sha256===I.refs.input_map.sha256&&outer.accepted_input.intake_receipt_sha256===I.refs.input_receipt.sha256&&outer.accepted_input.source_plan_sha256===I.refs.input_plan.sha256);
 checks("all fixed accepted map records retained",eq(plan.native_input,outer.accepted_input)&&eq(inputRoot.actual_input.map,I.refs.input_map)&&eq(complete.input,outer.accepted_input));
 const names=new Set();function visit(m){if(names.has(m))return;checks("accepted import exists "+m,!!input[m]);names.add(m);for(const c of input[m].imports)if(c.startsWith("P196."))visit(c);}
 for(const m of plan.modules[ids.module].imports)visit(m);
 checks("recursive closure exactly 104",names.size===104&&eq([...names].sort(),Object.keys(complete.records).sort())&&eq([...names].sort(),desc.targets[0].required_project_dependency_names));
 for(const m of names)checks("entire accepted record "+m,eq(input[m],complete.records[m]));
 checks("no pending or accepted target repeated",!input[ids.module]&&desc.scope.pending_external_source_dependencies.length===0&&plan.scope.pending_external_source_dependencies.length===0&&eq(desc.targets[0].pending_same_cohort,[]));
 checks("historical Sixth exclusion preserved",inputRoot.excluded==="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"&&driver.includes('admission["excluded"] ==\n         "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"'));
 const sourceTexts={};for(const f of srcApi.complete_supplier_source_files){
  const t=texts[f.pin.git_blob];checks("accepted complete supplier "+f.module,typeof t==="string"&&eq(G.textPin(t),f.pin)&&input[f.module].source_sha256===f.pin.sha256);sourceTexts[f.module]=t;
 }
 for(const sp of srcApi.complete_consumed_supplier_spans)checks("complete consumed supplier span "+sp.module+" "+sp.name,sourceTexts[sp.module].slice(sp.start_utf16,sp.end_utf16)===sp.text&&sourceTexts[sp.module].split(sp.text).length===2&&eq(G.textPin(sp.text),sp.pin));
 const aliases=srcApi.complete_consumed_supplier_spans.filter(x=>x.kind==="macro");checks("exact inherited aliases",aliases.length===14&&srcApi.inherited_private_alias_count===14&&srcApi.new_private_alias_count===0);
 for(const a of aliases){const nn=[...a.text.matchAll(/`([A-Za-z0-9_.]+)/g)].map(x=>x[1]);checks("private alias supplier "+a.name,nn.length===2&&!!sourceTexts[nn[0]]&&new RegExp("^private (?:theorem|def) "+nn[1].split(".").pop()+"\\b","m").test(sourceTexts[nn[0]]));}
 const stage=plan[ids.staging_key],staging=outer.staging;
 checks("current staging count scope",stage.endpoint_counts[0]===2&&stage.accepted_dependency_count===104&&eq(stage.accepted_dependency_names,[...names].sort())&&staging.per_source_project_dependency_counts[ids.module]===104);
 checks("original465 evidence full dictionaries",originalPlan.evidence.length===465&&eq(plan.evidence.slice(0,465),originalPlan.evidence));
 for(let i=0;i<465;i++)checks("unchanged original evidence "+i,eq(plan.evidence[i],originalPlan.evidence[i]));
 checks("original21 support full dictionaries",originalPlan.support_files.length===21&&eq(plan.support_files.slice(0,21),originalPlan.support_files));
 for(let i=0;i<21;i++)checks("unchanged original support "+i,eq(plan.support_files[i],originalPlan.support_files[i]));
 checks("exact21 additional evidence",staging.evidence_copies.length===18&&staging.actual_metadata.length===3&&plan.evidence.length===486);
 checks("exact8 unchanged source controls",eq(staging.source_control_bindings,oldOuter.staging.source_control_bindings)&&plan.support_files.length===29);
 checks("exact23 data31 total writes",staging.fresh_write_count===31&&staging.evidence_copies.length+staging.actual_metadata.length+2===23&&staging.source_control_bindings.length===8);
 checks("no map union or proof replay",plan.source_restoration_policy.no_accepted_pair_recompiled_or_replayed===true&&plan.source_restoration_policy.no_union_with_Core624_Crop623_Native9625_or_other_input===true&&plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false);
 for(const f of I.inherited_ordinary_files){const t=texts[f.pin.git_blob];checks("unchanged inherited ordinary file "+f.path,typeof t==="string"&&eq(G.textPin(t),f.pin)&&I.runtime_leaves[f.path].sha===f.pin.git_blob);}
 checks("fixed ROOT154 parent",I.parent.sha==="bafd50813c98dc45be5f1ec3d965a9d683d4f244"&&I.parent.tree.sha==="18490e832e9ece25e49e5e725e2aaecd65888eff");
 checks("successful executed source02 baseline",inv.baseline.head==="cd35385c23ada666d1059b0d923af0a01e9e227c"&&inv.baseline.run===52213058260&&inv.baseline.job===161461203104&&inv.baseline.status==="SUCCESS");
 return {schema:"p196.e8-fifth-source03-preparation-static-checks.v1",status:"PASS_CONTROL_AND_INPUT_SOURCE_ONLY_UNINVOKED",count:C.length,checks:C,target_count:1,endpoint_count:2,accepted_dependencies:104,new_source:sourcePin,compiled:false,actions:{compiler:0,replay:0,intake:0,original:0,opaque:0,ref:0}};
}
