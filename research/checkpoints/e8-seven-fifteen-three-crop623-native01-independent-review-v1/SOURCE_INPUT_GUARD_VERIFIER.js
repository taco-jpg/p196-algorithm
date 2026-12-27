(I,G)=>{
 const checks=[];const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));const check=(id,ok,detail)=>{checks.push({check:id,result:ok?"PASS":"FAIL",detail});if(!ok)throw Object.assign(Error(id),{checks});};
 const p=I.packet,sp=I.source_plan,old=I.baseline_frozen_plan,cl=I.closure,outer=I.outer,map=I.crop_map,original=I.original622_map,order=sp.target_order;
 check("original622 exact record count",Object.keys(original).length===622,622);
 check("currentCrop623 exact record count",Object.keys(map).length===623,623);
 for(const [name,rec] of Object.entries(original))check("complete original record preserved "+name,eq(map[name],rec),{module:name,record_sha256:G.textPin(JSON.stringify(rec)).sha256});
 const added=Object.keys(map).filter(n=>!Object.hasOwn(original,n));
 check("only accepted Crop appended",eq(added,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]),added);
 check("all three target modules absent from accepted input",order.every(n=>!Object.hasOwn(map,n)),order);
 check("complete required101 record count",cl.required_count===101&&Object.keys(cl.records).length===101&&cl.required_names.length===101&&new Set(cl.required_names).size===101,{required:cl.required_count,original:cl.original_dependency_count,Crop:cl.accepted_crop_dependency_count});
 for(const name of cl.required_names)check("complete required input record "+name,eq(cl.records[name],map[name]),{source_sha256:map[name]?.source_sha256,object_sha256:map[name]?.object_sha256});
 const acceptedUnion=new Set(),pendingBy={},acceptedBy={},builtin=new Set();
 for(const name of order){
  const acc=new Set(),pending=new Set(),seen=new Set();
  function walk(n){
   if(seen.has(n))return;seen.add(n);
   if(!n.startsWith("P196.")){builtin.add(n);return;}
   if(Object.hasOwn(sp.modules,n)){if(n!==name)pending.add(n);for(const dep of sp.modules[n].imports)walk(dep);}
   else {check("dependency resolves in exact input for "+name+" / "+n,Object.hasOwn(map,n),n);acc.add(n);for(const dep of map[n].imports)walk(dep);}
  }
  walk(name);for(const n of acc)acceptedUnion.add(n);acceptedBy[name]=[...acc].sort();pendingBy[name]=[...pending].sort();
  check("exact accepted closure "+name,eq(acceptedBy[name],[...cl.per_source_accepted_dependency_names[name]].sort()),{count:acc.size});
  check("exact pending ancestors "+name,eq(pendingBy[name],[...cl.exact_pending_ancestors[name]].sort())&&pendingBy[name].every(x=>order.indexOf(x)<order.indexOf(name)),pendingBy[name]);
 }
 check("computed dependency union is exact101",eq([...acceptedUnion].sort(),[...cl.required_names].sort()),{count:acceptedUnion.size,builtin_imports:[...builtin].sort()});
 check("unchanged staged accepted dependency records",eq(I.actual_staging.accepted_dependency_bindings,cl.records)&&I.actual_staging.accepted_dependency_count===101,{count:101});
 check("no external pending module or input union",sp.scope.pending_external_source_dependencies.length===0&&cl.logical_closure_count===104&&outer.scope.other_distinct_input_maps_not_merged===true,{accepted:101,cohort:3,logical:104});
 check("actual admission and freeze remain source only",I.admission.new_accepted_modules===0&&I.admission.new_accepted_endpoints===0&&I.freeze.compiler_invocations===0&&I.freeze.checker_invocations===0&&I.freeze.new_acceptance_claimed===false,{native_result:null});
 check("exact three proof target classifications",Object.keys(sp.modules).length===3&&eq(sp.target_counts,{modules:3,restoration_modules:0,new_proof_modules:3,literal_data_modules:0,printed_endpoints:5,restored_endpoints:0,new_endpoints:5}),sp.target_counts);
 let endpointCount=0;const publicTypes=[];
 for(const row of p.source_rows){
  const text=I.bodies[row.source.git_blob],m=sp.modules[row.module],observed=G.textPin(text);
  check("complete selected source identity "+row.module,eq(observed,row.source)&&m.sha256===row.source.sha256&&m.bytes===row.source.bytes,row.source);
  const imports=[...text.matchAll(/^import\s+([^\r\n]+)$/gm)].map(x=>x[1].trim()),options=[...text.matchAll(/^set_option[^\r\n]+$/gm)].map(x=>x[0]),prints=[...text.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>{const name=x[1].trim();const namespaces=[...text.slice(0,x.index).matchAll(/^namespace ([^\r\n]+)$/gm)].map(y=>y[1].trim());if(namespaces.length!==1)throw Error("unsupported print namespace context");return name.startsWith("NeutralNineCap.")?name:namespaces[0]+"."+name;});
  check("exact imports and options "+row.module,eq(imports,row.imports)&&eq(options,row.options)&&eq(imports,m.imports)&&eq(options,m.options),{imports,options});
  check("exact public endpoint print set "+row.module,eq(prints,row.endpoints)&&eq(m.endpoints,row.endpoints),prints);
  check("unchanged raw source gate policy "+row.module,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(text),{forbidden_raw_tokens:[]});
  check("new source classification "+row.module,m.classification==="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"&&m.definition_only===false&&m.new_mathematical_credit===true,{classification:m.classification});
  for(const x of row.public_types){
   const actual=text.slice(x.start_utf16,x.type_end_utf16).trim();check("complete public type unchanged "+x.name,actual===x.header&&eq(G.textPin(x.header),x.header_pin),{header:x.header,pin:x.header_pin});publicTypes.push({module:row.module,...x});endpointCount++;
  }
  const review=JSON.parse(I.bodies[row.source_review.git_blob]);check("closed source-review report retained "+row.module,review.blockers?.length===0||review.source_changes_requested?.length===0||review.source_change_requested===false,{review:row.source_review,custody:row.source_custody,status:review.status});
 }
 check("exact five public types",endpointCount===5,endpointCount);
 const inherited=new Map([...Object.values(old.modules),...old.evidence,...old.support_files].map(x=>[x.path,x])),changed=new Map(I.actual_changed_files.files.map(x=>[x.path,x]));
 const descriptors=[...Object.values(sp.modules),...sp.evidence,...sp.support_files],classification=[];
 for(const x of descriptors){
  const a=inherited.get(x.path),b=changed.get(x.path),same=a&&a.sha256===x.sha256&&a.bytes===x.bytes,frozen=b&&b.sha256===x.sha256&&b.bytes===x.bytes;
  check("native source checkout obligation "+x.path,!!(same||frozen)&&Number.isInteger(x.bytes)&&x.bytes>=0,{binding:same?"UNCHANGED_EXECUTED_SOURCE_BUNDLE_INPUT":"ROOT_ADMITTED_FROZEN_CHANGED_FILE",sha256:x.sha256,bytes:x.bytes});
  classification.push({path:x.path,sha256:x.sha256,bytes:x.bytes,availability:same?"EXACT_EXECUTED_SOURCE_INPUT":"EXACT_ADMITTED_SOURCE_CHANGE"});
 }
 check("complete all537 native source-plan files accounted",descriptors.length===537&&sp.evidence.length===506&&sp.support_files.length===28,{modules:3,evidence:506,support:28});
 check("original source bundle changes bound",I.actual_changed_files.files.length===55&&I.actual_staging.writes.length===52&&I.freeze.changed_files_sha256===G.textPin(I.actual_changed_files_text).sha256&&I.freeze.staging_review_sha256===G.textPin(I.actual_staging_text).sha256,{changed:55,writes:52});
 for(const role of ["runner","intake","utility"])check("frozen native helper binding "+role,sp[role+"_path"]===old[role+"_path"]&&sp[role+"_sha256"]===old[role+"_sha256"],{path:sp[role+"_path"],sha256:sp[role+"_sha256"]});
 check("frozen native input current validator exact",eq(sp.native_input,outer.accepted_input)&&sp.intake_sha256===outer.proof.intake_sha256,{native_input:sp.native_input,intake_sha256:sp.intake_sha256});
 const paths=new Set(I.sparse.paths.map(x=>x.path));
 const runtime=[outer.wrapper,...Object.values(outer.helpers),outer.proof.source_bundle,...Object.entries(outer.intake_transport).filter(([k,v])=>v&&typeof v==="object").map(([k,v])=>v)];
 for(const d of runtime)check("exact runtime pinned descriptor "+d.path,eq(Object.keys(d).sort(),["bytes","path","sha256"])&&Number.isInteger(d.bytes)&&d.bytes>=0&&/^[a-f0-9]{64}$/.test(d.sha256)&&!d.path.startsWith("/")&&!d.path.split("/").includes(".."),{path:d.path,bytes:d.bytes});
 const wf=I.workflow,w=I.wrapper,u=I.utility,g=I.gate;
 function requireStrings(id,t,ss){check(id,ss.every(s=>t.includes(s)),{required_literals:ss});}
 requireStrings("first attempt and current branch/run validation preserved",w,["assert current[\"run_attempt\"] == 1 and current[\"path\"] == plan[\"workflow_path\"]","assert {str(x[\"id\"]) for x in runs[\"workflow_runs\"]} == {ctx[\"run_id\"]}, \"Prior branch attempt exists\""]);
 requireStrings("bundle source only local fetch and exact tuple guards",w,["installer.git_command(\"native-fetch\", [\"fetch\",\"--no-tags\",\"--no-recurse-submodules\",str(bundle)","assert prerequisites == [BASE] and len(heads) == 1","plan[\"proof\"][\"source_tree\"]","proof_plan.stat().st_size == plan[\"proof\"][\"plan_bytes\"]"]);
 requireStrings("all source and accepted payload digests rechecked",g,["for binding in modules.values():","sha(intake.file_at(payload, binding[\"source\"])) == binding[\"source_sha256\"]","sha(intake.file_at(payload, binding[\"object\"])) == binding[\"object_sha256\"]","assert record[\"completed_targets\"] == order"]);
 requireStrings("strict compilation, replay, imported audit exact",u,["'-DwarningAsError=true'","execute('strict-build-'","execute('official-same-object-replay-'","execute('audit-imported-endpoints-'","target['axioms'] == target['build_axioms']","target['object_unchanged_after_replay'] = sha(obj) == generated[name]"]);
 const targetBody=u.slice(u.indexOf("def run_targets("),u.indexOf("\ndef main("));check("strict then replay then imported audit order",targetBody.indexOf("execute('strict-build-'")<targetBody.indexOf("execute('official-same-object-replay-'")&&targetBody.indexOf("execute('official-same-object-replay-'")<targetBody.indexOf("execute('audit-imported-endpoints-'"),"Three mandatory stages for each target; completed predecessor order is enforced.");
 requireStrings("same accepted input objects never targets",g,["assert item[\"module\"] == name and name not in ready","assert not target.exists() and not intake.file_at(payload, binding[\"object\"]).exists()","existing_pairs_compilation","existing_pairs_replay"]);
 requireStrings("resource ceiling implementation unchanged",u,["os.sched_setaffinity(0, {cpu})","resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))","resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))","def run(name, args, out, env, cwd, wall=1210)"]);
 requireStrings("failure blocks later targets, preserves receipt",u,["record['blocked_targets'] = c['target_order'][index + 1:]","finally: save()","except BaseException as error:"]);
 requireStrings("complete failed or passed gate packaging preserved",w,["INCOMPLETE_GATE_RAW_EVIDENCE_ONLY","No complete gate manifest; preserve raw evidence","PACKER_FAILED_RAW_EVIDENCE_RETAINED","--parent-intake","--source-bundle"]);
 const timeoutMinutes=[...wf.matchAll(/^        timeout-minutes: (\d+)\s*$/gm)].map(m=>Number(m[1]));
 check("workflow step minutes remain within360",timeoutMinutes.reduce((a,x)=>a+x,0)===359&&wf.includes("timeout-minutes: 360"),{steps:timeoutMinutes,total:359,job:360});
 requireStrings("workflow optimization and threads preserved",wf,["PYTHONOPTIMIZE: '0'","LEAN_NUM_THREADS: '1'","cancel-in-progress: false","persist-credentials: false","sparse-checkout-cone-mode: false"]);
 const checkout=wf.match(/uses: actions\/checkout@([a-f0-9]{40})/);check("immutable checkout implementation unchanged",!!checkout&&I.baseline_workflow.includes(checkout[0]),checkout?.[0]);
 const uploads=[...wf.matchAll(/uses: actions\/upload-artifact@([a-f0-9]{40})/g)].map(m=>m[0]);check("both immutable upload actions unchanged",uploads.length===2&&uploads.every(x=>I.baseline_workflow.includes(x)),uploads);
 check("latest Sixth diagnosis is externally qualified, no executable effect",I.sixth_diagnosis.conclusion.concrete_fault.includes("AfterCarry624")&&I.sixth_diagnosis.conclusion.concrete_fault.includes("AfterTail623")&&I.sixth_diagnosis.conclusion.superseded_hypothesis.includes("graft"),{diagnosis:I.sixth_diagnosis_pin,scope:"The historical graft hypothesis is superseded; native3 aliases and every exact current predicate remain unchanged."});
 return {schema:"p196.seven-fifteen-three-native01-independent-input-source-guard-checks.v1",status:"PASS",checks,check_count:checks.length,failures:[],complete_required_records:cl.records,accepted_closure_by_source:acceptedBy,pending_ancestors:pendingBy,public_types:publicTypes,source_bundle_file_availability:classification,actual_source_admission:p.actual_source_admission,current_native_result:null,compiled:false};
}