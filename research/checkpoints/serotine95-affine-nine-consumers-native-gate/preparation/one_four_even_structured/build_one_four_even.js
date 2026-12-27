function buildOneFourEven(I,H,parse,PY,U){
 const G=I.gate,P="preparation/one_four_even_structured",B=I.baseline,files={},checks=[];
 const json=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
 const pin=r=>({commit:r.commit,path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const file=(name,value)=>{if(Object.hasOwn(files,name))throw Error("duplicate generated path "+name);files[name]=typeof value==="string"?value:json(value);};
 const exactRecord=(label,r)=>{const h=H(r.content);check(label+" complete UTF8 pin",r.complete===true&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);check(label+" actual tree path",r.binding?.entry?.sha===r.git_blob&&r.binding?.entry?.type==="blob");};
 const operations={native_actions:0,ref_mutations:0,original_endpoint_actions:0,binary_payload_reads:0,archive_payload_reads:0,original_transcript_parser_invocations:0,accepted_proof_reexecutions:0,scalar_census_invocations:0,intake_invocations:0};
 const counts={new_modules:1,new_endpoints:1,new_stages:3,old_imports:6,old_grafts:111,accepted_exclusions:72};
 const order=["FourEven"];
 check("exact authorized one-module order",U.same(I.order,order)&&U.same(I.targets.map(t=>t.id),order));
 check("exact reviewed thirteen baseline",I.baseline_core==="32772e912f4900c5b3c3b96860ffa14792f24269"&&I.baseline_final==="dbcc64807ebf145c57da2b823517496b1a768985");
 check("actual retired thirteen result",I.retired==="f06e259953c211cb32c4fdd0667a953c95c76665");
 check("actual genuine source final is preparation base",I.base===I.targets[0].review_final&&/^[0-9a-f]{40}$/.test(I.base));
 for(const [name,r]of Object.entries(B))exactRecord("baseline "+name,r);
 for(const [role,r]of Object.entries(I.baseline_control_reports)){
  exactRecord("baseline "+role+" review",r);const v=JSON.parse(r.content);
  check("baseline "+role+" genuine contract",v.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&v.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&v.reviewed_commit===I.baseline_core&&v.new_module_count===13&&v.new_endpoint_count===14&&v.new_native_stages===39&&v.old_module_count===6&&v.checks_failed===0&&v.blockers.length===0);
 }
 exactRecord("actual saved result",I.saved_result);exactRecord("actual saved latch",I.saved_latch);
 const result=JSON.parse(I.saved_result.content),latch=JSON.parse(I.saved_latch.content);
 const selectedModule="P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile";
 const baselineScope=JSON.parse(B["scope.json"].content),baselineProject=JSON.parse(B["PROJECT_CLOSURE.json"].content);
 const newlyAccepted=baselineScope.targets.slice(0,12).map(t=>t.module);
 check("measured saved partition 1277/0",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.checks_passed===1277&&result.checks_failed===0&&result.accepted_module_count===12&&result.accepted_endpoint_count===13&&U.same(result.partition.accepted,newlyAccepted)&&U.same(result.partition.failed,[selectedModule])&&U.same(result.partition.unattempted,[])&&U.same(result.partition.incomplete_unaccepted,[]));
 check("saved result actual run and head",result.identity.run_id===52076345576&&result.identity.job_id===161022534305&&result.identity.head==="121280a017c000da4cc4aa285994e7838b57d05e"&&result.identity.run_attempt===1);
 check("once-only original and parser remain closed",latch.terminal.head===result.identity.head&&latch.terminal.run_id===result.identity.run_id&&latch.terminal.job_id===result.identity.job_id&&latch.terminal.state==="CLOSED"&&latch.terminal.count===1&&latch.parser.state==="CLOSED"&&latch.parser.count===1&&latch.parser.checks_passed===1277&&latch.parser.checks_failed===0&&latch.artifact_payloads.every(a=>a.state==="UNREAD"&&a.requests===0));
 check("latch excludes all twelve accepted modules",U.same(latch.accepted_modules_excluded_from_future_recompilation,newlyAccepted)&&latch.native_rerun_forbidden===true);
 const previousExclusions=JSON.parse(B["BASELINE_BINDINGS.json"].content).actual_accepted_exclusions,known=[...previousExclusions,...newlyAccepted];
 check("measured exclusions sixty plus twelve",previousExclusions.length===60&&known.length===72&&new Set(known).size===72);
 const scope=copy(baselineScope),inventory={schema:JSON.parse(B["FULL_TYPE_INVENTORY.json"].content).schema,new_module_count:1,new_endpoint_count:1,modules:[]},api=[];
 scope.schema="p196-r95-affine-nine-consumers-fixed-one-scope-v1";scope.status="UNFROZEN";
 for(const name of ["source_commit","activation_base","root_control_review","independent_control_review"])scope[name]=null;
 scope.new_module_count=1;scope.new_endpoint_count=1;scope.new_native_stages=3;scope.targets=[];
 for(const [index,t]of I.targets.entries()){
  for(const role of ["source","audit","review","final_receipt"])exactRecord(t.id+" "+role,t[role]);
  const src=t.source.content,audit=t.audit.content,r=JSON.parse(t.review.content),module=r.module,short=module.split(".").at(-1);
  const rows=U.fullAudit(src,audit,module,parse),endpoints=rows.map(x=>x.endpoint),imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),auditImports=[...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  const sourceCommands=[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditCommands=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const publicTypes=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_public_type.trim()])),expandedTypes=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_audit_type.trim()])),rawPublic=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_public_type])),rawAudit=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_audit_type])),args=Object.fromEntries(rows.map(x=>[x.endpoint,x.arguments]));
  check(t.id+" exact full endpoint cardinality",rows.length===1&&U.same(r.endpoints,endpoints));
  check(t.id+" exact reviewed source identity",r.reviewed_commit===t.source.commit&&r.source.commit===t.source.commit&&r.source.path===t.source.path&&r.source.bytes===t.source.bytes&&r.source.sha256===t.source.sha256&&r.source.git_blob_sha1===t.source.git_blob);
  check(t.id+" exact reviewed audit identity",r.audit.commit===t.audit.commit&&r.audit.path===t.audit.path&&r.audit.bytes===t.audit.bytes&&r.audit.sha256===t.audit.sha256&&r.audit.git_blob_sha1===t.audit.git_blob);
  check(t.id+" genuine source review pending native",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check(t.id+" all literal raw types match",U.same(rawPublic,rawAudit));
  check(t.id+" exact native trimmed maps",U.same(publicTypes,expandedTypes)&&U.same(publicTypes,r.full_public_types)&&U.same(expandedTypes,r.full_expanded_types));
  check(t.id+" complete literal caller applications",rows.every(x=>x.application.replace(/\s+/g," ")===[x.endpoint,...x.arguments].join(" ")));
  check(t.id+" explicit caller counts",rows.every(x=>x.arguments.length===13));
  check(t.id+" source namespace and command scope",U.same([...src.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[module])&&U.same([...src.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[module])&&[...src.matchAll(/^#print axioms (.+)$/gm)].every(x=>x.index>src.indexOf("namespace "+module+"\n")&&x.index<src.lastIndexOf("end "+module)));
  const resolved=sourceCommands.map(x=>x.includes(".")?x:module+"."+x);
  check(t.id+" exact axiom endpoints",U.same(resolved,endpoints)&&U.same(auditCommands,endpoints));
  check(t.id+" standalone audit imports only current module",U.same(auditImports,[module]));
  const firstExample=audit.search(/^example\b/m);
  const preamble=audit.slice(0,firstExample);
  check(t.id+" standalone audit namespaces and strict options",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(preamble)&&/^set_option autoImplicit false$/m.test(preamble)&&/^set_option Elab.async false$/m.test(preamble));
  check(t.id+" no added unsafe declarations",!/\b(?:sorry|admit)\b|^\s*(?:axiom|unsafe)\b/m.test(src.replace(/--[^\n]*/g,""))&&!/set_option\s+(?:(?:autoImplicit|Elab\.async)\s+true|warningAsError\s+false)/.test(audit));
  check(t.id+" actual source review final",/^[0-9a-f]{40}$/.test(t.review_final));
  check(t.id+" final carrier preserves complete genuine blob",t.final_report_binding.entry.sha===t.review.git_blob&&t.final_report_binding.entry.size===t.review.bytes);
  const reviewPin={...pin(t.review),local_file:"reviews/"+short+".COMBINED_REVIEW.json"};
  const target={module,endpoints,source_origin_commit:t.source.commit,source_origin_path:t.source.path,source_path:G+"/sources/"+short+".lean.txt",source_bytes:t.source.bytes,source_sha256:t.source.sha256,source_git_blob:t.source.git_blob,audit_origin_commit:t.audit.commit,audit_origin_path:t.audit.path,audit_path:G+"/sources/ImportedAudit"+(index+1)+".lean.txt",audit_bytes:t.audit.bytes,audit_sha256:t.audit.sha256,audit_git_blob:t.audit.git_blob,imports,source_axiom_commands:sourceCommands,audit_axiom_commands:auditCommands,source_axiom_namespace:module,source_axiom_resolved_endpoints:resolved,explicit_imported_types:rows.length,original_source_review:reviewPin,source_or_audit_edited:false};
  scope.targets.push(target);
  inventory.modules.push({module,endpoints,full_public_types:publicTypes,full_expanded_types:expandedTypes,raw_public_types:rawPublic,raw_expanded_types:rawAudit});
  api.push({module,source_origin:pin(t.source),audit_origin:pin(t.audit),source_review:reviewPin,genuine_source_review_final:t.review_final,genuine_source_review_final_receipt:pin(t.final_receipt),source_final_qualification:t.final_qualification??null,author_final:r.reviewed_author_final??r.author_documentary_final??r.candidate_documentation?.final??r.author_receipt_custody?.author_final??null,author_documents:r.reviewed_author_documents??r.candidate_documentation?.commit??null,endpoints,imports,full_public_types:publicTypes,full_expanded_types:expandedTypes,raw_public_types:rawPublic,raw_expanded_types:rawAudit,caller_arguments:args,literal_audit_applications:Object.fromEntries(rows.map(x=>[x.endpoint,x.application])),peer_raw_public_types:r.raw_public_types??null,peer_raw_expanded_types:r.raw_expanded_types??null,raw_type_convention:"Literal interval after theorem/example name and before ':='; byte count is UTF-8. Whitespace in the exact audit application is preserved. Tokenized application equality alone normalizes whitespace.",source_author:r.source_author??"See unchanged genuine report",source_reviewer:r.reviewer??r.source_reviewer??"See unchanged genuine report",preparer_mathematical_reexecution:false});
  file("sources/"+short+".lean.txt",src);file("sources/ImportedAudit"+(index+1)+".lean.txt",audit);file(reviewPin.local_file,t.review.content);
 }
 const modules=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
 check("one exact module and one endpoint",U.same(modules,[selectedModule])&&endpoints.length===1&&new Set(endpoints).size===1);
 check("all seventy-two accepted targets excluded",modules.every(m=>!known.includes(m)));
 const old=baselineProject.old_modules.map(x=>x.module),seen=new Set(old),sameBatch=[];
 for(const t of scope.targets){const deps=t.imports.filter(x=>x.startsWith("P196."));check(t.module+" original-only import closure",deps.every(d=>seen.has(d)));for(const dep of deps)if(!old.includes(dep))sameBatch.push({module:t.module,dependency:dep});seen.add(t.module);}
 check("no new same-batch dependency",sameBatch.length===0);
 check("sole direct Foundation import",U.same(scope.targets[0].imports,["P196.Foundations.LychrelDigitSums"]));
 const project=copy(baselineProject);project.new_module_count=1;project.new_endpoint_count=1;project.new_native_stages=3;project.new_modules=scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=old.concat(modules);project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(x=>x.startsWith("P196."))]));
 check("old six context unchanged",U.same(project.old_modules,baselineProject.old_modules)&&project.old_module_count===6&&project.native_reexecution_of_old===0&&project.unselected_dependencies.length===0);
 check("exact old six module vector",U.same(old,U.assignment(B["prepare_affine_nine_consumers_gate.py"].content,"EXPECTED_OLD_MODULES")));
 check("native full-type inventory schema preserved",inventory.schema==="p196-r95-affine-nine-consumers-full-types-v1");
 file("FULL_TYPE_INVENTORY.json",inventory);file("PROJECT_CLOSURE.json",project);file("scope.json",scope);
 const descriptor=H(U.stable(scope.targets)).sha256;
 const beforeController=B["prepare_affine_nine_consumers_gate.py"].content,controllerPatches=[];
 const add=(before,after,reason)=>{if(before===after)throw Error("empty mutation "+reason);controllerPatches.push({reason,before,after,before_pin:H(before),after_pin:H(after)});};
 const globalFrame=(name,value)=>{
  const re=new RegExp("^"+name+"=(?:\\[[\\s\\S]*?^\\]|\\{[\\s\\S]*?^\\}|\\\"[^\\n]*\\\")\\n","m"),m=re.exec(beforeController);
  if(!m)throw Error("missing global "+name);
  add(m[0],name+"="+JSON.stringify(value,null,1)+"\n","fixed one "+name);
 };
 add('"""Inactive thirteen new modules/full-fourteen successor with six original import-only modules."""','"""Inactive one new module/full-one successor with six original import-only modules."""',"explicit one/full-one cohort");
 globalFrame("EXPECTED_MODULES",modules);globalFrame("EXPECTED_ENDPOINTS",endpoints);globalFrame("TARGET_DESCRIPTOR_SHA",descriptor);
 const inputPins=copy(U.assignment(beforeController,"INPUT_PINS"));
 for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const h=H(files[name]);inputPins[name]={bytes:h.bytes,sha256:h.sha256};}
 globalFrame("INPUT_PINS",inputPins);
 const currentReviewFiles=scope.targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const prior=U.assignment(beforeController,name),first=prior.findIndex(x=>x.startsWith("reviews/"));
  if(first<0)throw Error("missing prior review files");
  const retained=prior.filter(x=>!x.startsWith("reviews/"));retained.splice(first,0,...currentReviewFiles);globalFrame(name,retained);
  check(name+" exact non-review entries retained",U.same(prior.filter(x=>!x.startsWith("reviews/")),retained.filter(x=>!x.startsWith("reviews/"))));
 }

 const literalChanges=[
 ['assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-thirteen-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-one-scope-v1"',"load_scope schema"],
 ['assert scope["new_module_count"]==13 and scope["new_endpoint_count"]==14','assert scope["new_module_count"]==1 and scope["new_endpoint_count"]==1',"load_scope module/full counts"],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==39','assert scope["old_module_count"]==6 and scope["new_native_stages"]==3',"load_scope stages"],
 ['assert review["new_module_count"]==13 and review["new_endpoint_count"]==14','assert review["new_module_count"]==1 and review["new_endpoint_count"]==1',"bind_control_review module/full counts"],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==39','assert review["old_module_count"]==6 and review["new_native_stages"]==3',"bind_control_review stages"],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==13','assert project["old_module_count"]==6 and project["new_module_count"]==1',"preflight module count"],
 ['assert project["new_endpoint_count"]==14 and project["new_native_stages"]==39','assert project["new_endpoint_count"]==1 and project["new_native_stages"]==3',"preflight full/stage counts"],
 ['assert index in (0,1,2,3,4,5,6,7,8,9,10,11,12)','assert index in (0,)',"preflight single-slot guard"],
 ['assert len(self.receipts)==39 and len(self.accepted)==13','assert len(self.receipts)==3 and len(self.accepted)==1',"NativeGate.execute terminal counts"],
 ['"modules":self.accepted,"endpoint_count":14,"explicit_imported_types":14','"modules":self.accepted,"endpoint_count":1,"explicit_imported_types":1',"NativeGate.execute full count"],
 ['"strict_compilations":13,"official_same_object_replays":13,"native_processes":39','"strict_compilations":1,"official_same_object_replays":1,"native_processes":3',"NativeGate.execute process counts"]
 ];
 for(const [a,b,reason]of literalChanges)add(a,b,reason);
 const controller=U.forward(beforeController,controllerPatches),inverse=U.forward(controller,controllerPatches,true);
 check("18 complete literal controller substitutions",controllerPatches.length===18&&inverse===beforeController);
 const beforeRegions=PY(beforeController),afterRegions=PY(controller);
 check("exact Python region/name inventory",beforeRegions.length===35&&U.same(beforeRegions.map(x=>[x.name,x.kind]),afterRegions.map(x=>[x.name,x.kind])));
 const changedNames=["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute"];
 const regions=beforeRegions.map((b,i)=>({name:b.name,kind:b.kind,before:H(b.body),after:H(afterRegions[i].body),unchanged:b.body===afterRegions[i].body}));
 check("only four callables and enclosing class changed",U.same(regions.filter(x=>!x.unchanged).map(x=>x.name),changedNames));
 const nested=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"],callables=regions.filter(x=>x.kind==="def"&&!nested.includes(x.name));
 check("28 unchanged whole callables of 32",callables.length===32&&callables.filter(x=>x.unchanged).length===28);
 check("both process-killing nested closures unchanged",nested.every(n=>regions.find(x=>x.name===n)?.unchanged));
 const wholeFunctionFrames=beforeRegions.filter(x=>changedNames.includes(x.name)&&x.kind==="def").map(b=>({name:b.name,complete_before:b.body,complete_after:afterRegions.find(x=>x.name===b.name).body,before_pin:H(b.body),after_pin:H(afterRegions.find(x=>x.name===b.name).body)}));
 check("four changed complete function frames",wholeFunctionFrames.length===4);

 for(const name of ["restore_original_imports","prepare","NativeGate.stage","NativeGate.direct_dependencies","NativeGate.require_integrity","review_bytes","native_limits","child_limits","collect","main"])check(name+" unchanged complete body",regions.find(x=>x.name===name)?.unchanged);
 check("exact old imports unchanged",U.same(U.assignment(beforeController,"EXPECTED_OLD_MODULES"),U.assignment(controller,"EXPECTED_OLD_MODULES")));
 check("strict Lean flags unchanged",U.same(U.assignment(beforeController,"FLAGS"),U.assignment(controller,"FLAGS"))&&U.same(U.assignment(controller,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 check("resource and original authority guards retained",['CAP=8*1024**3','BUDGET=1200','assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"','assert "LEAN4CHECKER" not in os.environ','assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==111'].every(x=>beforeController.includes(x)&&controller.includes(x)));
 const beforeWorkflow=B["research-serotine95-affine-nine-consumers.yml.txt"].content,workflowPatches=[
 {reason:"workflow title",before:"name: Verify Serotine95 thirteen new affine consumers with fourteen complete endpoints",after:"name: Verify Serotine95 one repaired FourEven module with one complete endpoint"},
 {reason:"preflight label",before:"- name: Check thirteen reviewed modules, fourteen endpoints and six original imports",after:"- name: Check one reviewed module, one endpoint and six original imports"},
 {reason:"native-stage label",before:"- name: Thirteen strict compiles, official same-object replays and fourteen-type imported audits",after:"- name: One strict compile, official same-object replay and one-type imported audit"}
 ].map(x=>({...x,before_pin:H(x.before),after_pin:H(x.after)}));
 const workflow=U.forward(beforeWorkflow,workflowPatches);
 check("three workflow label substitutions and inverse",workflowPatches.length===3&&U.forward(workflow,workflowPatches,true)===beforeWorkflow);
 check("workflow executable bodies exact",beforeWorkflow.split("\n").filter(x=>!/^name:|^\s+- name:/.test(x)).join("\n")===workflow.split("\n").filter(x=>!/^name:|^\s+- name:/.test(x)).join("\n"));
 check("workflow fixed branch and limits retained",['branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]','cancel-in-progress: false','timeout-minutes: 40','ulimit -v 8388608','ulimit -s 65536','ulimit -t 1200','timeout --signal=TERM --kill-after=10s 1200'].every(x=>workflow.includes(x)));
 file("prepare_affine_nine_consumers_gate.py",controller);file("research-serotine95-affine-nine-consumers.yml.txt",workflow);
 const rolePaths={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"},roles={};
 for(const [role,name]of Object.entries(rolePaths))roles[role]={path:G+"/"+name,...H(files[name]??B[name].content)};
 file("CONTROL_REVIEW_CONTRACT.json",{schema:"p196-r95-affine-nine-consumers-control-review-contract-v1",required_schema:"p196-r95-affine-nine-consumers-control-review-v1",required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:null,source_snapshot:null,reviewed_commit_instruction:"Review the actual immutable executable source/control core. Only documentary identity leaves may change in final binding; activation waits current Root plus a separate genuine control review.",new_module_count:1,new_endpoint_count:1,new_native_stages:3,old_module_count:6,target_descriptor_sha256:descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:[],roles});
 file("CONTROL_DELTA.json",{schema:"p196-one-four-even-structured-control-delta-v1",baseline_core:I.baseline_core,baseline_final:I.baseline_final,controller:{before:H(beforeController),after:H(controller),complete_before:beforeController,complete_after:controller,literal_substitutions:controllerPatches,substitution_count:18,forward_exact:true,inverse_exact:true,changed_complete_functions:wholeFunctionFrames},workflow:{before:H(beforeWorkflow),after:H(workflow),complete_before:beforeWorkflow,complete_after:workflow,substitutions:workflowPatches,substitution_count:3,forward_exact:true,inverse_exact:true,executable_bodies_unchanged:true},explicit_runtime_scope_changes:"load_scope, bind_control_review, preflight and NativeGate.execute enforce fixed1/full1/3. The explicit review-slot bound contains only0. No other callable changed.",source_audit_review_copies_unchanged:true});
 file("FUNCTION_BINDINGS.json",{schema:"p196-one-four-even-structured-function-bindings-v1",controller:{before:H(beforeController),after:H(controller),regions,total_regions:35,unchanged_regions:30,whole_callables:32,unchanged_whole_callables:28,nested_closures:2,unchanged_nested_closures:2,changed_whole_functions:wholeFunctionFrames},same_batch_dependency_guard_unchanged:true,restoration_routines_unchanged:true,original_provider_unchanged:true,closed_fixed_review_index_guard:{before:Array.from({length:13},(_,i)=>i),after:[0]}});

 const originalBindings=JSON.parse(B["ORIGINAL_GIT_BINDINGS.json"].content);
 check("111 original graft records retained",originalBindings.grafts.length===111&&originalBindings.original_payload_downloads===0);
 check("whole original-member subtree unchanged",I.context.baseline_original_members.entry.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&I.context.base_original_members.entry.sha===I.context.baseline_original_members.entry.sha);
 check("native workflow absent from inactive base",!I.context.workflows.tree.some(x=>x.path==="research-serotine95-affine-nine-consumers.yml"));
 for(const name of ["lean","tools"])check(name+" base tree unchanged",I.context.base_paths[name].entry.sha===I.context.baseline_paths[name].entry.sha);
 for(const name of I.unchanged_files)check(name+" exact base blob retained",I.context.base_file_paths[name].entry.sha===B[name].git_blob);
 const metadata=new Map(I.metadata.map(x=>[x.sha,x]));
 const chain=(start,target)=>{
  const todo=[[start]],visited=new Set();
  while(todo.length){const p=todo.shift(),s=p.at(-1);if(s===target)return p;if(visited.has(s))continue;visited.add(s);for(const parent of metadata.get(s)?.parents??[])todo.push(p.concat(typeof parent==="string"?parent:parent.sha));}
  return null;
 };
 const ancestors=[...new Set(I.targets.flatMap(t=>[t.source.commit,t.audit.commit,t.review.commit,t.review_final]).concat(I.baseline_core,I.baseline_final,I.retired,I.baseline_control_reports.root.commit,I.baseline_control_reports.independent.commit))],ancestryPaths=[];
 for(const ancestor of ancestors){let path=null;for(const parent of I.planned_core_parents){path=chain(parent,ancestor);if(path)break;}check("actual required ancestry "+ancestor,!!path);ancestryPaths.push({required_ancestor:ancestor,path});}
 check("first core parent is actual preparation base",I.planned_core_parents[0]===I.base&&metadata.get(I.base)?.tree?.sha===I.base_tree);
 const finals=I.targets.map(t=>t.review_final);
 file("SOURCE_API_BINDINGS.json",{schema:"p196-one-four-even-source-api-bindings-v1",targets:api,authorship:"Incoming authored the separately published private-body repair and prepares current controls. R126 independently reviews that source. The preparation copies the exact approved source/audit/report bytes without further editing; source authorship is not represented as independent source discovery.",preparer_source_edit:false,mathematical_review_reexecution:false,selected_import_policy:"Only the unchanged original-six context; the selected module imports Foundation directly.",same_batch_dependencies:sameBatch,existing_completed_audit_import_guard_unchanged:true});
 file("SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json",{schema:"p196-one-four-even-source-review-publications-v1",targets:I.targets.map(t=>({id:t.id,module:JSON.parse(t.review.content).module,source_origin:pin(t.source),audit_origin:pin(t.audit),actual_genuine_report:pin(t.review),actual_final_carrier:t.review_final,actual_final_receipt:pin(t.final_receipt),qualification:t.final_qualification??"Actual sealed source-review final; positive ancestry is authenticated in complete metadata."})),actual_required_ancestry_paths:ancestryPaths,source_final_copy_does_not_substitute_for_actual_ancestry:true});
 file("BASELINE_BINDINGS.json",{schema:"p196-one-four-even-baseline-v1",reviewed_core:I.baseline_core,documentary_final:I.baseline_final,genuine_control:pin(I.baseline_control_reports.independent),genuine_root_control:pin(I.baseline_control_reports.root),genuine_control_final:"5b1916e6f20f1b7578b454f10c95913a2a8c2f06",genuine_root_control_final:"465b379a251bcde2f2fefaa177872c3e0bcaddb9",actual_base:I.base,actual_base_tree:I.base_tree,actual_retired_native_head:I.retired,baseline_native_outcome:result.status,saved_original_result:pin(I.saved_result),saved_original_latch:pin(I.saved_latch),original_member_subtree_unchanged:I.context.base_original_members.entry.sha,unchanged_grafts:111,actual_accepted_exclusions:known,acceptance_count_is_measured_not_predicted:true,current_source_reviews:scope.targets.map(t=>t.original_source_review),baseline_only_approval:true,baseline_control_custody_qualification:"The actual thirteen-module Root report at465b and independent report8862 reviewed core32772. Peer final5b19 is an actual parent of joint Root final465b; activation121280 and retirementf06e are descendants. The original dbcc preparer final remains actual ancestry."});
 file("NATIVE_ATTEMPT_LINEAGE.json",{schema:"p196-one-four-even-native-lineage-v1",prior:JSON.parse(B["NATIVE_ATTEMPT_LINEAGE.json"].content),latest_actual:{retirement:I.retired,result:pin(I.saved_result),latch:pin(I.saved_latch),identity:result.identity,partition:result.partition,accepted_modules:12,accepted_endpoints:13,parser_checks_passed:1277,parser_checks_failed:0,original_state:latch.terminal.state,parser_state:latch.parser.state,artifacts:latch.artifact_payloads},known_accepted_targets_excluded:known,successor:{scope:"one repaired FourEven/full1/3stages",counts,selected:modules,activation:null,outcome:null},accepted_proof_reexecutions:0,original_requests:0,native_actions:0,original_transcript_reparsed:false});
 file("READINESS.json",{schema:"p196-one-four-even-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:descriptor,source_review_count:1,complete_public_type_count:1,old_original_imports:6,old_original_grafts:111,measured_accepted_targets_excluded:72,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0,required_source_review_ancestors:finals,current_control_reviews_must_be_activation_ancestors:true,selected_imports_closed_over_old_six_and_prior_selected_modules:true,same_batch_dependencies:sameBatch,additional_85_import_closure_included:false});
 const baseDir="one-four-even-structured-baseline";
 for(const [name,r]of Object.entries(B))file(baseDir+"/"+name,r.content);
 file(baseDir+"/ROOT_CONTROL_REVIEW.json",I.baseline_control_reports.root.content);file(baseDir+"/INDEPENDENT_CONTROL_REVIEW.json",I.baseline_control_reports.independent.content);
 file(baseDir+"/ACTUAL_FROZEN_SCOPE.json",I.frozen_scope.content);file(baseDir+"/LATEST_ORIGINAL_RESULT.json",I.saved_result.content);file(baseDir+"/LATEST_ORIGINAL_LATCH.json",I.saved_latch.content);
 file(baseDir+"/BASELINE_FINAL_REFERENCES.json",{schema:"p196-one-four-even-baseline-final-references-v1",files:I.baseline_final_references,complete_bodies_read_by_preparer:true,qualified_source_final:I.baseline_final,current_control_carrier:I.baseline_control_reports.root.commit,qualification:"Immutable historical thirteen-module evidence; no current one-module approval and no repeated native/parser/proof execution."});
 file(P+"/ACTUAL_ANCESTRY_INPUTS.json",{schema:"p196-one-four-even-actual-ancestry-inputs-v1",records:I.metadata,required_paths:ancestryPaths,planned_core_parents:I.planned_core_parents,actual_base:I.base,actual_base_tree:I.base_tree,all_records_read_from_git_metadata:true});
 file(P+"/SOURCE_AND_AUDIT_ORDER.json",{schema:"p196-one-four-even-source-audit-order-v1",order:scope.targets.map((t,i)=>({index:i+1,module:t.module,source:t.source_path,audit:t.audit_path,source_origin:t.source_origin_commit,audit_origin:t.audit_origin_commit,source_review:t.original_source_review,full_types:t.explicit_imported_types,endpoints:t.endpoints,imports:t.imports})),same_batch_dependencies:sameBatch,one_compile_replay_full_audit_per_module:true,total_full_types:1});
 const removed=[],desiredSource=new Set(scope.targets.flatMap(t=>[t.source_path.slice(G.length+1),t.audit_path.slice(G.length+1)]));
 for(const e of I.context.base_source_entries)if(e.type==="blob"&&e.path.endsWith(".lean.txt")&&!desiredSource.has("sources/"+e.path))removed.push("sources/"+e.path);
 const desiredReviews=new Set(currentReviewFiles);
 for(const e of I.context.base_review_entries)if(e.type==="blob"&&e.path.endsWith(".COMBINED_REVIEW.json")&&!desiredReviews.has("reviews/"+e.path))removed.push("reviews/"+e.path);
 check("all twelve accepted active source copies removed",newlyAccepted.every(m=>removed.includes("sources/"+m.split(".").at(-1)+".lean.txt")));
 check("all twelve accepted active review copies removed",newlyAccepted.every(m=>removed.includes("reviews/"+m.split(".").at(-1)+".COMBINED_REVIEW.json")));
 check("all obsolete audit slots2to13 removed",Array.from({length:12},(_,i)=>"sources/ImportedAudit"+(i+2)+".lean.txt").every(x=>removed.includes(x)));
 check("exact36 obsolete active source/audit/review paths removed",removed.length===36);
 const currentRepair=I.targets[0],priorRepair=I.repair,rf=priorRepair.exact_frame;
 exactRecord("measured failed FourEven source",priorRepair.old_source);exactRecord("prior unchanged FourEven audit",priorRepair.old_audit);exactRecord("prior FourEven genuine",priorRepair.old_review);
 check("repair exact1225-byte private-body delta",currentRepair.source.bytes-priorRepair.old_source.bytes===1225&&H(rf.after).bytes-H(rf.before).bytes===1225);
 check("repair complete source forward",priorRepair.old_source.content.slice(0,rf.offset)+rf.after+priorRepair.old_source.content.slice(rf.offset+rf.before.length)===currentRepair.source.content);
 check("repair complete source inverse",currentRepair.source.content.slice(0,rf.offset)+rf.before+currentRepair.source.content.slice(rf.offset+rf.after.length)===priorRepair.old_source.content);
 check("repair identical standalone audit",currentRepair.audit.content===priorRepair.old_audit.content);
 const oldDeclarations=parse(priorRepair.old_source.content),newDeclarations=parse(currentRepair.source.content);
 check("all17 declaration names and raw headers unchanged",oldDeclarations.length===17&&U.same(oldDeclarations.map(x=>[x.name,x.kind,x.private,x.raw_type]),newDeclarations.map(x=>[x.name,x.kind,x.private,x.raw_type])));
 const changedDeclarations=oldDeclarations.filter((d,i)=>d.text!==newDeclarations[i].text);
 check("only growing_four_even_third private body changes",changedDeclarations.length===1&&changedDeclarations[0].private===true&&changedDeclarations[0].name==="growing_four_even_third");
 const oldFull=U.fullAudit(priorRepair.old_source.content,priorRepair.old_audit.content,selectedModule,parse),newFull=U.fullAudit(currentRepair.source.content,currentRepair.audit.content,selectedModule,parse);
 check("full public type proof and caller application exact",U.same(oldFull,newFull));
 const priorInventory=JSON.parse(B["FULL_TYPE_INVENTORY.json"].content).modules.find(x=>x.module===selectedModule);
 check("full-type inventory exact from reviewed thirteen",U.same(priorInventory,inventory.modules[0]));
 const failed=result.stages.filter(s=>s.status!=="PASS");
 check("native failure is exactly final FourEven compile",failed.length===1&&failed[0].module===selectedModule&&failed[0].kind==="compile"&&failed[0].returncode===-6);
 check("failed FourEven object absent",failed[0].object_hashes_before[selectedModule]===null&&failed[0].object_hashes_after[selectedModule]===null);
 check("saved failure matches old source digest",failed[0].source_hashes_before[selectedModule]===priorRepair.old_source.sha256&&failed[0].source_hashes_after[selectedModule]===priorRepair.old_source.sha256);
 check("source-specific runtime options unchanged",U.same([...priorRepair.old_source.content.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...currentRepair.source.content.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
 file("SOURCE_STRUCTURED_REPAIR_BINDINGS.json",{schema:"p196-one-four-even-structured-source-repair-v1",failed_source:pin(priorRepair.old_source),current_source:pin(currentRepair.source),current_audit:pin(currentRepair.audit),prior_genuine:pin(priorRepair.old_review),current_genuine:pin(currentRepair.review),current_final:currentRepair.review_final,complete_before:priorRepair.old_source.content,complete_after:currentRepair.source.content,exact_frame:rf,source_forward_inverse:true,changed_private_declaration:changedDeclarations.map(x=>x.name),public_type_proof_and_audit_preserved:true,source_repaired_by:"Incoming; independent genuine source/API review by R126",preparer_source_edit:false,source_authorship_precedes_this_preparation:true,diagnosis:"Saved native result has no declaration-level stack location. The changed proof removes the global simp_all and five-bit product; successful native resolution is not inferred.",runtime_limits_unchanged:true});
 file(P+"/QUALIFICATIONS.json",{schema:"p196-one-four-even-preparation-qualifications-v1",selected_scope:{modules:1,full_endpoints:1,stages:3,old_imports:6,old_grafts:111,accepted_exclusions:72},baseline_scope:"Run52076345576 accepted the first12 modules/full13 and failed only finalFourEven with returncode-6. No accepted proof is selected again.",runtime_delta:"18 exact controller substitutions: six global frames, one documentary module description, and eleven count/schema/index literals inside four complete callable frames. All35 regions are bound;28 of32 whole callables and both nested closures remain exact. Three workflow labels change; executable bodies and limits remain exact.",scope_guard:"Only review slot0 is admitted. Counts require1/full1/3. No other target can enter this prepared scope.",native_pending:"The structural source repair is genuinely reviewed but not native accepted. No source failure location or successful remedy is inferred.",publication:"Core identity is initially null. Root and separate genuine current controls plus actual ancestry are required before Root may activate.",old_preparations:"Current deterministic entry point is preparation/one_four_even_structured/build_one_four_even.js; inherited preparation directories remain historical.",source_review_qualifications:I.targets.map(t=>({id:t.id,final:t.review_final,qualification:t.final_qualification??null})),read_qualifications:I.read_qualifications??[],removed_active_copies:removed,old_native_failure_history_preserved:true,other_nine_preparation_included:false,operations,original196_status:"UNDECIDED"});
 const summary={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
 file("PREPARATION_MANIFEST.json",{schema:"p196-one-four-even-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,counts,target_descriptor_sha256:descriptor,baseline_core:I.baseline_core,baseline_final:I.baseline_final,preparation_evidence_base:I.base,preparation_evidence_tree:I.base_tree,actual_retired_native_head:I.retired,publication_parent:I.planned_core_parents[0],additional_ancestry:I.planned_core_parents.slice(1),known_accepted_targets_excluded:known,actual_prior_accepted_modules:12,actual_prior_accepted_endpoints:13,actual_prior_failed:result.partition.failed,actual_prior_unattempted:result.partition.unattempted,controller_substitutions:18,workflow_substitutions:3,total_regions:35,unchanged_regions:30,whole_callables:32,unchanged_callables:28,nested_closures:2,unchanged_nested_closures:2,old_imports:6,old_grafts:111,source_review_count:1,genuine_source_reports:scope.targets.map(x=>x.original_source_review),current_source_review_final_ancestors:finals,actual_control_ancestry_required_before_activation:true,explicit_order:order,current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,operations,author_checks:summary,serialized_reproduction:P+"/REPRODUCTION.json",generated_file_pins:P+"/GENERATED_FILE_PINS.json",input_manifest:P+"/INPUTS_MANIFEST.json",source_authorship:api.map(x=>({module:x.module,author:x.source_author,source_reviewer:x.source_reviewer})),selected_imports_closed_over_old_six_and_prior_selected_modules:true,prior_publication_receipts_remain_in_baseline_ancestry:true,inherited_current_named_receipts_are_historical_until_binding:true,current_readback_receipts_published_after_core:true,all_selected_audit_namespaces_checked:true,original196_status:"UNDECIDED"});
 file("CHECKPOINT.md","# Isolated FourEven continuation\n\nThe saved run52076345576 result is1277/0: the first12 modules and13 complete endpoints were accepted; finalFourEven failed compilation with returncode-6 and no object. All72 known accepted modules are excluded from this continuation. Original terminal and parser remain closed once, and all new artifact payloads remain unread.\n\nOnly the distinct structured FourEven source is selected: one module, one complete thirteen-caller endpoint, three native stages, the existing six original import-only modules, and111 unchanged grafts. The new private proof body preserves all17 headers, the other16 declarations, the complete public proof/type, every branch/cut and the exact audit. It changes no runtime limit, and a successful repair is not inferred from source review.\n\nThe controller has18 exact substitutions and complete forward/inverse frames. Four count/schema/index callable frames change;28 of32 whole callables and both process-control closures remain byte-exact. The closed index guard contains only0. Three workflow labels change; every executable body, old restoration, process limit and official checker operation is unchanged.\n\nThis packet is UNFROZEN and requires actual Root and separate genuine current-control approval before Root-owned activation. No accepted proof, original parser, payload, native process or ref operation is performed by this preparation. The separate future nine-module work is outside this one-module scope. P196 remains UNDECIDED.\n");
 const frames=[];
 for(const [name,after]of Object.entries(files)){
  if(!name.endsWith(".json")||name.startsWith(baseDir+"/")||name.startsWith(P+"/")||!B[name])continue;
  const oldRecord=I.base_documents[name]??B[name],before=oldRecord.content;if(before===after)continue;
  const a=JSON.parse(before),b=JSON.parse(after);
  const changes=U.semanticChanges(a,b).map(x=>({path:x.path,before_present:x.before!==undefined,after_present:x.after!==undefined,before:x.before===undefined?null:x.before,after:x.after===undefined?null:x.after}));
  frames.push({path:name,before_origin:pin(oldRecord),before_pin:H(before),after_pin:H(after),complete_before:before,complete_after:after,changed_json_leaves:changes});
 }
 file("METADATA_DELTA.json",{schema:"p196-one-four-even-metadata-delta-v1",actual_base:I.base,frames,complete_frames:true,metadata_only:true,missing_keys_encoded_explicitly:true});
 file("AUTHOR_CHECKS.json",{schema:"p196-one-four-even-author-checks-v1",...summary,checks,operations,original196_status:"UNDECIDED"});
 return{files,removed,checks,...summary,descriptor,counts,generated_file_count:Object.keys(files).length,ancestry_paths:ancestryPaths};
}
