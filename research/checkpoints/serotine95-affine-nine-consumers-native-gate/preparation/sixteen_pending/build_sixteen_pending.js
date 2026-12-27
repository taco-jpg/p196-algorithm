function buildSixteenPending(I,H,parse,PY,U){
 const G=I.gate,P="preparation/sixteen_pending",B=I.baseline,files={},checks=[];
 const json=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
 const pin=r=>({commit:r.commit,path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const file=(name,value)=>{if(Object.hasOwn(files,name))throw Error("duplicate generated path "+name);files[name]=typeof value==="string"?value:json(value);};
 const exactRecord=(label,r)=>{const h=H(r.content);check(label+" complete UTF8 pin",r.complete===true&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);check(label+" actual tree path",r.binding?.entry?.sha===r.git_blob&&r.binding?.entry?.type==="blob");};
 const operations={native_actions:0,ref_mutations:0,original_endpoint_actions:0,binary_payload_reads:0,archive_payload_reads:0,original_transcript_parser_invocations:0,accepted_proof_reexecutions:0,scalar_census_invocations:0,intake_invocations:0};
 const counts={new_modules:16,new_endpoints:17,new_stages:48,old_imports:6,old_grafts:111,accepted_exclusions:58};
 const order=["137","6139","31614","13160","392","13169","394","689","1911","1912","369","6139selected","13169width7","13169threepred","TwoFive","FourEven"];
 check("exact authorized order",U.same(I.order,order)&&U.same(I.targets.map(t=>t.id),order));
 check("exact actual reviewed baseline",I.baseline_core==="c03a5bf5af0ea5adebbd7e3604bb07bbb1d8a7e9"&&I.baseline_final==="62b17e584f5d51a1d6ef310ebc0ef80969d35e90");
 check("actual retired native result",I.retired==="af78b258b7b06b8c5fda732fdcf06a2cefb52a25");
 check("exact genuine repair base",I.base==="3153ceb776a19c6b4611c61280db0ae5b3fb8026");
 for(const [name,r]of Object.entries(B))exactRecord("baseline "+name,r);
 for(const [role,r]of Object.entries(I.baseline_control_reports)){
  exactRecord("baseline "+role+" review",r);const v=JSON.parse(r.content);
  check("baseline "+role+" genuine contract",v.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&v.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&v.reviewed_commit===I.baseline_core&&v.new_module_count===5&&v.new_endpoint_count===5&&v.new_native_stages===15&&v.old_module_count===6&&v.checks_failed===0&&v.blockers.length===0);
 }
 exactRecord("actual saved result",I.saved_result);exactRecord("actual saved latch",I.saved_latch);
 const result=JSON.parse(I.saved_result.content),latch=JSON.parse(I.saved_latch.content);
 const newlyAccepted=["P196.Actual196NongrowthAdjacency.Actual196WidthPositiveClock","P196.Actual196NongrowthAdjacency.TwoSixteenElevenObstruction","P196.Actual196NongrowthAdjacency.ElevenThreeNineIncomingProfile"];
 check("measured saved partition 370/0",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.checks_passed===370&&result.checks_failed===0&&result.accepted_module_count===3&&result.accepted_endpoint_count===3&&U.same(result.partition.accepted,newlyAccepted)&&U.same(result.partition.failed,["P196.Actual196NongrowthAdjacency.TwoFiveUpperEvenIncomingProfile"])&&U.same(result.partition.unattempted,["P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile"])&&U.same(result.partition.incomplete_unaccepted,[]));
 check("once-only original and parser remain closed",latch.identity.run_id===52064159950&&latch.identity.job_id===160983808895&&latch.identity.head==="99bab87ef28ebeb3cb5a8ff5d45224033efd0296"&&latch.terminal.state==="CLOSED1"&&latch.terminal.requests===1&&latch.parser.state==="CLOSED1"&&latch.parser.invocations===1&&latch.artifacts.every(a=>a.state==="UNREAD0"&&a.payload_requests===0));
 const previousExclusions=JSON.parse(B["BASELINE_BINDINGS.json"].content).actual_accepted_exclusions,known=[...previousExclusions,...newlyAccepted];
 check("measured exclusions 55 plus 3",previousExclusions.length===55&&known.length===58&&new Set(known).size===58);
 const baselineScope=JSON.parse(B["scope.json"].content),baselineProject=JSON.parse(B["PROJECT_CLOSURE.json"].content),scope=copy(baselineScope),inventory={schema:JSON.parse(B["FULL_TYPE_INVENTORY.json"].content).schema,new_module_count:16,new_endpoint_count:17,modules:[]},api=[];
 scope.schema="p196-r95-affine-nine-consumers-fixed-sixteen-scope-v1";scope.status="UNFROZEN";
 for(const name of ["source_commit","activation_base","root_control_review","independent_control_review"])scope[name]=null;
 scope.new_module_count=16;scope.new_endpoint_count=17;scope.new_native_stages=48;scope.targets=[];
 for(const [index,t]of I.targets.entries()){
  for(const role of ["source","audit","review"])exactRecord(t.id+" "+role,t[role]);
  const src=t.source.content,audit=t.audit.content,r=JSON.parse(t.review.content),module=r.module,short=module.split(".").at(-1);
  const rows=U.fullAudit(src,audit,module,parse),endpoints=rows.map(x=>x.endpoint),imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),auditImports=[...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  const sourceCommands=[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditCommands=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const publicTypes=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_public_type.trim()])),expandedTypes=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_audit_type.trim()])),rawPublic=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_public_type])),rawAudit=Object.fromEntries(rows.map(x=>[x.endpoint,x.raw_audit_type])),args=Object.fromEntries(rows.map(x=>[x.endpoint,x.arguments]));
  check(t.id+" exact full endpoint cardinality",rows.length===(t.id==="392"?2:1)&&U.same(r.endpoints,endpoints));
  check(t.id+" exact reviewed source identity",r.reviewed_commit===t.source.commit&&r.source.commit===t.source.commit&&r.source.path===t.source.path&&r.source.bytes===t.source.bytes&&r.source.sha256===t.source.sha256&&r.source.git_blob_sha1===t.source.git_blob);
  check(t.id+" exact reviewed audit identity",r.audit.commit===t.audit.commit&&r.audit.path===t.audit.path&&r.audit.bytes===t.audit.bytes&&r.audit.sha256===t.audit.sha256&&r.audit.git_blob_sha1===t.audit.git_blob);
  check(t.id+" genuine source review pending native",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check(t.id+" all literal raw types match",U.same(rawPublic,rawAudit));
  check(t.id+" exact native trimmed maps",U.same(publicTypes,expandedTypes)&&U.same(publicTypes,r.full_public_types)&&U.same(expandedTypes,r.full_expanded_types));
  check(t.id+" complete literal caller applications",rows.every(x=>x.application.replace(/\s+/g," ")===[x.endpoint,...x.arguments].join(" ")));
  check(t.id+" explicit caller counts",rows.every(x=>x.arguments.length===(["TwoFive","FourEven"].includes(t.id)?13:9)));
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
  api.push({module,source_origin:pin(t.source),audit_origin:pin(t.audit),source_review:reviewPin,genuine_source_review_final:t.review_final,source_final_qualification:t.final_qualification??null,author_final:r.reviewed_author_final??r.candidate_documentation?.final??r.author_receipt_custody?.author_final??null,author_documents:r.reviewed_author_documents??r.candidate_documentation?.commit??null,endpoints,imports,full_public_types:publicTypes,full_expanded_types:expandedTypes,raw_public_types:rawPublic,raw_expanded_types:rawAudit,caller_arguments:args,literal_audit_applications:Object.fromEntries(rows.map(x=>[x.endpoint,x.application])),peer_raw_public_types:r.raw_public_types??null,peer_raw_expanded_types:r.raw_expanded_types??null,raw_type_convention:"Literal interval after theorem/example name and before ':='; byte count is UTF-8. Whitespace in the exact audit application is preserved. Tokenized application equality alone normalizes whitespace.",source_author:r.source_author??"See unchanged genuine report",source_reviewer:r.reviewer??r.source_reviewer??"See unchanged genuine report",preparer_mathematical_reexecution:false});
  file("sources/"+short+".lean.txt",src);file("sources/ImportedAudit"+(index+1)+".lean.txt",audit);file(reviewPin.local_file,t.review.content);
 }
 const modules=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
 check("16 unique modules and 17 unique endpoints",modules.length===16&&new Set(modules).size===16&&endpoints.length===17&&new Set(endpoints).size===17);
 check("all 58 accepted targets excluded",modules.every(m=>!known.includes(m)));
 check("104 and 101713 remain outside selection",modules.every(m=>!/(?:TenEightFourObstruction|TenSeventeenThirteenObstruction)$/.test(m)));
 const old=baselineProject.old_modules.map(x=>x.module),seen=new Set(old),sameBatch=[];
 for(const t of scope.targets){const deps=t.imports.filter(x=>x.startsWith("P196."));check(t.module+" topological import closure",deps.every(d=>seen.has(d)));for(const dep of deps)if(!old.includes(dep))sameBatch.push({module:t.module,dependency:dep});seen.add(t.module);}
 check("exact eight selected dependency edges",sameBatch.length===8);
 check("only existing Foundation and Global direct old imports",scope.targets.flatMap(t=>t.imports.filter(x=>old.includes(x))).every(x=>x==="P196.Foundations.LychrelDigitSums"||x==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"));
 const project=copy(baselineProject);project.new_module_count=16;project.new_endpoint_count=17;project.new_native_stages=48;project.new_modules=scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=old.concat(modules);project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(x=>x.startsWith("P196."))]));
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
  add(m[0],name+"="+JSON.stringify(value,null,1)+"\n","fixed sixteen "+name);
 };
 add('"""Inactive five new modules/full-five successor with six original import-only modules."""','"""Inactive sixteen new modules/full-seventeen successor with six original import-only modules."""',"explicit sixteen/full-seventeen cohort");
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
 ['assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-five-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-sixteen-scope-v1"',"load_scope schema"],
 ['assert scope["new_module_count"]==5 and scope["new_endpoint_count"]==5','assert scope["new_module_count"]==16 and scope["new_endpoint_count"]==17',"load_scope module/full counts"],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==15','assert scope["old_module_count"]==6 and scope["new_native_stages"]==48',"load_scope stages"],
 ['assert review["new_module_count"]==5 and review["new_endpoint_count"]==5','assert review["new_module_count"]==16 and review["new_endpoint_count"]==17',"bind_control_review module/full counts"],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==15','assert review["old_module_count"]==6 and review["new_native_stages"]==48',"bind_control_review stages"],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==5','assert project["old_module_count"]==6 and project["new_module_count"]==16',"preflight module count"],
 ['assert project["new_endpoint_count"]==5 and project["new_native_stages"]==15','assert project["new_endpoint_count"]==17 and project["new_native_stages"]==48',"preflight full/stage counts"],
 ['assert index in (0,1,2,3,4)','assert index in (0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)',"preflight closed sixteen-slot guard"],
 ['assert len(self.receipts)==15 and len(self.accepted)==5','assert len(self.receipts)==48 and len(self.accepted)==16',"NativeGate.execute terminal counts"],
 ['"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5','"modules":self.accepted,"endpoint_count":17,"explicit_imported_types":17',"NativeGate.execute full count"],
 ['"strict_compilations":5,"official_same_object_replays":5,"native_processes":15','"strict_compilations":16,"official_same_object_replays":16,"native_processes":48',"NativeGate.execute process counts"]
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
 {reason:"workflow title",before:"name: Verify Serotine95 five new affine consumers with five complete endpoints",after:"name: Verify Serotine95 sixteen new affine consumers with seventeen complete endpoints"},
 {reason:"preflight label",before:"- name: Check five reviewed modules, five endpoints and six original imports",after:"- name: Check sixteen reviewed modules, seventeen endpoints and six original imports"},
 {reason:"native-stage label",before:"- name: Five strict compiles, official same-object replays and five-type imported audits",after:"- name: Sixteen strict compiles, official same-object replays and seventeen-type imported audits"}
 ].map(x=>({...x,before_pin:H(x.before),after_pin:H(x.after)}));
 const workflow=U.forward(beforeWorkflow,workflowPatches);
 check("three workflow label substitutions and inverse",workflowPatches.length===3&&U.forward(workflow,workflowPatches,true)===beforeWorkflow);
 check("workflow executable bodies exact",beforeWorkflow.split("\n").filter(x=>!/^name:|^\s+- name:/.test(x)).join("\n")===workflow.split("\n").filter(x=>!/^name:|^\s+- name:/.test(x)).join("\n"));
 check("workflow fixed branch and limits retained",['branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]','cancel-in-progress: false','timeout-minutes: 40','ulimit -v 8388608','ulimit -s 65536','ulimit -t 1200','timeout --signal=TERM --kill-after=10s 1200'].every(x=>workflow.includes(x)));
 file("prepare_affine_nine_consumers_gate.py",controller);file("research-serotine95-affine-nine-consumers.yml.txt",workflow);
 const rolePaths={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"},roles={};
 for(const [role,name]of Object.entries(rolePaths))roles[role]={path:G+"/"+name,...H(files[name]??B[name].content)};
 file("CONTROL_REVIEW_CONTRACT.json",{schema:"p196-r95-affine-nine-consumers-control-review-contract-v1",required_schema:"p196-r95-affine-nine-consumers-control-review-v1",required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:null,source_snapshot:null,reviewed_commit_instruction:"Review the actual immutable executable source/control core. Only documentary identity leaves may change in final binding; activation waits current Root plus a separate genuine control review.",new_module_count:16,new_endpoint_count:17,new_native_stages:48,old_module_count:6,target_descriptor_sha256:descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:[],roles});
 file("CONTROL_DELTA.json",{schema:"p196-sixteen-pending-control-delta-v1",baseline_core:I.baseline_core,baseline_final:I.baseline_final,controller:{before:H(beforeController),after:H(controller),complete_before:beforeController,complete_after:controller,literal_substitutions:controllerPatches,substitution_count:18,forward_exact:true,inverse_exact:true,changed_complete_functions:wholeFunctionFrames},workflow:{before:H(beforeWorkflow),after:H(workflow),complete_before:beforeWorkflow,complete_after:workflow,substitutions:workflowPatches,substitution_count:3,forward_exact:true,inverse_exact:true,executable_bodies_unchanged:true},explicit_runtime_scope_changes:"load_scope, bind_control_review, preflight and NativeGate.execute enforce fixed16/full17/48. The explicit review-slot bound is0..15. No other callable changed.",source_audit_review_copies_unchanged:true});
 file("FUNCTION_BINDINGS.json",{schema:"p196-sixteen-pending-function-bindings-v1",controller:{before:H(beforeController),after:H(controller),regions,total_regions:35,unchanged_regions:30,whole_callables:32,unchanged_whole_callables:28,nested_closures:2,unchanged_nested_closures:2,changed_whole_functions:wholeFunctionFrames},same_batch_dependency_guard_unchanged:true,restoration_routines_unchanged:true,original_provider_unchanged:true,closed_fixed_review_index_guard:{before:[0,1,2,3,4],after:Array.from({length:16},(_,i)=>i)}});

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
 file("SOURCE_API_BINDINGS.json",{schema:"p196-sixteen-pending-source-api-bindings-v1",targets:api,authorship:"Current controls are authored by Incoming. All selected sources/audits and genuine source/API reports are copied unchanged from their exact actual origins. Selected source authorship and source-review roles remain separately disclosed by each report; current control reviewers are not represented as independent source discoverers.",preparer_source_edit:false,mathematical_review_reexecution:false,selected_import_policy:"Existing original six imports or an earlier selected module after all three stages including the complete imported audit.",same_batch_dependencies:sameBatch,existing_completed_audit_import_guard_unchanged:true});
 file("SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json",{schema:"p196-sixteen-pending-source-review-publications-v1",targets:I.targets.map(t=>({id:t.id,module:JSON.parse(t.review.content).module,source_origin:pin(t.source),audit_origin:pin(t.audit),actual_genuine_report:pin(t.review),actual_final_carrier:t.review_final,qualification:t.final_qualification??"Actual sealed source-review final; ancestry is authenticated in the attached metadata."})),actual_required_ancestry_paths:ancestryPaths,source_final_copy_does_not_substitute_for_actual_ancestry:true});
 file("BASELINE_BINDINGS.json",{schema:"p196-sixteen-pending-baseline-v1",reviewed_core:I.baseline_core,documentary_final:I.baseline_final,genuine_control:pin(I.baseline_control_reports.independent),genuine_root_control:pin(I.baseline_control_reports.root),genuine_control_final:I.baseline_control_reports.independent.commit,genuine_root_control_final:I.baseline_control_reports.root.commit,actual_base:I.base,actual_base_tree:I.base_tree,actual_retired_native_head:I.retired,baseline_native_outcome:result.status,saved_original_result:pin(I.saved_result),saved_original_latch:pin(I.saved_latch),original_member_subtree_unchanged:I.context.base_original_members.entry.sha,unchanged_grafts:111,actual_accepted_exclusions:known,acceptance_count_is_measured_not_predicted:true,current_source_reviews:scope.targets.map(t=>t.original_source_review),baseline_only_approval:true,baseline_control_custody_qualification:"The actual c096 carrier contains both unchanged genuine reports reviewed against c03. The separate 62b source binding/final is retained as source provenance; no failed earlier report plan is inferred to have published."});
 file("NATIVE_ATTEMPT_LINEAGE.json",{schema:"p196-sixteen-pending-native-lineage-v1",prior:JSON.parse(B["NATIVE_ATTEMPT_LINEAGE.json"].content),latest_actual:{retirement:I.retired,result:pin(I.saved_result),latch:pin(I.saved_latch),identity:latch.identity,partition:result.partition,accepted_modules:3,accepted_endpoints:3,parser_checks_passed:370,parser_checks_failed:0,original_state:latch.terminal.state,parser_state:latch.parser.state,artifacts:latch.artifacts},known_accepted_targets_excluded:known,successor:{scope:"fixed sixteen/full seventeen",counts,selected:modules,activation:null,outcome:null},accepted_proof_reexecutions:0,original_requests:0,native_actions:0,original_transcript_reparsed:false});
 file("READINESS.json",{schema:"p196-sixteen-pending-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:descriptor,source_review_count:16,complete_public_type_count:17,old_original_imports:6,old_original_grafts:111,measured_accepted_targets_excluded:58,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0,required_source_review_ancestors:finals,current_control_reviews_must_be_activation_ancestors:true,selected_imports_closed_over_old_six_and_prior_selected_modules:true,same_batch_dependencies:sameBatch,additional_85_import_closure_included:false});

 const baseDir="sixteen-pending-baseline";
 for(const [name,r]of Object.entries(B))file(baseDir+"/"+name,r.content);
 file(baseDir+"/ROOT_CONTROL_REVIEW.json",I.baseline_control_reports.root.content);file(baseDir+"/INDEPENDENT_CONTROL_REVIEW.json",I.baseline_control_reports.independent.content);
 file(baseDir+"/ACTUAL_FROZEN_SCOPE.json",I.frozen_scope.content);file(baseDir+"/LATEST_ORIGINAL_RESULT.json",I.saved_result.content);file(baseDir+"/LATEST_ORIGINAL_LATCH.json",I.saved_latch.content);
 file(baseDir+"/BASELINE_FINAL_REFERENCES.json",{schema:"p196-sixteen-baseline-final-references-v1",files:I.baseline_final_references,complete_bodies_read_by_preparer:true,qualified_source_final:I.baseline_final,current_control_carrier:I.baseline_control_reports.root.commit,qualification:"Immutable historical baseline evidence, not current sixteen-module approval. No historical native/parser/proof execution was repeated."});
 file(P+"/ACTUAL_ANCESTRY_INPUTS.json",{schema:"p196-sixteen-actual-ancestry-inputs-v1",records:I.metadata,required_paths:ancestryPaths,planned_core_parents:I.planned_core_parents,actual_base:I.base,actual_base_tree:I.base_tree,all_records_read_from_git_metadata:true});
 file(P+"/SOURCE_AND_AUDIT_ORDER.json",{schema:"p196-sixteen-source-audit-order-v1",order:scope.targets.map((t,i)=>({index:i+1,module:t.module,source:t.source_path,audit:t.audit_path,source_origin:t.source_origin_commit,audit_origin:t.audit_origin_commit,source_review:t.original_source_review,full_types:t.explicit_imported_types,endpoints:t.endpoints,imports:t.imports})),same_batch_dependencies:sameBatch,one_compile_replay_full_audit_per_module:true,total_full_types:17});
 const removed=[],desiredSource=new Set(scope.targets.flatMap(t=>[t.source_path.slice(G.length+1),t.audit_path.slice(G.length+1)]));
 for(const e of I.context.base_source_entries)if(e.type==="blob"&&e.path.endsWith(".lean.txt")&&!desiredSource.has("sources/"+e.path))removed.push("sources/"+e.path);
 const desiredReviews=new Set(currentReviewFiles);
 for(const e of I.context.base_review_entries)if(e.type==="blob"&&e.path.endsWith(".COMBINED_REVIEW.json")&&!desiredReviews.has("reviews/"+e.path))removed.push("reviews/"+e.path);
 check("accepted three active source copies removed",newlyAccepted.every(m=>removed.includes("sources/"+m.split(".").at(-1)+".lean.txt")));
 check("accepted three active review copies removed",newlyAccepted.every(m=>removed.includes("reviews/"+m.split(".").at(-1)+".COMBINED_REVIEW.json")));
 file(P+"/QUALIFICATIONS.json",{schema:"p196-sixteen-pending-qualifications-v1",selected_scope:{modules:16,full_endpoints:17,stages:48,old_imports:6,old_grafts:111,accepted_exclusions:58},baseline_scope:"Reviewed c03/62b executed in actual run52064159950. Its established result accepted only WidthPositiveClock,TwoSixteenEleven,ElevenThreeNine; TwoFive failed and FourEven was unattempted.",runtime_delta:"18 exact controller substitutions: seven global/documentary frames and eleven literals inside four complete callable frames. All35 regions are bound;28 of32 whole callables and both nested closures remain exact. Three workflow labels change; executable bodies and limits remain exact.",native_pending:"Current genuine source reports are preserved. No Lean, replay, scalar enumeration, original parsing or object/archive acquisition is performed.",scope_guard:"The closed index guard permits0..15, and count guards require16/full17/48. No unbounded scope expansion.",publication:"Current core identity is initially null. Actual Root and separate genuine current controls plus activation ancestry are required later.",old_preparations:"Current deterministic entry point: preparation/sixteen_pending/build_sixteen_pending.js. Other inherited preparation directories remain historical.",source_review_qualifications:I.targets.map(t=>({id:t.id,final:t.review_final,qualification:t.final_qualification??null})),read_qualifications:I.read_qualifications??[],removed_active_copies:removed,old_native_failure_history_preserved:true,original196_status:"UNDECIDED"});

 const summary={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
 file("PREPARATION_MANIFEST.json",{schema:"p196-sixteen-pending-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,counts,target_descriptor_sha256:descriptor,baseline_core:I.baseline_core,baseline_final:I.baseline_final,preparation_evidence_base:I.base,preparation_evidence_tree:I.base_tree,actual_retired_native_head:I.retired,publication_parent:I.planned_core_parents[0],additional_ancestry:I.planned_core_parents.slice(1),known_accepted_targets_excluded:known,actual_prior_accepted_modules:3,actual_prior_accepted_endpoints:3,actual_prior_failed:result.partition.failed,actual_prior_unattempted:result.partition.unattempted,controller_substitutions:18,workflow_substitutions:3,total_regions:35,unchanged_regions:30,whole_callables:32,unchanged_callables:28,nested_closures:2,unchanged_nested_closures:2,old_imports:6,old_grafts:111,source_review_count:16,genuine_source_reports:scope.targets.map(x=>x.original_source_review),current_source_review_final_ancestors:finals,actual_control_ancestry_required_before_activation:true,explicit_order:order,current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,operations,author_checks:summary,serialized_reproduction:P+"/REPRODUCTION.json",generated_file_pins:P+"/GENERATED_FILE_PINS.json",input_manifest:P+"/INPUTS_MANIFEST.json",source_authorship:api.map(x=>({module:x.module,author:x.source_author,source_reviewer:x.source_reviewer})),selected_imports_closed_over_old_six_and_prior_selected_modules:true,prior_publication_receipts_remain_in_baseline_ancestry:true,inherited_current_named_receipts_are_historical_until_binding:true,current_readback_receipts_published_after_core:true,all_selected_audit_namespaces_checked:true,original196_status:"UNDECIDED"});
 file("CHECKPOINT.md","# Fixed sixteen pending modules with seventeen complete endpoints\n\nThe saved result from run52064159950 accepted WidthPositiveClock, TwoSixteenEleven and ElevenThreeNine. All58 established accepted targets are excluded. This inactive packet selects the14 reviewed pending modules in topological order, followed by the genuinely reviewed TwoFive parity repair and unchanged FourEven propositional repair. The392/6184 module has two endpoints: total16 modules,17 complete imported types and48 stages.\n\nAll source, audit and genuine report bytes are exact copies of their origins. Selected internal providers precede consumers and must complete all three stages including their full imported audit before use. The existing six accepted original imports and111 grafts remain unchanged. No85-module closure or104/101713 source is included.\n\nThe controller delta has18 substitutions. Four whole callables change fixed counts or the closed review-slot guard;28 whole callables and both process-control closures remain identical. Three workflow labels change, with every executable body and resource/authority setting preserved. Complete forward/inverse frames and all35 regions are supplied.\n\nThe packet is UNFROZEN. Its core identity is bound only after immutable creation. Root and a separate genuine control reviewer must both approve actual current bytes before Root may freeze and activate. Preparation performed no native, original, parser, archive/object, accepted-proof or scalar operation. P196 remains UNDECIDED.\n");
 const frames=[];
 for(const [name,after]of Object.entries(files)){
  if(!name.endsWith(".json")||name.startsWith(baseDir+"/")||name.startsWith(P+"/")||!B[name])continue;
  const oldRecord=I.base_documents[name]??B[name],before=oldRecord.content;if(before===after)continue;
  const a=JSON.parse(before),b=JSON.parse(after);
  const changes=U.semanticChanges(a,b).map(x=>({path:x.path,before_present:x.before!==undefined,after_present:x.after!==undefined,before:x.before===undefined?null:x.before,after:x.after===undefined?null:x.after}));
  frames.push({path:name,before_origin:pin(oldRecord),before_pin:H(before),after_pin:H(after),complete_before:before,complete_after:after,changed_json_leaves:changes});
 }
 file("METADATA_DELTA.json",{schema:"p196-sixteen-pending-metadata-delta-v1",actual_base:I.base,frames,complete_frames:true,metadata_only:true,missing_keys_encoded_explicitly:true});
 file("AUTHOR_CHECKS.json",{schema:"p196-sixteen-pending-author-checks-v1",...summary,checks,operations,original196_status:"UNDECIDED"});
 return{files,removed,checks,...summary,descriptor,counts,generated_file_count:Object.keys(files).length,ancestry_paths:ancestryPaths};
}
