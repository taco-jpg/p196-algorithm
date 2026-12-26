function buildNineOneFifthNineTwoPreparation(I,U,G){
 "use strict";
 const C=I.config,B=I.baseline,files={},checks=[];
 const need=(id,p)=>{checks.push({id,status:p===true?"PASS":"FAIL"});if(p!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=text=>{const b=U.utf8encode(text),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const pfile=(path,text)=>({path,...pin(text)});
 const authenticate=(f,id)=>{need(id+"_complete_text",typeof f?.content==="string");const p=pin(f.content);need(id+"_api_git",f.sha===p.git_blob);if(f.bytes!==undefined)need(id+"_bytes",f.bytes===p.bytes);if(f.sha256!==undefined)need(id+"_sha256",f.sha256===p.sha256);return p;};
 const expectedModules=["P196.Actual196NongrowthAdjacency.NineFourteenOneElevenIncomingProfile","P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint","P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile"];
 const expectedNames=[["actual196_nine_fourteen_one_eleven_four_predecessor_profile"],["three_nongrowing_fifth_columns","growing_parent_fifth_column"],["actual196_nine_two_seven_affine_incoming_profile"]];
 need("fixed_parent",C.parent==="f9ad718ee55b307ab92f6490328a593afbe4337d");
 need("fixed_engine",C.baseline_engine==="dea6823fada2a5d7a924c3279170566499622669");
 need("fixed_three_targets",I.targets.length===3);
 need("fixed_source_origins",eq(I.targets.map(t=>t.locator.commit),["275ece5b1321712ced5423e0890ada1672836d01","dfc4ee2838d074f3add068d1959e501ae50c076e","9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b"]));
 need("baseline_controller_pin",eq(authenticate(B.controller,"baseline_controller"),{bytes:45917,sha256:"0f8cee8d0ecc04969a2414989ee1edc4f79a7cb3a00806b92cc5826f747578d9",git_blob:"16f3c6b06d92bb3b78954a9577a0c3d76d379c40"}));
 const baseReview=JSON.parse(I.baselineReview.content);authenticate(I.baselineReview,"baseline_review");
 need("genuine_baseline_review",baseReview.reviewed_commit===C.baseline_engine&&baseReview.checks_failed===0&&baseReview.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 for(const [role,f]of [["controller",B.controller],["workflow",B.workflow],["original_provider",B.provider],["project_closure",B.project],["original_import_bindings",B.intake],["original_graft_bindings",B.grafts]]){
  const p=authenticate(f,"baseline_role_"+role),r=baseReview[role];need("baseline_review_exact_role:"+role,!!r&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob);
 }
 const targets=[],types=[],sourceBindings=[];
 for(let i=0;i<3;i++){
  const t=I.targets[i],L=t.locator,S=t.source,A=t.audit,R=t.peer,sp=authenticate(S,"target"+i+"_source"),ap=authenticate(A,"target"+i+"_audit"),rp=authenticate(R,"target"+i+"_peer");
  need("target"+i+"_fixed_module",L.module===expectedModules[i]);need("target"+i+"_paired_origins",S.commit===A.commit&&S.commit===L.commit);
  const endpoints=expectedNames[i].map(n=>L.module+"."+n);
  need("target"+i+"_fixed_endpoints",eq(L.endpoints,endpoints));
  const imports=[...S.content.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  need("target"+i+"_imports",eq(imports,["P196.Foundations.LychrelDigitSums"]));
  need("target"+i+"_audit_import",eq([...A.content.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),[L.module]));
  const rawPublic={},rawExpanded={},pub={},expanded={};
  for(const m of S.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){
   const name=L.module+"."+m[1],end=S.content.indexOf(":=",m.index+m[0].length);
   need("target"+i+"_unique_public:"+name,!Object.hasOwn(rawPublic,name)&&end>=0);
   rawPublic[name]=S.content.slice(m.index+m[0].length,end);pub[name]=rawPublic[name].trim();
  }
  const examples=[...A.content.matchAll(/^example\b/gm)];
  need("target"+i+"_full_example_count",examples.length===endpoints.length);
  examples.forEach((m,j)=>{const end=A.content.indexOf(":=",m.index+m[0].length);need("target"+i+"_audit_type:"+j,end>=0);rawExpanded[endpoints[j]]=A.content.slice(m.index+m[0].length,end);expanded[endpoints[j]]=rawExpanded[endpoints[j]].trim();});
  need("target"+i+"_exact_public_endpoint_list",eq(Object.keys(pub),endpoints));
  need("target"+i+"_expanded_type_equality",eq(pub,expanded));
  const sourceAxioms=[...S.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),auditAxioms=[...A.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  need("target"+i+"_source_axioms",eq(sourceAxioms.map(n=>n.includes(".")?n:L.module+"."+n),endpoints));
  need("target"+i+"_audit_axioms",eq(auditAxioms,endpoints));
  need("target"+i+"_single_namespace",eq([...S.content.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[L.module])&&eq([...S.content.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[L.module]));
  const namespaceStart=S.content.indexOf("namespace "+L.module+"\n"),namespaceEnd=S.content.lastIndexOf("end "+L.module);
  need("target"+i+"_axioms_inside_namespace",[...S.content.matchAll(/^#print axioms (.+)$/gm)].every(m=>namespaceStart<m.index&&m.index<namespaceEnd));
  const review=JSON.parse(R.content);
  need("target"+i+"_peer_schema",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING");
  need("target"+i+"_peer_current",review.reviewed_commit===S.commit&&review.module===L.module&&eq(review.endpoints,endpoints));
  need("target"+i+"_peer_no_blocker",review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  need("target"+i+"_peer_full_types",eq(review.full_public_types,pub)&&eq(review.full_expanded_types,expanded));
  for(const [role,f,p]of [["source",S,sp],["audit",A,ap]]){const r=review[role];need("target"+i+"_peer_"+role,!!r&&r.commit===f.commit&&r.path===f.path&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob);}
  const sourceLocal="sources/"+L.source,auditLocal="sources/"+L.local_audit,reviewLocal=L.local_review;
  files[sourceLocal]=S.content;files[auditLocal]=A.content;files[reviewLocal]=R.content;
  const target={module:L.module,endpoints,source_origin_commit:S.commit,source_origin_path:S.path,source_path:C.prefix+"/"+sourceLocal,source_bytes:sp.bytes,source_sha256:sp.sha256,source_git_blob:sp.git_blob,audit_origin_commit:A.commit,audit_origin_path:A.path,audit_path:C.prefix+"/"+auditLocal,audit_bytes:ap.bytes,audit_sha256:ap.sha256,audit_git_blob:ap.git_blob,imports,source_axiom_commands:sourceAxioms,audit_axiom_commands:auditAxioms,source_axiom_namespace:L.module,source_axiom_resolved_endpoints:endpoints,explicit_imported_types:endpoints.length,original_source_review:{commit:R.commit,path:R.path,...rp,local_file:reviewLocal},source_or_audit_edited:false};
  targets.push(target);types.push({module:L.module,endpoints,full_public_types:pub,full_expanded_types:expanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded});
  sourceBindings.push({module:L.module,author_documentary_final:L.documentary_final,source:{commit:S.commit,path:S.path,...sp},audit:{commit:A.commit,path:A.path,...ap},source_api_review:target.original_source_review});
 }
 const endpointList=targets.flatMap(t=>t.endpoints),descriptor=U.sha256(U.utf8encode(stable(targets).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))));
 const scope=JSON.parse(B.scope.content);
 Object.assign(scope,{schema:"p196-r95-nine-one-fifth-nine-two-fixed-three-scope-v1",status:"UNFROZEN",source_commit:null,activation_base:null,activation_branch:C.activation_branch,root_control_review:null,independent_control_review:null,targets,new_module_count:3,new_endpoint_count:4,new_native_stages:9});
 need("scope_fixed_counts",scope.new_module_count===3&&scope.new_endpoint_count===4&&scope.new_native_stages===9&&scope.old_module_count===1);
 const project=JSON.parse(B.project.content);Object.assign(project,{schema:"p196-r95-nine-one-fifth-nine-two-project-closure-v1",new_module_count:3,new_endpoint_count:4,new_native_stages:9,new_modules:targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]]))),project_order:["P196.Foundations.LychrelDigitSums",...expectedModules],project_edges:{"P196.Foundations.LychrelDigitSums":[],[expectedModules[0]]:targets[0].imports,[expectedModules[1]]:targets[1].imports,[expectedModules[2]]:targets[2].imports}});
 need("old_foundation_project_exact",eq(project.old_modules,JSON.parse(B.project.content).old_modules));
 files["scope.json"]=json(scope);files["PROJECT_CLOSURE.json"]=json(project);
 files["FULL_TYPE_INVENTORY.json"]=json({schema:"p196-r95-nine-one-fifth-nine-two-full-types-v1",new_module_count:3,new_endpoint_count:4,modules:types});
 files["INTAKE.json"]=B.intake.content;files["ORIGINAL_GIT_BINDINGS.json"]=B.grafts.content;

 const patches=[],wp=[];let controller=B.controller.content,workflow=B.workflow.content;
 const replace=(kind,id,before,after)=>{
  need(kind+"_"+id+"_nonempty",before.length>0&&after.length>0&&before!==after);
  const text=kind==="controller"?controller:workflow,count=text.split(before).length-1;need(kind+"_"+id+"_present",count>0);
  const next=text.split(before).join(after);(kind==="controller"?patches:wp).push({id,before,after,occurrences:count});
  if(kind==="controller")controller=next;else workflow=next;
 };
 replace("controller","header",B.controller.content.split("\n")[1],"\"\"\"Inactive fixed gate: NineFourteenOneElevenIncomingProfile repair + Source35FifthColumnConstraint + NineTwoSevenAffineIncomingProfile; three modules/four endpoints/one original Foundation.\"\"\"");
 const oldModules=/EXPECTED_MODULES=\[[\s\S]*?\n\]/.exec(controller)?.[0],oldEndpoints=/EXPECTED_ENDPOINTS=\[[\s\S]*?\n\]/.exec(controller)?.[0];
 replace("controller","fixed_modules",oldModules,"EXPECTED_MODULES=[\n"+expectedModules.map(n=>" "+JSON.stringify(n)).join(",\n")+"\n]");
 replace("controller","fixed_endpoints",oldEndpoints,"EXPECTED_ENDPOINTS=[\n"+endpointList.map(n=>" "+JSON.stringify(n)).join(",\n")+"\n]");
 replace("controller","case_identity","eighteen-one-eleven-fifth","nine-one-fifth-nine-two");
 replace("controller","controller_filename","prepare_eighteen_one_eleven_fifth_gate.py",C.controller);
 replace("controller","target0_review_filename","reviews/EighteenAffine.COMBINED_REVIEW.json",targets[0].original_source_review.local_file);
 replace("controller","target1_review_filename","reviews/NineFourteenOneEleven.COMBINED_REVIEW.json",targets[1].original_source_review.local_file);
 replace("controller","target2_review_filename","reviews/Source35Fifth.COMBINED_REVIEW.json",targets[2].original_source_review.local_file);
 need("accepted_stage_summary_retained",controller.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 need("fixed_four_endpoint_summary",endpointList.length===4&&controller.includes('"endpoint_count":4,"explicit_imported_types":4'));
 const oldDescriptor=/TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"/.exec(controller)?.[0];
 replace("controller","target_descriptor",oldDescriptor,'TARGET_DESCRIPTOR_SHA="'+descriptor+'"');
 const newInputPins={};for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json"]){const p=pin(files[name]);newInputPins[name]={bytes:p.bytes,sha256:p.sha256};}
 const oldInputPins=/INPUT_PINS=\{[\s\S]*?\n\}\nCONTROL_PATHS=/.exec(controller)?.[0];
 replace("controller","input_pins",oldInputPins,"INPUT_PINS="+JSON.stringify(newInputPins,null,1)+"\nCONTROL_PATHS=");
 replace("workflow","title","Verify Serotine95 eighteen-affine and one-eleven profiles with fifth-column constraints","Verify Serotine95 repaired one-eleven, fifth-column and nine-two profiles");
 replace("workflow","case_identity","eighteen-one-eleven-fifth","nine-one-fifth-nine-two");
 replace("workflow","controller_filename","prepare_eighteen_one_eleven_fifth_gate.py",C.controller);

 const inverse=(text,delta,label)=>{for(const p of delta.slice().reverse()){need("inverse_"+label+"_"+p.id+"_count",text.split(p.after).length-1===p.occurrences);text=text.split(p.after).join(p.before);}return text;};
 need("whole_controller_inverse",inverse(controller,patches,"controller")===B.controller.content);
 need("whole_workflow_inverse",inverse(workflow,wp,"workflow")===B.workflow.content);
 files[C.controller]=controller;files[C.workflow_template]=workflow;
 files["baseline/prepare_eighteen_one_eleven_fifth_gate.py"]=B.controller.content;files["baseline/research-serotine95-eighteen-one-eleven-fifth.yml.txt"]=B.workflow.content;files["baseline/COMBINED_CONTROL_REVIEW.json"]=I.baselineReview.content;
 const scan=I.scan,br=scan(B.controller.content),nr=scan(controller);need("region_identity",eq(br.map(r=>[r.kind,r.name]),nr.map(r=>[r.kind,r.name])));
 const bindings=br.map((r,i)=>({name:r.name,kind:r.kind,before:pin(r.body),after:pin(nr[i].body),byte_identical:r.body===nr[i].body}));
 const closures=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"],callables=bindings.filter(r=>r.kind==="def"&&!closures.includes(r.name)),changed=callables.filter(r=>!r.byte_identical).map(r=>r.name),expectedChanged=["load_scope","bind_control_review","preflight","collect"];
 need("fixed_callable_partition",callables.length===32&&eq(changed,expectedChanged));
 for(const b of bindings.filter(r=>r.kind==="def"&&!expectedChanged.includes(r.name)))need("unchanged_region:"+b.name,b.byte_identical);
 for(const name of ["restore_original_imports","prepare","native_limits","child_limits","observed_axioms","NativeGate.stage","NativeGate.direct_dependencies"])need("required_engine_exact:"+name,bindings.find(r=>r.name===name)?.byte_identical===true);
 const grafts=JSON.parse(B.grafts.content).grafts.map(g=>({...g,local_path:C.prefix+"/"+g.path,preserved_from:{commit:C.parent,path:C.baseline_prefix+"/"+g.path}}));
 const closure=I.baseMetadata.find(x=>x.name==="minimal-dependency-closure.json");
 need("closure_original_pin",closure?.sha==="972c878632bfa1c254125b0b30098a9bd23f99af"&&closure?.size===4268);
 for(const g of grafts){const m=I.baseMetadata.find(x=>x.name===g.path);need("graft_metadata:"+g.path,m?.sha===g.git_blob&&m?.size===g.bytes);}
 const graftElements=[...grafts.map(g=>({path:g.local_path,mode:"100644",type:"blob",sha:g.git_blob})),{path:C.prefix+"/minimal-dependency-closure.json",mode:"100644",type:"blob",sha:closure.sha}];
 const roleNames={controller:C.controller,original_provider:"original_provider.py",workflow:C.workflow_template,project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json"};
 const roles=Object.fromEntries(Object.entries(roleNames).map(([role,name])=>[role,name==="original_provider.py"?{path:C.prefix+"/"+name,...pin(B.provider.content)}:pfile(C.prefix+"/"+name,files[name])]));
 files["CONTROL_REVIEW_CONTRACT.json"]=json({schema:"p196-r95-nine-one-fifth-nine-two-control-review-contract-v1",required_schema:"p196-r95-nine-one-fifth-nine-two-control-review-v1",required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:null,source_snapshot:null,reviewed_commit_instruction:"Bind the actual immutable executable source/control core. The final documentary child binds that core without changing controller, workflow, source, audit, or review bytes.",new_module_count:3,new_endpoint_count:4,old_module_count:1,new_native_stages:9,target_descriptor_sha256:descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:[],roles});
 files["FUNCTION_BINDINGS.json"]=json({schema:"p196-nine-one-fifth-nine-two-function-bindings-v1",baseline_engine:C.baseline_engine,whole_regions:bindings.length,whole_callables:callables.length,unchanged_whole_callables:callables.filter(r=>r.byte_identical).length,changed_whole_callables:changed,nested_closures:closures,regions:bindings});
 files["CONTROL_DELTA.json"]=json({schema:"p196-nine-one-fifth-nine-two-control-delta-v1",baseline_engine:C.baseline_engine,controller:{baseline:pin(B.controller.content),current:pin(controller),ordered_substitutions:patches,whole_inverse_exact:true},workflow:{baseline:pin(B.workflow.content),current:pin(workflow),ordered_substitutions:wp,whole_inverse_exact:true},limits_and_parsers_changed:false,old_foundation_restore_changed:false,current_native_actions:0});
 const baselineReviewPin={commit:"4b609ff94e34fcf9580260ac71a52218b53ad9e4",path:"research/checkpoints/serotine134-eighteen-one-eleven-fifth-independent-control-review/COMBINED_REVIEW.json",...pin(I.baselineReview.content)};
 files["BASELINE_BINDINGS.json"]=json({schema:"p196-nine-one-fifth-nine-two-baseline-v1",parent_commit:C.parent,parent_tree:C.parent_tree,reviewed_engine:C.baseline_engine,baseline_control_snapshot:{commit:C.baseline_engine,original_result_claimed:false},controller:{commit:C.baseline_engine,path:C.baseline_prefix+"/prepare_eighteen_one_eleven_fifth_gate.py",...pin(B.controller.content)},workflow:{commit:C.baseline_engine,path:C.baseline_prefix+"/research-serotine95-eighteen-one-eleven-fifth.yml.txt",...pin(B.workflow.content)},genuine_control_baseline:baselineReviewPin,old_math_native_reexecution:0,original_payload_reads:0,grafts,closure:{path:C.prefix+"/minimal-dependency-closure.json",git_blob:closure.sha,bytes:closure.size},baseline_comparison:{status:I.parentComparison.status,ahead_by:I.parentComparison.ahead_by,behind_by:I.parentComparison.behind_by,merge_base:I.parentComparison.merge_base_commit?.sha,changed_path_count:I.parentComparison.files.length,lean_or_tools_changes:I.parentComparison.files.filter(x=>x.filename.startsWith("lean/")||x.filename.startsWith("tools/")).map(x=>x.filename),comparison_payload_kind:"metadata-only; no original file bodies read"}});
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-nine-one-fifth-nine-two-source-bindings-v1",targets:sourceBindings,source_or_audit_changes:0,new_native_acceptance:false});
 files["METADATA_DELTA.json"]=json({schema:"p196-nine-one-fifth-nine-two-metadata-delta-v1",baseline:C.baseline_engine,whole_frames:[["scope.json",B.scope.content],["PROJECT_CLOSURE.json",B.project.content],["FULL_TYPE_INVENTORY.json",B.types.content],["CONTROL_REVIEW_CONTRACT.json",B.contract.content]].map(([name,before])=>({name,before_origin:{commit:C.baseline_engine,path:C.baseline_prefix+"/"+name},before,after:files[name],before_pin:pin(before),after_pin:pin(files[name])})),unchanged:["INTAKE.json","ORIGINAL_GIT_BINDINGS.json"],source_audit_reviews:"New actual immutable paired sources and genuine reports are copied byte-for-byte, not generated."});
 files["READINESS.json"]=json({schema:"p196-nine-one-fifth-nine-two-readiness-v1",status:"INACTIVE_SOURCE_BOUND_CONTROL_REVIEWS_PENDING",source_snapshot:null,source_api_reviews:targets.map(t=>t.original_source_review),source_api_status:"SOURCE_API_PASS_NATIVE_PENDING",new_module_count:3,new_endpoint_count:4,new_native_stages:9,old_module_count:1,root_control_review:null,independent_control_review:null,active_workflow_added:false,old_proof_runs:0,original_endpoint_requests:0});
 files["CHECKPOINT.md"]="# Repaired one-eleven, SAME-row fifth columns, and nine-two profiles\n\nThis separate inactive Foundation-only cohort selects exactly three new modules, four complete endpoints and nine native stages. The order is repaired NineFourteenOneElevenIncomingProfile full1, unchanged/unattempted Source35FifthColumnConstraint full2, and new NineTwoSevenAffineIncomingProfile full1.\n\nOriginal run51928173233 accepted EighteenAffineIncomingProfile through all three stages, failed the old260b one-eleven source at its private growing_one_fourth proof, and did not attempt Source35Fifth. The accepted Eighteen module is excluded from this cohort and is not imported or replayed. The repaired275ece source has the genuine current R1340c9adb source review; all three selected source/audit pairs and their actual genuine reports are copied unchanged.\n\nThe tree starts from inactive native-evidence f9ad718e, preserving the original partial receipt and diagnostic log in place. Strong-u0 archive/intake checkpoint30a629 and the completed94102 source-review history are additional ancestry parents. The reviewed dea682 strict engine is reused: exact compilation, official same-object replay, full imported audits, original Foundation restoration, one CPU,8GiB and1200-second caps. The native class, all seven native methods and both nested closures are unchanged. The new descriptor and recorded literal identities account for every controller/workflow change; the final summary stays3 strict compilations,3 official replays,9 native processes and4 endpoints.\n\nThe fifth-column lemmas remain conditional on supplied SAME carry/column inputs. Their future native acceptance does not supply the protected source35/Original81 public caller projection or growing-parent width transfer. The dependent7c84 and94102 consumer work remains outside this Foundation-only cohort.\n\nScope is UNFROZEN. Root and independent current control approvals remain null, and only an inactive workflow template is included. No original endpoint, binary, validator, native, workflow activation or ref operation occurs during this preparation.\n";
 const prior=I.partialRecord,priorPin=pin(I.partialSource.content);
 need("saved_partial_receipt_pin",eq(priorPin,I.partialPin)&&I.partialSource.sha===priorPin.git_blob);
 need("saved_partial_original_identity",prior.identity.run_id===51928173233&&prior.identity.job_id===160550880822&&prior.native_conclusion==="failure");
 need("saved_partial_acceptance_partition",prior.accepted_modules.length===1&&prior.accepted_modules[0]==="P196.Actual196NongrowthAdjacency.EighteenAffineIncomingProfile"&&prior.failed_modules.length===1&&prior.failed_modules[0].module===expectedModules[0]&&eq(prior.unattempted_modules,[expectedModules[1]]));
 need("accepted_eighteen_not_selected_or_imported",targets.every(t=>t.module!=="P196.Actual196NongrowthAdjacency.EighteenAffineIncomingProfile"&&!t.imports.includes("P196.Actual196NongrowthAdjacency.EighteenAffineIncomingProfile")));
 need("repair_exact_current_pair",targets[0].source_origin_commit==="275ece5b1321712ced5423e0890ada1672836d01"&&targets[0].original_source_review.commit==="0c9adb05e3fba2bcad3a1046090769ea63d10c3a");
 const oldTargets=JSON.parse(B.scope.content).targets,oldTypes=JSON.parse(B.types.content).modules;
 need("repair_audit_preserved",targets[0].audit_sha256===oldTargets[1].audit_sha256&&targets[0].audit_bytes===oldTargets[1].audit_bytes);
 need("repair_public_type_preserved",eq(types[0].full_public_types,oldTypes[1].full_public_types));
 need("unattempted_fifth_pair_preserved",targets[1].source_origin_commit===oldTargets[2].source_origin_commit&&targets[1].source_sha256===oldTargets[2].source_sha256&&targets[1].audit_sha256===oldTargets[2].audit_sha256&&eq(types[1].full_public_types,oldTypes[2].full_public_types));
 need("native_class_entirely_unchanged",bindings.find(x=>x.name==="NativeGate"&&x.kind==="class")?.byte_identical===true);
 need("native_execute_entirely_unchanged",bindings.find(x=>x.name==="NativeGate.execute")?.byte_identical===true);
 need("unchanged_native_cardinality_3_3_9_4",controller.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9')&&controller.includes('"endpoint_count":4,"explicit_imported_types":4'));
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-nine-one-fifth-nine-two-native-attempt-lineage-v1",saved_partial_receipt:{commit:C.parent,path:C.baseline_prefix+"/evidence/run-51928173233-1/ORIGINAL_ACCEPTANCE.json",...priorPin},original_identity:prior.identity,original_conclusion:prior.native_conclusion,accepted_modules_excluded:prior.accepted_modules,failed_modules:prior.failed_modules,unattempted_modules:prior.unattempted_modules,selected_current:[{module:targets[0].module,role:"REPAIRED_UNACCEPTED_MODULE",source_origin:targets[0].source_origin_commit,genuine_review:targets[0].original_source_review},{module:targets[1].module,role:"PREVIOUSLY_UNATTEMPTED_UNCHANGED_SOURCE",source_origin:targets[1].source_origin_commit,genuine_review:targets[1].original_source_review},{module:targets[2].module,role:"FIRST_NATIVE_ATTEMPT",source_origin:targets[2].source_origin_commit,genuine_review:targets[2].original_source_review}],accepted_module_reexecution:0,additional_history_parents:C.additional_parents,original_terminal_refetched:false,original_artifact_acquisitions:0});
 const comparison=I.parentComparison;
 need("parent_preserves_native_base",comparison.status==="ahead"&&comparison.behind_by===0&&comparison.merge_base_commit?.sha===C.baseline_engine);
 need("parent_no_lean_tools_change",comparison.files.every(x=>!x.filename.startsWith("lean/")&&!x.filename.startsWith("tools/")));
 need("only_metadata_serotine95_workflow",eq(I.baseWorkflows.filter(x=>x.name.startsWith("research-serotine95-")).map(x=>x.name),["research-serotine95-metadata.yml"]));
 need("new_source_same_bytes",targets.every((t,i)=>files[t.source_path.slice(C.prefix.length+1)]===I.targets[i].source.content&&files[t.audit_path.slice(C.prefix.length+1)]===I.targets[i].audit.content));
 need("copied_genuine_peers_exact",targets.every((t,i)=>files[t.original_source_review.local_file]===I.targets[i].peer.content));
 need("all_check_ids_unique",new Set(checks.map(x=>x.id)).size===checks.length);
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-nine-one-fifth-nine-two-author-checks-v1",status:"STATIC_PREPARATION_PASS_NATIVE_PENDING",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,actual_native_actions:0,original_endpoint_requests:0,accepted_proof_reexecutions:0,independent_current_control_review:false});
 files["INPUT_MANIFEST.json"]=json({schema:"p196-nine-one-fifth-nine-two-input-manifest-v1",source_snapshot:null,prefix:C.prefix,targets:sourceBindings,roles,grafts:graftElements,full_type_inventory:pfile(C.prefix+"/FULL_TYPE_INVENTORY.json",files["FULL_TYPE_INVENTORY.json"])});
 files["PREPARATION_MANIFEST.json"]=json({schema:"p196-nine-one-fifth-nine-two-preparation-manifest-v1",status:"COMPLETE_INACTIVE_PACKET_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.parent,parent_tree:C.parent_tree,reviewed_engine:C.baseline_engine,baseline_control_review:baselineReviewPin,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:{new_modules:3,full_endpoints:4,native_stages:9,old_modules:1},target_descriptor_sha256:descriptor,controller_patches:patches.length,workflow_patches:wp.length,complete_callable_regions:32,unchanged_callable_regions:28,changed_callable_regions:changed,source_api_reviews:targets.map(t=>t.original_source_review),control_roles:roles,author_checks:{checks_passed:checks.length,checks_failed:0},pending_control_reviews:true,pending_first_native:false,pending_retry_and_unattempted_native:true,source_audit_changes:0,original_runtime_or_foundation_changes:0,active_workflow_added:false,operations:{native:0,original_artifact:0,original_log:0,original_validator:0,old_proof_replay:0,ref_mutation:0},grafts:graftElements});
 return{files,graftElements,checks,targets,types,descriptor,roles,controllerPatches:patches,workflowPatches:wp,functionBindings:bindings};
}

