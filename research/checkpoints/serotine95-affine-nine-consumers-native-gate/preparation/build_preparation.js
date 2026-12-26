function buildAffineNinePreparation(I,U,G){
 "use strict";
 const C=I.config,B=I.baseline,files={},checks=[];
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const auth=(f,id)=>{need(id+"_text",typeof f?.content==="string");const p=pin(f.content);need(id+"_git",p.git_blob===f.sha);return p;};
 const rolePin=(name,t)=>({path:C.prefix+"/"+name,...pin(t)});
 const foundation="P196.Foundations.LychrelDigitSums";
 const shortNames=["NineTwoSevenAffineIncomingProfile","FourElevenThirteenAffineIncomingProfile","TenTwelveElevenNineIncomingProfile","NineFourteenTenTwoIncomingProfile","ThirteenEighteenIncomingObstruction","Source35FifthColumnConstraint"];
 const expectedModules=shortNames.map(n=>"P196.Actual196NongrowthAdjacency."+n);
 const expectedOrigins=["9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b","e8307bbfb616b5a11ccde0b36f8e729d27eb5b0d","2d95ddf4f6ce05a52414ec4e890de29e79a218ed","da2328abba2bae013f86400a8970a9afc3193b86","02bcc8c3006c8d0af1b7253180f2d27cf3cf23fb","f2ead26d6bbf3e20180516952c836bc8d37152b3"];
 const oldModules=[foundation,...I.additional.selected_modules];
 need("fixed_base",C.base_commit==="2b93877fbe07cf504a511ef09f094dee62d672c3");
 need("fixed_engine",C.baseline_core==="5013c843838d9a8b2751680a2c8b3457dae4abe7");
 need("fixed_counts",eq(C.counts,{new_modules:6,full_endpoints:11,native_stages:18,old_modules:5}));
 need("six_actual_targets",I.targets.length===6);
 need("baseline_controller_exact",eq(auth(B.controller,"baseline_controller"),{bytes:45907,sha256:"e56a185e2ff0d318f3b79ab33b145df6c1600bbc3cb37b425308bf6e24aa4d04",git_blob:"91bc865139e9e3086bdff79354d5825f3a53904b"}));
 const baselineReview=JSON.parse(I.baselineReview.content);auth(I.baselineReview,"baseline_review");
 need("genuine_baseline_control",baselineReview.reviewed_commit===C.baseline_core&&baselineReview.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&baselineReview.checks_failed===0&&eq(baselineReview.blockers,[]));
 for(const[role,f]of[["controller",B.controller],["workflow",B.workflow],["original_provider",B.provider],["project_closure",B.project],["original_import_bindings",B.intake],["original_graft_bindings",B.grafts]]){
  const z=auth(f,"baseline_role_"+role),r=baselineReview[role];need("baseline_review_role:"+role,!!r&&r.bytes===z.bytes&&r.sha256===z.sha256&&r.git_blob===z.git_blob);
 }
 const targets=[],types=[],sourceBindings=[];
 for(let i=0;i<6;i++){
  const t=I.targets[i],S=t.source,A=t.audit,R=t.peer,review=JSON.parse(R.content);
  const sp=auth(S,"target"+i+"_source"),ap=auth(A,"target"+i+"_audit"),rp=auth(R,"target"+i+"_peer"),module=expectedModules[i];
  need("target"+i+"_paired_origin",S.commit===expectedOrigins[i]&&A.commit===S.commit);
  need("target"+i+"_module",review.module===module);
  const endpoints=review.endpoints,imports=[...S.content.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  const expectedImports=i===2?[foundation,oldModules[1],oldModules[3]]:i===3?[foundation,oldModules[4]]:[foundation];
  need("target"+i+"_exact_imports",eq(imports,expectedImports));
  need("target"+i+"_audit_import",eq([...A.content.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),[module]));
  const rawPublic={},rawAudit={},pub={},expanded={};
  for(const m of S.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const n=module+"."+m[1],end=S.content.indexOf(":=",m.index+m[0].length);need("target"+i+"_public:"+n,!Object.hasOwn(rawPublic,n)&&end>=0);rawPublic[n]=S.content.slice(m.index+m[0].length,end);pub[n]=rawPublic[n].trim();}
  const examples=[...A.content.matchAll(/^example\b/gm)];
  need("target"+i+"_example_count",examples.length===endpoints.length);
  examples.forEach((m,j)=>{const end=A.content.indexOf(":=",m.index+m[0].length);need("target"+i+"_audit_type:"+j,end>=0);rawAudit[endpoints[j]]=A.content.slice(m.index+m[0].length,end);expanded[endpoints[j]]=rawAudit[endpoints[j]].trim();});
  need("target"+i+"_complete_endpoint_order",eq(Object.keys(pub),endpoints));
  need("target"+i+"_full_type_equality",eq(pub,expanded));
  const sourceAxioms=[...S.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),auditAxioms=[...A.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  need("target"+i+"_source_axioms",eq(sourceAxioms.map(n=>n.includes(".")?n:module+"."+n),endpoints));
  need("target"+i+"_audit_axioms",eq(auditAxioms,endpoints));
  need("target"+i+"_namespace",eq([...S.content.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[module])&&eq([...S.content.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[module]));
  const start=S.content.indexOf("namespace "+module+"\n"),end=S.content.lastIndexOf("end "+module);
  need("target"+i+"_axiom_placement",[...S.content.matchAll(/^#print axioms (.+)$/gm)].every(m=>start<m.index&&m.index<end));
  need("target"+i+"_genuine_schema",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING");
  need("target"+i+"_genuine_current",review.reviewed_commit===S.commit&&review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  need("target"+i+"_genuine_types",eq(review.full_public_types,pub)&&eq(review.full_expanded_types,expanded));
  for(const[role,f,z]of[["source",S,sp],["audit",A,ap]]){const r=review[role];need("target"+i+"_genuine_"+role,r.commit===f.commit&&r.path===f.path&&r.bytes===z.bytes&&r.sha256===z.sha256&&r.git_blob_sha1===z.git_blob);}
  const sn="sources/"+shortNames[i]+".lean.txt",an="sources/ImportedAudit"+(i+1)+".lean.txt",rn="reviews/"+shortNames[i]+".COMBINED_REVIEW.json";
  files[sn]=S.content;files[an]=A.content;files[rn]=R.content;
  const target={module,endpoints,source_origin_commit:S.commit,source_origin_path:S.path,source_path:C.prefix+"/"+sn,source_bytes:sp.bytes,source_sha256:sp.sha256,source_git_blob:sp.git_blob,audit_origin_commit:A.commit,audit_origin_path:A.path,audit_path:C.prefix+"/"+an,audit_bytes:ap.bytes,audit_sha256:ap.sha256,audit_git_blob:ap.git_blob,imports,source_axiom_commands:sourceAxioms,audit_axiom_commands:auditAxioms,source_axiom_namespace:module,source_axiom_resolved_endpoints:endpoints,explicit_imported_types:endpoints.length,original_source_review:{commit:R.commit,path:R.path,...rp,local_file:rn},source_or_audit_edited:false};
  targets.push(target);types.push({module,endpoints,full_public_types:pub,full_expanded_types:expanded,raw_public_types:rawPublic,raw_expanded_types:rawAudit});
  sourceBindings.push({module,source:{commit:S.commit,path:S.path,...sp},audit:{commit:A.commit,path:A.path,...ap},source_api_review:target.original_source_review});
 }
 need("full_endpoint_partition",eq(targets.map(t=>t.endpoints.length),[1,1,4,1,2,2]));
 const endpointList=targets.flatMap(t=>t.endpoints),descriptor=U.sha256(U.utf8encode(stable(targets).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))));
 const scope=JSON.parse(B.scope.content);Object.assign(scope,{schema:"p196-r95-affine-nine-consumers-fixed-six-scope-v1",status:"UNFROZEN",source_commit:null,activation_base:null,activation_branch:C.activation_branch,root_control_review:null,independent_control_review:null,targets,new_module_count:6,new_endpoint_count:11,new_native_stages:18,old_module_count:5});
 const project=JSON.parse(B.project.content);
 const extras=I.additional.modules.map(s=>({module:s.expected.module,imports:s.expected.imports,source_bytes:s.expected.source.bytes,source_sha256:s.expected.source.sha256,object_bytes:s.object.bytes,object_sha256:s.object.sha256,status:"EXISTING_ORIGINAL_ACCEPTED_CONTEXT",provenance:"Previously completed genuine byte intake and original compile/replay/full-audit receipts; immutable stored member restoration only.",carrier:s.carrier,intake_review:s.intake_review,trace:null,canonical_replay_key:null,new_native_calls:0}));
 Object.assign(project,{schema:"p196-r95-affine-nine-consumers-project-closure-v1",status:"REVIEWED_SOURCES_AND_FIVE_ORIGINAL_IMPORTS_BOUND_NATIVE_PENDING",old_module_count:5,new_module_count:6,new_endpoint_count:11,new_native_stages:18,old_modules:[project.old_modules[0],...extras],new_modules:targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})),project_order:[...oldModules,...expectedModules],project_edges:Object.fromEntries([[foundation,[]],...extras.map(x=>[x.module,x.imports]),...targets.map(x=>[x.module,x.imports])]),qualification:"Foundation uses the unchanged original92 restorer. Four additional modules use already-intaken original Git members and receipts. No old compilation, replay, new intake, archive reconstruction or original endpoint request."});
 need("unchanged_foundation_project",eq(project.old_modules[0],JSON.parse(B.project.content).old_modules[0]));
 let seen=new Set();for(const n of project.old_modules.concat(project.new_modules)){need("topological:"+n.module,n.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(n.module);}
 files["scope.json"]=json(scope);files["PROJECT_CLOSURE.json"]=json(project);
 files["FULL_TYPE_INVENTORY.json"]=json({schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:6,new_endpoint_count:11,modules:types});
 files["INTAKE.json"]=B.intake.content;files["ADDITIONAL_ORIGINAL_IMPORTS.json"]=json(I.additional);
 files["restore_original_members.py"]=I.restorer;files["RESTORATION_DELTA.json"]=json(I.restorerDelta);files["RESTORATION_CONTRACT.json"]=json(I.restorationContract);files["RESTORATION_AUTHOR_CHECKS.json"]=json(I.restorationChecks);
 const grafts=JSON.parse(B.grafts.content);grafts.schema="p196-r95-affine-nine-consumers-original-git-bindings-v1";grafts.grafts=[...grafts.grafts,...I.additionalGrafts];
 need("eighty_original_grafts",grafts.grafts.length===80&&new Set(grafts.grafts.map(g=>g.path)).size===80);
 files["ORIGINAL_GIT_BINDINGS.json"]=json(grafts);files["original_provider.py"]=B.provider.content;
 const patches=[],wp=[];let controller=B.controller.content,workflow=B.workflow.content;
 const replace=(kind,id,before,after)=>{need(kind+"_"+id+"_different",typeof before==="string"&&before.length>0&&before!==after);const t=kind==="controller"?controller:workflow,n=t.split(before).length-1;need(kind+"_"+id+"_present",n>0);const u=t.split(before).join(after);(kind==="controller"?patches:wp).push({id,before,after,occurrences:n});if(kind==="controller")controller=u;else workflow=u;};
 const cp=(id,a,b)=>replace("controller",id,a,b),wy=(id,a,b)=>replace("workflow",id,a,b);
 cp("header",controller.split("\n")[1],'"""Inactive fixed six-module/full-eleven consumer gate with five original import-only modules."""');
 cp("fixed_modules",/EXPECTED_MODULES=\[[\s\S]*?\n\]/.exec(controller)[0],"EXPECTED_MODULES=[\n"+expectedModules.map(n=>" "+JSON.stringify(n)).join(",\n")+"\n]");
 cp("fixed_endpoints",/EXPECTED_ENDPOINTS=\[[\s\S]*?\n\]/.exec(controller)[0],"EXPECTED_ENDPOINTS=[\n"+endpointList.map(n=>" "+JSON.stringify(n)).join(",\n")+"\n]");
 cp("old_module_order","EXPECTED_OLD_MODULES=[FOUNDATION]","EXPECTED_OLD_MODULES=[\n"+oldModules.map(n=>" "+JSON.stringify(n)).join(",\n")+"\n]");
 cp("case_identity","nine-one-fifth-nine-two","affine-nine-consumers");
 cp("scope_schema_cardinality","affine-nine-consumers-fixed-three-scope-v1","affine-nine-consumers-fixed-six-scope-v1");
 cp("controller_filename","prepare_nine_one_fifth_nine_two_gate.py",C.controller);
 cp("scope_new_counts",'scope["new_module_count"]==3 and scope["new_endpoint_count"]==4','scope["new_module_count"]==6 and scope["new_endpoint_count"]==11');
 cp("scope_old_stages",'scope["old_module_count"]==1 and scope["new_native_stages"]==9','scope["old_module_count"]==5 and scope["new_native_stages"]==18');
 cp("review_new_counts",'review["new_module_count"]==3 and review["new_endpoint_count"]==4','review["new_module_count"]==6 and review["new_endpoint_count"]==11');
 cp("review_old_stages",'review["old_module_count"]==1 and review["new_native_stages"]==9','review["old_module_count"]==5 and review["new_native_stages"]==18');
 cp("project_module_counts",'project["old_module_count"]==1 and project["new_module_count"]==3','project["old_module_count"]==5 and project["new_module_count"]==6');
 cp("project_endpoint_stages",'project["new_endpoint_count"]==4 and project["new_native_stages"]==9','project["new_endpoint_count"]==11 and project["new_native_stages"]==18');
 cp("original_graft_schema","p196-r126-oldest-prefix-original-git-bindings-v1",grafts.schema);
 cp("original_graft_cardinality",'len(bindings["grafts"])==4','len(bindings["grafts"])==80');
 cp("target_indices","assert index in (0,1,2)","assert index in (0,1,2,3,4,5)");
 cp("review_additional_roles",'"original_graft_bindings":"ORIGINAL_GIT_BINDINGS.json"}','"original_graft_bindings":"ORIGINAL_GIT_BINDINGS.json",\n        "additional_original_imports":"ADDITIONAL_ORIGINAL_IMPORTS.json",\n        "additional_original_restorer":"restore_original_members.py"}');
 cp("prepare_additional_restore",'    assert set(old)=={FOUNDATION}\n    assert set(old)==set(EXPECTED_OLD_MODULES)',`    assert set(old)=={FOUNDATION}
    spec=importlib.util.spec_from_file_location("r95_affine_nine_original_members",HERE/"restore_original_members.py")
    adapter=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    extra=adapter.restore(HERE,CONTEXT,EVIDENCE,closure,old,{
        "ROOT":ROOT,"sha":sha,"digest":digest,"git":git,"check":check,"put":put,
        "record":record,"relative":relative,"is_hex":is_hex,"module_path":module_path,
        "observed_axioms":observed_axioms,"ALLOWED":ALLOWED,"FLAGS":FLAGS,"CAP":CAP,"BUDGET":BUDGET})
    assert set(extra)==set(EXPECTED_OLD_MODULES[1:])
    assert set(old)==set(EXPECTED_OLD_MODULES)`);
 cp("prepare_dependency_count","assert len(dependencies)==1 and set(dependencies)==set(EXPECTED_OLD_MODULES)","assert len(dependencies)==5 and set(dependencies)==set(EXPECTED_OLD_MODULES)");
 cp("context_restoration_bindings",'"project_closure_sha256":digest(PROJECT),"original_input_provenance":project["old_modules"],','"project_closure_sha256":digest(PROJECT),"original_input_provenance":project["old_modules"],\n            "additional_original_imports_sha256":digest(HERE/"ADDITIONAL_ORIGINAL_IMPORTS.json"),\n            "additional_original_restorer_sha256":digest(HERE/"restore_original_members.py"),');
 cp("context_old_module_count",'"old_module_count":1,"old_builds":0,"old_replays":0,"new_tool_builds":0,','"old_module_count":5,"old_builds":0,"old_replays":0,"new_tool_builds":0,');
 cp("context_source_object_count",'"source_object_files":2,"lake_trace_synthesized":False,"ledger_written":False})','"source_object_files":10,"lake_trace_synthesized":False,"ledger_written":False})');
 cp("native_old_context_count",'assert self.bound["old_module_count"]==1 and len(self.bound["dependencies"])==1','assert self.bound["old_module_count"]==5 and len(self.bound["dependencies"])==5\n        assert self.bound["additional_original_imports_sha256"]==digest(HERE/"ADDITIONAL_ORIGINAL_IMPORTS.json")\n        assert self.bound["additional_original_restorer_sha256"]==digest(HERE/"restore_original_members.py")');
 cp("native_stage_count","assert len(self.receipts)==9 and len(self.accepted)==3","assert len(self.receipts)==18 and len(self.accepted)==6");
 cp("native_endpoint_summary",'"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,','"modules":self.accepted,"endpoint_count":11,"explicit_imported_types":11,');
 cp("native_command_summary",'"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,','"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,');
 cp("native_old_file_summary",'"old_source_object_files_unchanged":2,','"old_source_object_files_unchanged":10,');
 cp("collector_audit_count","for index in range(1,4):","for index in range(1,7):");
 const inputNames=["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","restore_original_members.py"];
 const inputPins=Object.fromEntries(inputNames.map(n=>{const p=pin(files[n]);return[n,{bytes:p.bytes,sha256:p.sha256}];}));
 cp("input_pins",/INPUT_PINS=\{[\s\S]*?\n\}\nCONTROL_PATHS=/.exec(controller)[0],"INPUT_PINS="+JSON.stringify(inputPins,null,1)+"\nCONTROL_PATHS=");
 const executableNames=[...inputNames,"minimal-dependency-closure.json","original92_SHA256SUMS.json","original-foundation-acceptance.json","original_provider.py",C.controller,C.workflow_template,...targets.map(t=>t.original_source_review.local_file)];
 const controlNames=["scope.json",...executableNames,"CONTROL_DELTA.json","FUNCTION_BINDINGS.json","AUTHOR_CHECKS.json","READINESS.json","CONTROL_REVIEW_CONTRACT.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","CHECKPOINT.md"];
 cp("control_file_inventory",/CONTROL_FILES=\[[\s\S]*?\n\]/.exec(controller)[0],"CONTROL_FILES="+JSON.stringify(controlNames,null,1));
 cp("executable_file_inventory",/EXECUTABLE_INPUT_FILES=\[[\s\S]*?\n\]/.exec(controller)[0],"EXECUTABLE_INPUT_FILES="+JSON.stringify(executableNames,null,1));
 cp("target_descriptor",/TARGET_DESCRIPTOR_SHA="[0-9a-f]{64}"/.exec(controller)[0],'TARGET_DESCRIPTOR_SHA="'+descriptor+'"');
 wy("title",workflow.split("\n")[0],"name: Verify Serotine95 six affine consumers with eleven complete endpoints");
 wy("case_identity","nine-one-fifth-nine-two","affine-nine-consumers");
 wy("controller_filename","prepare_nine_one_fifth_nine_two_gate.py",C.controller);
 wy("preflight_label","Check three reviewed modules, five endpoints and genuine Foundation provenance","Check six reviewed modules, eleven endpoints and five original imports");
 wy("restoration_label","Restore accepted Foundation and original official runtime","Restore five accepted original modules and original official runtime");
 wy("native_label","Three strict compiles, official same-object replays and five-type imported audits","Six strict compiles, official same-object replays and eleven-type imported audits");
 const inverse=(t,ps,label)=>{for(const p of ps.slice().reverse()){need("inverse_"+label+"_"+p.id,t.split(p.after).length-1===p.occurrences);t=t.split(p.after).join(p.before);}return t;};
 need("controller_whole_inverse",inverse(controller,patches,"controller")===B.controller.content);
 need("workflow_whole_inverse",inverse(workflow,wp,"workflow")===B.workflow.content);
 files[C.controller]=controller;files[C.workflow_template]=workflow;
 const br=I.scan(B.controller.content),nr=I.scan(controller);
 need("controller_region_identity",eq(br.map(r=>[r.kind,r.name]),nr.map(r=>[r.kind,r.name])));
 const regions=br.map((r,i)=>({name:r.name,kind:r.kind,before:pin(r.body),after:pin(nr[i].body),byte_identical:r.body===nr[i].body}));
 const closureNames=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"],callables=regions.filter(r=>r.kind==="def"&&!closureNames.includes(r.name));
 const changed=callables.filter(x=>!x.byte_identical).map(x=>x.name);
 need("exact_changed_functions",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate.__init__","NativeGate.execute","collect"]));
 need("callable_count",callables.length===32);
 for(const n of["restore_original_imports","provider_module","native_limits","child_limits","observed_axioms","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage",...closureNames,"execute","main"])need("retained_runtime:"+n,regions.find(r=>r.name===n)?.byte_identical===true);
 need("fixed_aggregate_limits",controller.includes("CAP=8*1024**3\nBUDGET=1200")&&controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 const roleNames={controller:C.controller,original_provider:"original_provider.py",workflow:C.workflow_template,project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
 const roles=Object.fromEntries(Object.entries(roleNames).map(([k,n])=>[k,rolePin(n,files[n])]));
 const contract={schema:"p196-r95-affine-nine-consumers-control-review-contract-v1",required_schema:"p196-r95-affine-nine-consumers-control-review-v1",required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewed_commit:null,source_snapshot:null,reviewed_commit_instruction:"Bind the actual immutable executable source/control core. Final documentary child only binds that core; no executable/source/audit/review edits.",new_module_count:6,new_endpoint_count:11,new_native_stages:18,old_module_count:5,target_descriptor_sha256:descriptor,source_api_reviews_preserved:true,source_audit_changed:false,blockers:[],roles};
 files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 files["FUNCTION_BINDINGS.json"]=json({schema:"p196-affine-nine-consumers-function-bindings-v1",baseline_engine:C.baseline_core,whole_regions:regions.length,whole_callables:32,unchanged_whole_callables:callables.filter(r=>r.byte_identical).length,changed_whole_callables:changed,nested_closures:closureNames,regions});
 files["CONTROL_DELTA.json"]=json({schema:"p196-affine-nine-consumers-control-delta-v1",baseline_engine:C.baseline_core,baseline_final:C.baseline_final,controller:{baseline:pin(B.controller.content),current:pin(controller),ordered_substitutions:patches,whole_inverse_exact:true},workflow:{baseline:pin(B.workflow.content),current:pin(workflow),ordered_substitutions:wp,whole_inverse_exact:true},old_foundation_restore_changed:false,official_native_stage_changed:false,limits_or_parsers_changed:false,additional_restoration:rolePin("restore_original_members.py",I.restorer),new_original_acquisitions:0});
 const brPin={commit:I.baselineReview.commit,path:I.baselineReview.path,...pin(I.baselineReview.content)};
 files["BASELINE_BINDINGS.json"]=json({schema:"p196-affine-nine-consumers-baseline-v1",base_commit:C.base_commit,base_tree:C.base_tree,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,genuine_control_baseline:brPin,controller:{commit:B.controller.commit,path:B.controller.path,...pin(B.controller.content)},workflow:{commit:B.workflow.commit,path:B.workflow.path,...pin(B.workflow.content)},original_foundation_restoration_unchanged:true,additional_original_restoration_source:I.restorerDelta.baseline,actual_parent_comparison:{status:I.comparison.status,ahead_by:I.comparison.ahead_by,behind_by:I.comparison.behind_by,merge_base:I.comparison.merge_base_commit.sha,changed_paths:I.comparison.files.map(x=>x.filename)}});
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-affine-nine-consumers-source-bindings-v1",targets:sourceBindings,source_audit_changes:0,new_native_acceptance:false});
 files["METADATA_DELTA.json"]=json({schema:"p196-affine-nine-consumers-metadata-delta-v1",whole_frames:[["scope.json",B.scope],["PROJECT_CLOSURE.json",B.project],["FULL_TYPE_INVENTORY.json",B.types],["ORIGINAL_GIT_BINDINGS.json",B.grafts],["CONTROL_REVIEW_CONTRACT.json",B.contract]].map(([name,f])=>({name,before_origin:{commit:f.commit,path:f.path},before:f.content,after:files[name],before_pin:pin(f.content),after_pin:pin(files[name])})),unchanged:["INTAKE.json","original_provider.py","minimal-dependency-closure.json"],all_target_sources_audits_and_genuine_reviews_copied_byte_exact:true});
 files["READINESS.json"]=json({schema:"p196-affine-nine-consumers-readiness-v1",status:"INACTIVE_SOURCE_AND_OLD_OBJECTS_BOUND_CONTROL_REVIEWS_PENDING",source_snapshot:null,new_module_count:6,new_endpoint_count:11,new_native_stages:18,old_module_count:5,source_api_reviews:targets.map(t=>t.original_source_review),root_control_review:null,independent_control_review:null,original_custody_ready:true,accepted_module_reexecution:0,active_workflow_added:false});
 files["CHECKPOINT.md"]="# Six affine consumers: eleven full endpoints\n\nThis separate inactive packet fixes the order NineTwoSevenAffineIncomingProfile (full1), FourElevenThirteenAffineIncomingProfile (full1), TenTwelveElevenNineIncomingProfile (current2d95 full4), NineFourteenTenTwoIncomingProfile (full1), ThirteenEighteenIncomingObstruction (full2), and repaired Source35FifthColumnConstraint (full2) LAST. Every actual paired source/audit and genuine independent source review is copied without edits.\n\nExactly five original modules are import-only: Foundation, GrowingNineUpperCutBoundary, OuterOneThreeColumnImage, Actual196OuterOneGlobal, and ReturnedNineFourteenIncomingProfile. The Foundation original92 restorer is byte-identical. Four additional source/object pairs are restored from previously intaken immutable Git members, authenticated completed intake reports, original receipts, full audit text, original stage logs and immutable object hashes. No ZIP or chunks are reconstructed, no original endpoint is requested, and no accepted module is rebuilt or replayed. The adapter transparently reuses the established75f80 accepted-module validator with three exact transport/provenance substitutions; new entry/transport glue is separately reviewable.\n\nThe5013 strict native stage, official checker, complete imported-type/axiom parser, limits, process-group handling and failure collector are preserved. Counts are six new modules, eleven endpoints, eighteen stages and ten old source/object files. Aggregate native budget remains1200 seconds, one CPU and8GiB. The scope stays UNFROZEN, current control approvals and activation base remain null, and only a workflow template is published.\n\nOriginal51931467512 accepted repaired NineOne, failed the old Source35 proof, and left NineTwo unattempted. Accepted NineOne is excluded. Current Source35 f2ead preserves its full two statements/audit and has genuine R134 b8e0 review. The protected source35 actual-caller attachment and growing-parent width transfer remain outstanding; scalar profile verification alone does not supply them. P196 remains unresolved.\n";
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-affine-nine-consumers-lineage-v1",saved_failure:{commit:"b475269e216d4682555323edcefdc079264a2966",path:"research/checkpoints/serotine95-nine-one-fifth-nine-two-native-gate/evidence/run-51931467512-1/SOURCE35_ORIGINAL_DIAGNOSTICS.txt",git_blob:"918d428bda1bbfe1fc9c69d37de88911e11777c7",bytes:8816,sha256:"34c20f71dbd7501b9ab61890698d8156bc5cdcf3b7c422f03a43e3e76d646846"},accepted_nine_one_excluded:true,source35_repair_pair:expectedOrigins[5],source35_genuine_peer:targets[5].original_source_review,source35_last:true,all_old_modules_import_only:oldModules,original_acquisitions:0,native_commands:0});
 files["baseline/prepare_nine_one_fifth_nine_two_gate.py"]=B.controller.content;files["baseline/research-serotine95-nine-one-fifth-nine-two.yml.txt"]=B.workflow.content;files["baseline/COMBINED_CONTROL_REVIEW.json"]=I.baselineReview.content;
 files["baseline/restore_width21_original_inputs.py"]=I.originalRestorer.content;
 need("base_contains_engine",I.comparison.status==="ahead"&&I.comparison.behind_by===0&&I.comparison.merge_base_commit.sha===C.baseline_core);
 need("no_lean_tools_change",I.comparison.files.every(x=>!x.filename.startsWith("lean/")&&!x.filename.startsWith("tools/")));
 need("no_active_lane_workflow",eq(I.workflows.filter(x=>x.name.startsWith("research-serotine95-")).map(x=>x.name),["research-serotine95-metadata.yml"]));
 for(const g of JSON.parse(B.grafts.content).grafts){const meta=I.baselineMetadata.find(x=>x.name===g.path);need("foundation_graft:"+g.path,meta?.sha===g.git_blob&&meta?.size===g.bytes);}
 need("no_accepted_nine_one_target",targets.every(t=>t.module!=="P196.Actual196NongrowthAdjacency.NineFourteenOneElevenIncomingProfile"));
 need("all_check_ids_unique",new Set(checks.map(x=>x.id)).size===checks.length);
 const graftElements=grafts.grafts.map(g=>({path:C.prefix+"/"+g.path,mode:"100644",type:"blob",sha:g.git_blob}));
 graftElements.push({path:C.prefix+"/minimal-dependency-closure.json",mode:"100644",type:"blob",sha:B.closure.sha});
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-affine-nine-consumers-author-checks-v1",status:"STATIC_PREPARATION_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,original_restoration_static_checks:I.restorationChecks.checks_passed,native_actions:0,original_endpoint_calls:0,original_byte_intake_invocations:0,independent_control_review:false});
 files["INPUT_MANIFEST.json"]=json({schema:"p196-affine-nine-consumers-input-manifest-v1",source_snapshot:null,roles,targets:sourceBindings,original_grafts:grafts.grafts,original_intake_reports:I.additional.modules.map(s=>s.intake_review),original_restorer_baseline:I.restorerDelta.baseline});
 files["PREPARATION_MANIFEST.json"]=json({schema:"p196-affine-nine-consumers-preparation-manifest-v1",status:"COMPLETE_INACTIVE_PACKET_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.base_commit,parent_tree:C.base_tree,reviewed_engine:C.baseline_core,baseline_control_review:brPin,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:C.counts,target_descriptor_sha256:descriptor,controller_patches:patches.length,workflow_patches:wp.length,complete_callable_regions:32,unchanged_callable_regions:callables.filter(r=>r.byte_identical).length,changed_callable_regions:changed,source_api_reviews:targets.map(t=>t.original_source_review),control_roles:roles,author_checks:{checks_passed:checks.length,checks_failed:0},pending_control_reviews:true,source_audit_changes:0,original_runtime_or_foundation_changes:0,active_workflow_added:false,operations:{native:0,original_artifact:0,original_log:0,original_validator:0,old_proof_replay:0,ref_mutation:0},grafts:graftElements});
 return{files,graftElements,checks,targets,types,descriptor,roles,controllerPatches:patches,workflowPatches:wp,functionBindings:regions};
}
