function verifyFourBaseline(I,H,U){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),B=I.baseline_files,id=I.identity;
 C("fixed4/full4/12/old6/111",U.same(id.fixed_counts,{new_modules:4,full_public_endpoints:4,stages:12,old_imports:6,grafts:111}));
 C("reviewed baseline identity",id.baseline_core==="99e42cc793b20ce98352dc3ddb904543f6dc0b92"&&id.baseline_final==="0a1e6edd787d2f9077c1cb07f8ee96531df88cd3");
 C("actual retired base identity",id.inactive_base==="8f890395e2d699a5a74602965b9b3e01ef4cfba3"&&I.inactive_commit.sha===id.inactive_base&&I.inactive_commit.tree.sha===id.inactive_tree&&U.same(I.inactive_commit.parents.map(x=>x.sha),["f1a8f3a30af6d987e3ab11f3a9e81ba158ff8436"]));
 for(const[name,r]of Object.entries(B)){
  const h=H(r.content),m=I.baseline_final_directory.tree.find(x=>x.path===name),n=I.inactive_directory.tree.find(x=>x.path===name);
  C("complete baseline text "+name,h.bytes===r.pin.bytes&&h.sha256===r.pin.sha256&&h.git_blob===r.pin.git_blob);
  C("actual baseline path "+name,m?.sha===h.git_blob&&m.size===h.bytes);
  if(name!=="scope.json")C("retired base exact baseline bytes "+name,n?.sha===h.git_blob&&n.size===h.bytes);
 }
 const bs=JSON.parse(B["scope.json"].content),bc=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content);
 for(const[label,r]of [["independent",I.baseline_peer],["root",I.baseline_root]]){
  const v=JSON.parse(r.content),h=H(r.content);
  C("genuine baseline text "+label,h.bytes===r.pin.bytes&&h.sha256===r.pin.sha256&&h.git_blob===r.pin.git_blob);
  C("genuine baseline status "+label,v.schema===bc.required_schema&&v.status===bc.required_status&&v.checks_failed===0&&v.blockers.length===0);
  C("genuine baseline exact core "+label,v.reviewed_commit===id.baseline_core&&v.source_snapshot===id.baseline_core);
  C("genuine baseline counts "+label,v.new_module_count===6&&v.new_endpoint_count===7&&v.new_native_stages===18&&v.old_module_count===6);
  for(const[role,p]of Object.entries(bc.roles)){const g=v[role];C("genuine baseline complete role "+label+"/"+role,g.bytes===p.bytes&&g.sha256===p.sha256&&(g.git_blob||g.git_blob_sha1)===p.git_blob);}
 }
 for(const[key,r]of [["result",I.accepted_result],["executed_scope",I.executed_scope]]){const h=H(r.content);C("exact saved "+key,h.bytes===r.pin.bytes&&h.sha256===r.pin.sha256&&h.git_blob===r.pin.git_blob);}
 const r=JSON.parse(I.accepted_result.content),s=JSON.parse(I.executed_scope.content);
 C("actual633 accepted original receipt",r.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&r.checks_passed===633&&r.checks_failed===0&&r.full_cohort_native_acceptance===true&&r.accepted_module_count===6&&r.accepted_endpoint_count===7&&r.native_stage_count===18);
 C("actual original identity",r.identity.run_id===52028482391&&r.identity.job_id===160868978678&&r.identity.run_attempt===1&&r.identity.head==="f1a8f3a30af6d987e3ab11f3a9e81ba158ff8436");
 C("actual complete accepted partition",U.same(r.partition.accepted,bs.targets.map(x=>x.module))&&r.partition.failed.length===0&&r.partition.unattempted.length===0&&r.partition.incomplete_unaccepted.length===0);
 for(let n=0;n<6;n++){const a=r.accepted[n],t=bs.targets[n];C("accepted source and complete endpoint "+n,a.module===t.module&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_sha256===t.source_sha256&&a.source_bytes===t.source_bytes&&U.same(a.endpoints,t.endpoints)&&a.explicit_imported_types===t.explicit_imported_types);C("accepted three PASS stages "+n,a.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS"));}
 const freeze=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 C("executed scope same complete targets",s.source_commit===id.baseline_core&&U.same(s.targets,bs.targets));
 C("executed scope only freeze leaves",Object.keys(bs).every(k=>freeze.has(k)||U.same(bs[k],s[k])));
 C("48 measured distinct accepted exclusions",I.baseline_known_accepted.length===42&&U.same(I.known_accepted,I.baseline_known_accepted.concat(r.partition.accepted))&&I.known_accepted.length===48&&new Set(I.known_accepted).size===48);
 C("unchanged111 original graft tree",I.original_member_subtree.baseline.sha===I.original_member_subtree.inactive.sha&&I.original_member_subtree.inactive.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 for(const x of I.selected)C("immutable current source review final "+x.module,/^[a-f0-9]{40}$/.test(x.peer_final));
 for(const x of I.reachability.required_ancestor_paths){const a=x.path_from_intended_parent;C("actual source/report parent path "+x.role+"/"+(x.module||x.sha),Array.isArray(a)&&a.length>0&&id.intended_core_parents.includes(a[0])&&a[a.length-1]===x.sha&&a.slice(0,-1).every((sha,n)=>I.ancestry_metadata[sha]?.parents.some(p=>p.sha===a[n+1])));}
 C("primary publication parent is actual retired base",id.intended_core_parents[0]===id.inactive_base&&U.same(id.intended_core_parents,I.reachability.intended_core_parents));
 C("all restricted operations zero",Object.values(I.operations).every(x=>x===0));
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}

function buildFourSelectedBindings(I,H,parse,U){
"use strict";
const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),pin=r=>({commit:r.commit,path:r.path,...r.pin});
const targets=[],modules=[],sourceBindings=[];
C("fixed four selected source pairs",I.selected.length===4);
for(let n=0;n<I.selected.length;n++){
 const r=I.selected[n],peer=JSON.parse(r.peer.content),module=r.module,name=module.split(".").pop(),full=U.fullAudit(r.source.content,r.audit.content,module,parse),prints=t=>(t.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),imports=(r.source.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7));
 for(const role of ["source","audit","peer"]){const h=H(r[role].content);C("complete original "+n+"/"+role,h.bytes===r[role].pin.bytes&&h.sha256===r[role].pin.sha256&&h.git_blob===r[role].pin.git_blob);}
 C("exact assigned pair "+n,r.pair===I.identity.selected_pairs[n]&&r.source.commit===r.pair&&r.audit.commit===r.pair);
 C("genuine source pass "+n,peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===r.pair&&peer.module===module&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"]){const p=peer[role];C("genuine exact original "+n+"/"+role,p.commit===r[role].commit&&p.path===r[role].path&&p.bytes===r[role].pin.bytes&&p.sha256===r[role].pin.sha256&&p.git_blob_sha1===r[role].pin.git_blob);}
 C("Foundation-only import "+n,U.same(imports,["P196.Foundations.LychrelDigitSums"]));
 C("audit sole current import "+n,U.same((r.audit.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[module]));
 const endpoints=full.map(x=>x.endpoint),sp=prints(r.source.content),ap=prints(r.audit.content),resolved=sp.map(x=>x.includes(".")?x:module+"."+x),v={module,endpoints,full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
 C("ordered complete endpoint set "+n,U.same(endpoints,peer.endpoints)&&endpoints.length===1);
 C("literal source namespace "+n,U.same(r.source.content.match(/^namespace .+$/gm),["namespace "+module])&&U.same(r.source.content.match(/^end .+$/gm),["end "+module]));
 C("source and audit axiom commands "+n,U.same(resolved,endpoints)&&U.same(ap,endpoints));
 const ns=r.source.content.indexOf("namespace "+module+"\n"),ne=r.source.content.lastIndexOf("end "+module);
 C("source axiom commands inside namespace "+n,[...r.source.content.matchAll(/^#print axioms .+$/gm)].every(x=>x.index>ns&&x.index<ne));
 for(const f of full){
  v.full_public_types[f.endpoint]=f.raw_public_type.trim();v.full_expanded_types[f.endpoint]=f.raw_audit_type.trim();v.raw_public_types[f.endpoint]=f.raw_public_type;v.raw_expanded_types[f.endpoint]=f.raw_audit_type;
  C("literal full type equality "+f.endpoint,f.raw_public_type===f.raw_audit_type);
  C("genuine full public type "+f.endpoint,peer.full_public_types[f.endpoint]===f.raw_public_type.trim());
  C("genuine literal raw public and audit types "+f.endpoint,peer.raw_public_types[f.endpoint]===f.raw_public_type&&peer.raw_expanded_types[f.endpoint]===f.raw_audit_type);
  C("genuine full audit type "+f.endpoint,peer.full_expanded_types[f.endpoint]===f.raw_audit_type.trim());
  C("full caller application "+f.endpoint,f.application.trim().split(/\s+/).join(" ")===[f.endpoint,...f.arguments].join(" "));
  C("genuine caller count "+f.endpoint,peer.explicit_argument_counts[f.endpoint]===f.arguments.length);
 }
 const sourceReview={...pin(r.peer),local_file:"reviews/"+name+".COMBINED_REVIEW.json"};
 targets.push({module,endpoints,source_origin_commit:r.source.commit,source_origin_path:r.source.path,source_path:I.identity.gate_prefix+"/sources/"+name+".lean.txt",source_bytes:r.source.pin.bytes,source_sha256:r.source.pin.sha256,source_git_blob:r.source.pin.git_blob,audit_origin_commit:r.audit.commit,audit_origin_path:r.audit.path,audit_path:I.identity.gate_prefix+"/sources/ImportedAudit"+(n+1)+".lean.txt",audit_bytes:r.audit.pin.bytes,audit_sha256:r.audit.pin.sha256,audit_git_blob:r.audit.pin.git_blob,imports,source_axiom_commands:sp,audit_axiom_commands:ap,source_axiom_namespace:module,source_axiom_resolved_endpoints:resolved,explicit_imported_types:endpoints.length,original_source_review:sourceReview,source_or_audit_edited:false});
 modules.push(v);
 sourceBindings.push({module,source_origin:pin(r.source),audit_origin:pin(r.audit),source_review:sourceReview,author_final:r.author_final,genuine_source_review_final:r.peer_final,...v,caller_arguments:Object.fromEntries(full.map(x=>[x.endpoint,x.arguments])),raw_type_convention:"The native inventory retains the exact interval after the theorem/example name and before ':='. A source review may separately document exclusion of the delimiter-leading space; complete trimmed types and both literal source/audit intervals agree.",peer_raw_public_types:peer.raw_public_types,peer_raw_expanded_types:peer.raw_expanded_types,source_author:peer.source_author,source_reviewer:peer.reviewer});
}
const count=modules.reduce((a,x)=>a+x.endpoints.length,0);
C("exact full4 cardinality",count===4);
const inventory={schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:4,new_endpoint_count:4,modules},project=clone(JSON.parse(I.baseline_files["PROJECT_CLOSURE.json"].content)),prior=project.new_modules.map(x=>x.module),oldEdges=clone(project.project_edges);
project.new_module_count=4;project.new_endpoint_count=4;project.new_native_stages=12;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(x=>x.module).concat(targets.map(x=>x.module));project.project_edges={};
for(const [m,deps]of Object.entries(oldEdges))if(!prior.includes(m))project.project_edges[m]=deps;
for(const t of targets)project.project_edges[t.module]=t.imports;
C("closed topological project",Object.entries(project.project_edges).every(([m,deps])=>deps.every(d=>project.project_order.indexOf(d)>=0&&project.project_order.indexOf(d)<project.project_order.indexOf(m))));
C("unchanged original six modules",U.same(project.old_modules,JSON.parse(I.baseline_files["PROJECT_CLOSURE.json"].content).old_modules)&&project.old_module_count===6);
C("no accepted target replay",targets.every(t=>!I.known_accepted.includes(t.module)));
const result={targets,descriptor:H(U.stable(targets)).sha256,inventory:{content:json(inventory),pin:H(json(inventory))},project:{content:json(project),pin:H(json(project))},sourceBindings,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
if(result.checks_failed){const e=new Error("Selected source bindings failed");e.result=result;throw e;}return result;
}


function adaptFourController(I,S,H,U,pythonRegions){
"use strict";
const B=I.baseline_files,old=B["prepare_affine_nine_consumers_gate.py"].content,ow=B["research-serotine95-affine-nine-consumers.yml.txt"].content,patches=[],wp=[],checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),add=(reason,before,after)=>patches.push({reason,before,after}),fmt=(name,value)=>name+"="+JSON.stringify(value,null,1);
const reviews=S.targets.map(t=>t.original_source_review.local_file),oldReviews=JSON.parse(B["scope.json"].content).targets.map(t=>t.original_source_review.local_file);
add("Fixed cohort display only",'"""Inactive six new modules/full-seven successor with six original import-only modules."""','"""Inactive four new modules/full-four successor with six original import-only modules."""');
add("Exact selected module order",fmt("EXPECTED_MODULES",U.assignment(old,"EXPECTED_MODULES")),fmt("EXPECTED_MODULES",S.targets.map(x=>x.module)));
add("Exact four complete endpoints",fmt("EXPECTED_ENDPOINTS",U.assignment(old,"EXPECTED_ENDPOINTS")),fmt("EXPECTED_ENDPOINTS",S.targets.flatMap(x=>x.endpoints)));
add("Exact current four-target descriptor",'TARGET_DESCRIPTOR_SHA="'+U.assignment(old,"TARGET_DESCRIPTOR_SHA")+'"','TARGET_DESCRIPTOR_SHA="'+S.descriptor+'"');
const ip=U.assignment(old,"INPUT_PINS"),np=JSON.parse(JSON.stringify(ip));np["PROJECT_CLOSURE.json"]={bytes:S.project.pin.bytes,sha256:S.project.pin.sha256};np["FULL_TYPE_INVENTORY.json"]={bytes:S.inventory.pin.bytes,sha256:S.inventory.pin.sha256};
add("Only project and complete-type input pins",fmt("INPUT_PINS",ip),fmt("INPUT_PINS",np));
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
 const arr=U.assignment(old,name);let expanded=false;const next=[];
 for(const x of arr){if(oldReviews.includes(x)){if(!expanded){next.push(...reviews);expanded=true;}}else next.push(x);}
 if(!expanded)throw Error("Prior review list absent "+name);
 add("Exact selected review filenames in "+name,fmt(name,arr),fmt(name,next));
}
const scalar=[
 ['assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-six-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-four-scope-v1"'],
 ['assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==7','assert scope["new_module_count"]==4 and scope["new_endpoint_count"]==4'],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==18','assert scope["old_module_count"]==6 and scope["new_native_stages"]==12'],
 ['assert review["new_module_count"]==6 and review["new_endpoint_count"]==7','assert review["new_module_count"]==4 and review["new_endpoint_count"]==4'],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==18','assert review["old_module_count"]==6 and review["new_native_stages"]==12'],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==6','assert project["old_module_count"]==6 and project["new_module_count"]==4'],
 ['assert project["new_endpoint_count"]==7 and project["new_native_stages"]==18','assert project["new_endpoint_count"]==4 and project["new_native_stages"]==12'],
 ['assert index in (0,1,2,3,4,5)','assert index in (0,1,2,3)'],
 ['assert len(self.receipts)==18 and len(self.accepted)==6','assert len(self.receipts)==12 and len(self.accepted)==4'],
 ['"modules":self.accepted,"endpoint_count":7,"explicit_imported_types":7,','"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,'],
 ['"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,','"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,'],
 ['for index in range(1,7):','for index in range(1,5):']
];
for(const [before,after]of scalar)add("Fixed scope/cardinality literal",before,after);
const controller=U.forward(old,patches);
C("exact19 bounded controller substitutions",patches.length===19);C("whole controller inverse",U.forward(controller,patches,true)===old);
const wd=[
 ["name: Verify Serotine95 six new affine consumers with seven complete endpoints","name: Verify Serotine95 four new affine consumers with four complete endpoints"],
 ["      - name: Check six reviewed modules, seven endpoints and six original imports","      - name: Check four reviewed modules, four endpoints and six original imports"],
 ["      - name: Six strict compiles, official same-object replays and seven-type imported audits","      - name: Four strict compiles, official same-object replays and four-type imported audits"]
];
for(const [before,after]of wd)wp.push({reason:"Selected cohort display only",before,after});
const workflow=U.forward(ow,wp);C("whole workflow inverse",U.forward(workflow,wp,true)===ow);C("exact3 display-only workflow substitutions",wp.length===3);
const before=pythonRegions(old),after=pythonRegions(controller);
C("all35 controller regions retained",before.length===35&&after.length===35&&before.every((x,n)=>x.name===after[n].name&&x.kind===after[n].kind));
const regions=before.map((b,n)=>({name:b.name,kind:b.kind,before:H(b.body),after:H(after[n].body),unchanged:b.body===after[n].body})),nested=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"],callables=regions.filter(x=>x.kind==="def"&&!nested.includes(x.name)),changed=callables.filter(x=>!x.unchanged).map(x=>x.name);
C("only five bounded callable count changes",U.same(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
C("27 of32 whole callables exact",callables.length===32&&callables.filter(x=>x.unchanged).length===27);
C("both nested closures exact",regions.filter(x=>nested.includes(x.name)).every(x=>x.unchanged));
C("all original-module and native limit constants exact",["EXPECTED_OLD_MODULES","FLAGS","CAP","BUDGET","CLOSURE_SHA","PROVIDER_SHA","VERIFIER_SHA","BRANCH","WORKFLOW","FREEZE_FIELDS"].every(name=>old.match(new RegExp("^"+name+"=.*$","m"))?.[0]===controller.match(new RegExp("^"+name+"=.*$","m"))?.[0]));
const result={controller:{content:controller,pin:H(controller)},workflow:{content:workflow,pin:H(workflow)},patches,workflow_patches:wp,regions,whole_callable_count:callables.length,unchanged_callable_count:callables.filter(x=>x.unchanged).length,nested_closures:2,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
if(result.checks_failed){const e=new Error("Controller adaptation failed");e.result=result;throw e;}return result;
}

function assembleFourControlFiles(I,S,A,H){
 const files={},put=(n,t)=>{if(files[n]!==undefined)throw Error("Duplicate path "+n);files[n]=t;},json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),pin=r=>({commit:r.commit,path:r.path,...r.pin}),B=I.baseline_files,id=I.identity,P=id.gate_prefix,base=id.baseline_copy_directory;
 for(const[n,r]of Object.entries(B))put(base+"/"+n,r.content);
 for(const[n,r]of [["COMBINED_CONTROL_REVIEW.json",I.baseline_peer],["ROOT_CONTROL_REVIEW.json",I.baseline_root],["ORIGINAL_RESULT.json",I.accepted_result],["EXECUTED_SCOPE.json",I.executed_scope]])put(base+"/"+n,r.content);
 put(base+"/PUBLICATION_CUSTODY_QUALIFICATION.json",json(I.baseline_publication_qualification));
 put("prepare_affine_nine_consumers_gate.py",A.controller.content);put("research-serotine95-affine-nine-consumers.yml.txt",A.workflow.content);put("FULL_TYPE_INVENTORY.json",S.inventory.content);put("PROJECT_CLOSURE.json",S.project.content);
 for(const n of ["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json"])put(n,B[n].content);
 for(let n=0;n<I.selected.length;n++){const x=I.selected[n],short=x.module.split(".").pop();put("sources/"+short+".lean.txt",x.source.content);put("sources/ImportedAudit"+(n+1)+".lean.txt",x.audit.content);put("reviews/"+short+".COMBINED_REVIEW.json",x.peer.content);}
 const scope=clone(JSON.parse(B["scope.json"].content));
 Object.assign(scope,{schema:"p196-r95-affine-nine-consumers-fixed-four-scope-v1",status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets:S.targets,new_module_count:4,new_endpoint_count:4,new_native_stages:12});
 put("scope.json",json(scope));
 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"},contract=clone(JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content));
 Object.assign(contract,{reviewed_commit:null,source_snapshot:null,new_module_count:4,new_endpoint_count:4,new_native_stages:12,target_descriptor_sha256:S.descriptor});
 for(const[role,n]of Object.entries(roles))contract.roles[role]={path:P+"/"+n,...H(files[n])};
 put("CONTROL_REVIEW_CONTRACT.json",json(contract));
 const authorship={control_preparer:"Incoming /root/incoming_repair_gate",source_preparation_edits:0,source_roles:I.selected.map(x=>{const r=JSON.parse(x.peer.content);return{module:x.module,source_author:r.source_author||"R134 /root/verification_access",genuine_source_reviewer:r.reviewer||"R126 /root/earlier_witness_source",genuine_report:pin(x.peer),preparer_prior_source_role:["P196.Actual196NongrowthAdjacency.FiveTwoSixAffineIncomingProfile","P196.Actual196NongrowthAdjacency.OneFiveSixAffineIncomingProfile"].includes(x.module)?"Earlier genuine source/API reviewer":"No new source authorship claimed"};}),disclosure:"Incoming authors these current controls and previously genuinely reviewed FiveTwoSix and OneFiveSix. The four source pairs remain unchanged. Existing genuine source reviews are reused as source/API evidence; their mathematical checks and accepted donors are not rerun. Root and a separate current control reviewer must review this actual packet before activation."};
 put("SOURCE_API_BINDINGS.json",json({schema:"p196-four-affine-incoming-source-api-bindings-v1",targets:S.sourceBindings,authorship,preparer_source_edit:false,mathematical_review_reexecution:false}));
 const counts={new_modules:4,new_endpoints:4,new_stages:12,old_imports:6};
 const delta={schema:"p196-four-affine-incoming-control-delta-v1",baseline:{core:id.baseline_core,final:id.baseline_final,genuine_independent:pin(I.baseline_peer),genuine_root:pin(I.baseline_root),current_genuine_final:id.baseline_current_joint_final,actual_accepted_evidence:pin(I.accepted_result)},controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...A.controller.pin},patches:A.patches,complete_before:B["prepare_affine_nine_consumers_gate.py"].content,complete_after:A.controller.content,inverse_recovers_complete_baseline:true},workflow:{before:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:{path:P+"/research-serotine95-affine-nine-consumers.yml.txt",...A.workflow.pin},patches:A.workflow_patches,complete_before:B["research-serotine95-affine-nine-consumers.yml.txt"].content,complete_after:A.workflow.content,inverse_recovers_complete_baseline:true},restorer:{before:pin(B["restore_original_members.py"]),after:{path:P+"/restore_original_members.py",...H(files["restore_original_members.py"])},changed:false,substitutions:0},counts:{before:{new_modules:6,new_endpoints:7,new_stages:18,old_imports:6},after:counts},source_edits_by_preparer:0};
 put("CONTROL_DELTA.json",json(delta));
 put("FUNCTION_BINDINGS.json",json({schema:"p196-four-affine-incoming-function-bindings-v1",controller:{before:delta.controller.before,after:delta.controller.after,regions:A.regions,total_regions:35,unchanged_regions:A.regions.filter(x=>x.unchanged).length,whole_callables:32,unchanged_whole_callables:27,nested_closures:2,unchanged_nested_closures:2},restoration_routines_unchanged:true,original_provider_unchanged:true}));
 return{files,roles,scope,contract,authorship,delta,counts};
}

function addFourDocumentation(I,S,A,O,H,U){
const files={...O.files},json=x=>JSON.stringify(x,null,2)+"\n",pin=r=>({commit:r.commit,path:r.path,...r.pin}),put=(n,t)=>{if(files[n]!==undefined)throw Error("Duplicate path "+n);files[n]=t;},id=I.identity,B=I.baseline_files,result=JSON.parse(I.accepted_result.content),counts=O.counts;
put("NATIVE_ATTEMPT_LINEAGE.json",json({schema:"p196-four-affine-incoming-native-lineage-v1",prior:{receipt:pin(I.accepted_result),identity:result.identity,status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,accepted_module_count:6,accepted_endpoint_count:7,native_stage_count:18,partition:result.partition,accepted_records:result.accepted,original_terminal_requests_by_root:1,original_parser_invocations_by_root:1,original_payloads_read_by_preparer:0},known_accepted_targets_excluded:I.known_accepted,successor:{counts,selected_modules:S.targets.map(x=>x.module),new_original_objects_required:0,current_native_acceptance:false},accepted_proof_reexecutions:0,original_requests:0,native_actions:0,original_transcript_reparsed:false}));
put("BASELINE_BINDINGS.json",json({schema:"p196-four-affine-incoming-baseline-bindings-v1",reviewed_core:id.baseline_core,documentary_final:id.baseline_final,genuine_control:pin(I.baseline_peer),genuine_root_control:pin(I.baseline_root),current_genuine_joint_final:id.baseline_current_joint_final,original_report_provenance:I.baseline_publication_qualification.joint_final.original_report_provenance,actual_base:id.inactive_base,actual_base_tree:id.inactive_tree,baseline_native_outcome:result.status,saved_original_acceptance:pin(I.accepted_result),original_member_subtree_unchanged:I.original_member_subtree,unchanged_grafts:111,actual_accepted_exclusions:48,acceptance_count_is_measured_not_predicted:true,current_source_reviews:I.selected.map(x=>pin(x.peer))}));
put("READINESS.json",json({schema:"p196-four-affine-incoming-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:S.descriptor,source_review_count:4,complete_public_type_count:4,old_original_imports:6,old_original_grafts:111,measured_accepted_targets_excluded:48,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0,required_source_review_ancestors:I.selected.map(x=>x.peer_final),current_control_reviews_must_be_activation_ancestors:true}));
put("REACHABILITY_REQUIREMENTS.json",json({schema:"p196-four-affine-incoming-reachability-v1",planned_core_parents:id.intended_core_parents,selected_source_and_report_paths:I.reachability.required_ancestor_paths,metadata_paths_authenticate_existing_ancestors_only:true,core_publication_metadata_must_authenticate_actual_parent_vector:true,required_current_source_review_finals:I.selected.map(x=>x.peer_final),current_control_review_commits_pending:true,activation_policy:"Both actual current control-review finals and all selected source/report commits must be actual ancestors of eventual activation. Root alone freezes the current expected head after both genuine control reviews. No preflight fetch may rely on an unadvertised commit.",baseline_custody_amendment_preserved:true,source_and_control_edits_after_core:false,ref_actions:0}));
put("PREPARER_READ_QUALIFICATIONS.json",json(I.read_qualifications));
const frames=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_API_BINDINGS.json","CONTROL_REVIEW_CONTRACT.json"].map(name=>({path:name,complete_before:B[name].content,complete_after:files[name],before:H(B[name].content),after:H(files[name]),semantic_changes:U.semanticChanges(JSON.parse(B[name].content),JSON.parse(files[name]))}));
put("METADATA_DELTA.json",json({schema:"p196-four-affine-incoming-metadata-delta-v1",frames,source_edits:0,old_original_import_bindings_changed:false}));
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
for(const[role,name]of Object.entries(O.roles)){const r=O.contract.roles[role],h=H(files[name]);C("current complete role binding "+role,r.bytes===h.bytes&&r.sha256===h.sha256&&r.git_blob===h.git_blob&&r.path===id.gate_prefix+"/"+name);}
C("all four source reviews present unchanged",I.selected.every(x=>files["reviews/"+x.module.split(".").pop()+".COMBINED_REVIEW.json"]===x.peer.content));
C("all eight source/audit files unchanged",I.selected.every((x,n)=>files["sources/"+x.module.split(".").pop()+".lean.txt"]===x.source.content&&files["sources/ImportedAudit"+(n+1)+".lean.txt"]===x.audit.content));
C("four source reviews are bound in descriptor",S.targets.every(t=>t.original_source_review.commit&&t.original_source_review.local_file));
const bc=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content);
C("standard current control schema preserved",O.contract.required_schema===bc.required_schema&&O.contract.required_status===bc.required_status&&O.contract.old_module_count===6&&Object.keys(O.contract.roles).length===8);
C("approvals and activation unbound",O.scope.status==="UNFROZEN"&&O.scope.source_commit===null&&O.scope.activation_base===null&&O.scope.root_control_review===null&&O.scope.independent_control_review===null&&O.contract.reviewed_commit===null&&O.contract.source_snapshot===null);
C("whole source and audit inventory cardinality",Object.keys(files).filter(x=>x.startsWith("sources/")).length===8&&Object.keys(files).filter(x=>x.startsWith("reviews/")).length===4);
C("all restoration files unchanged",["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json"].every(n=>files[n]===B[n].content));
return{...O,files,checks};
}

function finalizeFourPacket(I,S,A,O,V,H){
const checks=[...V.checks,...S.checks,...A.checks,...O.checks],summary={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length},files={...O.files},json=x=>JSON.stringify(x,null,2)+"\n",id=I.identity,pin=r=>({commit:r.commit,path:r.path,...r.pin});
if(summary.checks_failed){const e=new Error("Current four preparation failed");e.result={...summary,checks};throw e;}
files["AUTHOR_CHECKS.json"]=json({schema:"p196-four-affine-incoming-author-static-checks-v1",...summary,checks,interpretation:"Preparation-only source, metadata and exact-control checks. No Lean process, compiler, native replay, original parser or scalar diagnostic was invoked."});
files["PREPARATION_MANIFEST.json"]=json({schema:"p196-four-affine-incoming-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,counts:O.counts,target_descriptor_sha256:S.descriptor,baseline_core:id.baseline_core,baseline_final:id.baseline_final,preparation_evidence_base:id.inactive_base,preparation_evidence_tree:id.inactive_tree,publication_parent:id.intended_core_parents[0],additional_ancestry:id.intended_core_parents.slice(1),known_accepted_targets_excluded:I.known_accepted,actual_prior_accepted_modules:6,actual_prior_accepted_endpoints:7,actual_prior_failed:[],actual_prior_unattempted:[],controller_substitutions:19,workflow_substitutions:3,total_regions:35,unchanged_regions:A.regions.filter(x=>x.unchanged).length,whole_callables:32,unchanged_callables:27,nested_closures:2,unchanged_nested_closures:2,old_imports:6,old_grafts:111,source_review_count:4,genuine_source_reports:I.selected.map(x=>pin(x.peer)),current_source_review_final_ancestors:I.selected.map(x=>x.peer_final),actual_control_ancestry_required_before_activation:true,current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,operations:I.operations,author_checks:summary,serialized_reproduction:"Required before publication; saved separately in preparation/REPRODUCTION.json",generated_file_pins:"preparation/GENERATED_CORE_FILE_PINS.json",input_manifest:"preparation/FOUR_AFFINE_INCOMING_INPUTS_MANIFEST.json",source_authorship:O.authorship});
files["CHECKPOINT.md"]="# Inactive four affine incoming-profile verification preparation\n\nThe fixed order is ElevenSixEight, FiveTwoSix, TwoElevenThirteen R1, then OneFiveSix. The packet contains four unchanged paired sources, four complete public endpoints and twelve planned native stages. All four sources import only Foundation.\n\nThe measured preceding SIX run 52028482391 passed its saved 633-check parser with all six targets and seven complete endpoints accepted. Its immutable result at "+id.inactive_base+" is preserved. All 48 accepted modules are excluded from this target list. No original result was reparsed and no accepted proof was executed by this preparation.\n\nThe controller is the complete reviewed and successfully executed 99e42 baseline with exactly nineteen bounded selection/count/pin substitutions. The workflow has three display-label substitutions. All original restoration algorithms, old six bindings and 111 original Git grafts remain exact. Twenty-seven of thirty-two whole callables and both nested closures are unchanged; only five callable cardinality checks change.\n\nThe current source/API reports are complete and copied exactly. Incoming previously authored the genuine FiveTwoSix and OneFiveSix source/API reviews, and authors this preparation; current independent controls belong to R126, with a separate Root review. This preparation does not repeat mathematical proofs or scalar diagnostics. Both approvals and all activation fields remain null. Actual source-author and source-review ancestry is documented by Git parent records. Root alone owns activation, original acquisition, native execution and intake. P196 remains UNDECIDED.\n";
return{files,checks,...summary,selected:S,adaptation:A,counts:O.counts,descriptor:S.descriptor,generated_file_count:Object.keys(files).length};
}

function buildFourAffineIncoming(I,H,parse,U,pythonRegions){
 const V=verifyFourBaseline(I,H,U);
 const S=buildFourSelectedBindings(I,H,parse,U);
 const A=adaptFourController(I,S,H,U,pythonRegions);
 const O=assembleFourControlFiles(I,S,A,H);
 const Q=addFourDocumentation(I,S,A,O,H,U);
 return finalizeFourPacket(I,S,A,Q,V,H);
}
