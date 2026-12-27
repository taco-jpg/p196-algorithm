function verifyThreeFiveThirteenBaseline(I,H,U){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),B=I.baseline_files,id=I.identity;
 C("fixed3/full4/9/old6/111",U.same(id.fixed_counts,{new_modules:3,full_public_endpoints:4,stages:9,old_imports:6,grafts:111}));
 C("reviewed FOUR baseline identity",id.baseline_core==="4a58c954f3fcb80d7365d97f8240b01b2bebf831"&&id.baseline_final==="b9486c170f5529707968d91b0425774a51a2fbef");
 C("actual lineage supplied before current core",id.native_lineage_finalized===true&&/^[a-f0-9]{40}$/.test(id.inactive_base)&&/^[a-f0-9]{40}$/.test(id.inactive_tree)&&id.prior_original_identity&&id.established_acceptance_checks>0);
 C("actual retired base identity",I.inactive_commit.sha===id.inactive_base&&I.inactive_commit.tree.sha===id.inactive_tree&&U.same(I.inactive_commit.parents.map(x=>x.sha),[id.prior_original_identity.head]));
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
  C("genuine baseline counts "+label,v.new_module_count===4&&v.new_endpoint_count===4&&v.new_native_stages===12&&v.old_module_count===6);
  for(const[role,claim]of Object.entries(bc.roles)){const g=v[role];C("genuine baseline complete role "+label+"/"+role,g.bytes===claim.bytes&&g.sha256===claim.sha256&&(g.git_blob||g.git_blob_sha1)===claim.git_blob);}
 }
 for(const[key,r]of [["result",I.accepted_result],["executed_scope",I.executed_scope]]){const h=H(r.content);C("exact saved "+key,h.bytes===r.pin.bytes&&h.sha256===r.pin.sha256&&h.git_blob===r.pin.git_blob);}
 const r=JSON.parse(I.accepted_result.content),s=JSON.parse(I.executed_scope.content);
 C("actual accepted FOUR original receipt",r.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&r.checks_passed===id.established_acceptance_checks&&r.checks_failed===0&&r.full_cohort_native_acceptance===true&&r.accepted_module_count===4&&r.accepted_endpoint_count===4&&r.native_stage_count===12);
 C("actual original identity",U.same(r.identity,id.prior_original_identity));
 C("actual complete accepted partition",U.same(r.partition.accepted,bs.targets.map(x=>x.module))&&r.partition.failed.length===0&&r.partition.unattempted.length===0&&r.partition.incomplete_unaccepted.length===0);
 for(let n=0;n<4;n++){const a=r.accepted[n],t=bs.targets[n];C("accepted source and complete endpoint "+n,a.module===t.module&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_sha256===t.source_sha256&&a.source_bytes===t.source_bytes&&U.same(a.endpoints,t.endpoints)&&a.explicit_imported_types===t.explicit_imported_types);C("accepted three PASS stages "+n,a.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS"));}
 const freeze=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 C("executed scope same complete targets",s.source_commit===id.baseline_core&&U.same(s.targets,bs.targets));
 C("executed scope only freeze leaves",Object.keys(bs).every(k=>freeze.has(k)||U.same(bs[k],s[k])));
 C("52 measured distinct accepted exclusions",I.baseline_known_accepted.length===48&&U.same(I.known_accepted,I.baseline_known_accepted.concat(r.partition.accepted))&&I.known_accepted.length===52&&new Set(I.known_accepted).size===52);
 const el=I.accepted_exclusion_latch,eh=H(el.content),ev=JSON.parse(el.content);
 C("actual complete saved exclusion latch",el.commit===id.inactive_base&&eh.bytes===el.pin.bytes&&eh.sha256===el.pin.sha256&&eh.git_blob===el.pin.git_blob&&U.same(ev.accepted_targets_excluded_from_future_native_runs,I.known_accepted));
 const rd=I.retirement_confirmation.actual_immutable_delta.files;
 C("actual retirement only seven evidence additions and workflow removal",rd.length===8&&rd.filter(x=>x.status==="added").length===7&&rd.filter(x=>x.status==="removed").length===1&&rd.find(x=>x.status==="removed").filename===".github/workflows/research-serotine95-affine-nine-consumers.yml");
 C("Root retirement confirmation is explicit without preparer ref reads",I.retirement_confirmation.reported_by==="Root /root"&&I.retirement_confirmation.reported_retired_commit===id.inactive_base&&I.retirement_confirmation.reported_actual_nonforce_cas_success===true&&I.retirement_confirmation.reported_fresh_native_ref_matches_retired_commit===true&&I.retirement_confirmation.preparer_native_ref_reads===0);
 C("unchanged111 original graft tree",I.original_member_subtree.baseline.sha===I.original_member_subtree.inactive.sha&&I.original_member_subtree.inactive.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 C("all three genuine source-review finals explicit",I.selected.length===3&&I.selected.every(x=>/^[a-f0-9]{40}$/.test(x.peer_final)));
 for(const x of I.reachability.required_ancestor_paths){const a=x.path_from_intended_parent;C("actual source/report parent path "+x.role+"/"+(x.module||x.sha),Array.isArray(a)&&a.length>0&&id.intended_core_parents.includes(a[0])&&a[a.length-1]===x.sha&&a.slice(0,-1).every((sha,n)=>I.ancestry_metadata[sha]?.parents.some(p=>p.sha===a[n+1])));}
 C("primary publication parent is actual retired base",id.intended_core_parents[0]===id.inactive_base&&U.same(id.intended_core_parents,I.reachability.intended_core_parents));
 const q=I.source_review_publication_qualifications.main,receipt=JSON.parse(q.receipt.content),qual=JSON.parse(q.qualification.content);
 C("main genuine unchanged receipt exact",H(q.receipt.content).git_blob==="85930c5c8ce96756d87f6e67bf8a736fab04d74a"&&H(q.receipt.content).bytes===12688&&receipt.report_commit===I.selected[0].peer.commit);
 C("main actual substantive carrier ancestry",q.carrier_commit==="5681252e3f10214e07b3a04b5d4c9376dc6febf7"&&U.same(q.carrier_metadata.parents.map(x=>x.sha),["b9486c170f5529707968d91b0425774a51a2fbef","a95db019dc493f0245dc53396b1b1369855b4f8d"])&&q.old_sole_parent_plan_fulfilled===false&&qual.old_sole_report_plan_fulfilled===false);
 C("main report actual path independent from receipt carrier",I.selected[0].peer.path==="research/checkpoints/serotine95-five-thirteen-three-independent-review/COMBINED_REPORT.json"&&I.selected[0].peer_final===q.carrier_commit);
 const cq=I.source_review_publication_qualifications.closure,cm=cq.carrier_metadata,cp=JSON.parse(cq.qualification.content);
 C("closure actual qualified two-parent final",cq.carrier_commit==="dd68b693821f79dc71fd6e292e33496f2a6d4b71"&&U.same(cm.parents.map(x=>x.sha),["7f4a137cbcec1732f8be4e870d23eded06103424","5681252e3f10214e07b3a04b5d4c9376dc6febf7"])&&I.selected[2].peer_final===cq.carrier_commit&&cq.old_sole_parent_plan_fulfilled===false);
 C("closure unchanged receipt and explicit failed plan",H(cq.receipt.content).git_blob==="ef326fb2ece14b0dafb04bcc4821c61dd5a65198"&&H(cq.receipt.content).bytes===26816&&cp.unfulfilled_sole_parent_attempts.length===3&&cp.unfulfilled_sole_parent_attempts.every(x=>x.success===false));
 C("closure exact two added documentary paths",cq.carrier_delta.files.length===2&&cq.carrier_delta.files.every(x=>x.status==="added")&&U.same(cq.carrier_delta.files.map(x=>x.filename).sort(),cp.exact_delta_against_primary_parent.added.slice().sort()));
 const bj=I.baseline_publication_qualification;
 C("actual baseline control joint-final parents",bj.joint_final==="d206d0f5d5141aa6d767399c186c81aa6a2ecdda"&&U.same(bj.joint_actual_metadata.parents.map(x=>x.sha),["5681252e3f10214e07b3a04b5d4c9376dc6febf7","77f644a5ec106b2a9d349460426b4af7ffd71a8c"])&&id.baseline_peer_final===bj.joint_final&&id.baseline_root_final===bj.joint_final);
 C("baseline failed sole-parent receipt plans retained",bj.unfulfilled_old_plans_preserved===true&&JSON.parse(bj.final_ancestry_qualification.content).old_final_receipt_plan.fulfilled===false&&JSON.parse(bj.root_receipt_qualification.content).failed_plan_status==="UNFULFILLED_CREATE_COMMIT_404_NO_SHA_REPORTED_BY_ROOT");
 C("all restricted operations zero",Object.values(I.operations).every(x=>x===0));
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}

function buildThreeFiveThirteenSelectedBindings(I,H,parse,U){
"use strict";
const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),pin=r=>({commit:r.commit,path:r.path,...r.pin});
const targets=[],modules=[],sourceBindings=[];
C("fixed three selected source pairs",I.selected.length===3);
for(let n=0;n<I.selected.length;n++){
 const r=I.selected[n],peer=JSON.parse(r.peer.content),module=r.module,name=module.split(".").pop(),full=U.fullAudit(r.source.content,r.audit.content,module,parse),prints=t=>(t.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),imports=(r.source.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7));
 for(const role of ["source","audit","peer"]){const h=H(r[role].content);C("complete original "+n+"/"+role,h.bytes===r[role].pin.bytes&&h.sha256===r[role].pin.sha256&&h.git_blob===r[role].pin.git_blob);}
 C("exact assigned pair "+n,r.pair===I.identity.selected_pairs[n]&&r.source.commit===r.pair&&r.audit.commit===r.pair);
 C("genuine source pass "+n,peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===r.pair&&peer.module===module&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"]){const p=peer[role];C("genuine exact original "+n+"/"+role,p.commit===r[role].commit&&p.path===r[role].path&&p.bytes===r[role].pin.bytes&&p.sha256===r[role].pin.sha256&&p.git_blob_sha1===r[role].pin.git_blob);}
 C("exact selected import closure "+n,U.same(imports,n===2?["P196.Foundations.LychrelDigitSums",I.selected[0].module]:["P196.Foundations.LychrelDigitSums"]));
 C("audit sole current import "+n,U.same((r.audit.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[module]));
 const endpoints=full.map(x=>x.endpoint),sp=prints(r.source.content),ap=prints(r.audit.content),resolved=sp.map(x=>x.includes(".")?x:module+"."+x),v={module,endpoints,full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
 C("ordered complete endpoint set "+n,U.same(endpoints,peer.endpoints)&&endpoints.length===(n===2?2:1));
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
const inventory={schema:"p196-r95-affine-nine-consumers-full-types-v1",new_module_count:3,new_endpoint_count:4,modules},project=clone(JSON.parse(I.baseline_files["PROJECT_CLOSURE.json"].content)),prior=project.new_modules.map(x=>x.module),oldEdges=clone(project.project_edges);
project.new_module_count=3;project.new_endpoint_count=4;project.new_native_stages=9;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(x=>x.module).concat(targets.map(x=>x.module));project.project_edges={};
for(const [m,deps]of Object.entries(oldEdges))if(!prior.includes(m))project.project_edges[m]=deps;
for(const t of targets)project.project_edges[t.module]=t.imports;
C("closed topological project",Object.entries(project.project_edges).every(([m,deps])=>deps.every(d=>project.project_order.indexOf(d)>=0&&project.project_order.indexOf(d)<project.project_order.indexOf(m))));
C("unchanged original six modules",U.same(project.old_modules,JSON.parse(I.baseline_files["PROJECT_CLOSURE.json"].content).old_modules)&&project.old_module_count===6);
C("no accepted target replay",targets.every(t=>!I.known_accepted.includes(t.module)));
C("closure follows main in fixed batch",targets[2].imports.includes(targets[0].module)&&project.project_order.indexOf(targets[0].module)<project.project_order.indexOf(targets[2].module));
const result={targets,descriptor:H(U.stable(targets)).sha256,inventory:{content:json(inventory),pin:H(json(inventory))},project:{content:json(project),pin:H(json(project))},sourceBindings,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
if(result.checks_failed){const e=new Error("Selected source bindings failed");e.result=result;throw e;}return result;
}



function adaptThreeFiveThirteenController(I,S,H,U,pythonRegions){
"use strict";
const B=I.baseline_files,old=B["prepare_affine_nine_consumers_gate.py"].content,ow=B["research-serotine95-affine-nine-consumers.yml.txt"].content,patches=[],wp=[],checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),add=(reason,before,after)=>patches.push({reason,before,after}),fmt=(name,value)=>name+"="+JSON.stringify(value,null,1);
const reviews=S.targets.map(t=>t.original_source_review.local_file),oldReviews=JSON.parse(B["scope.json"].content).targets.map(t=>t.original_source_review.local_file);
add("Fixed cohort display only",'"""Inactive four new modules/full-four successor with six original import-only modules."""','"""Inactive three new modules/full-four successor with six original import-only modules."""');
add("Exact selected module order",fmt("EXPECTED_MODULES",U.assignment(old,"EXPECTED_MODULES")),fmt("EXPECTED_MODULES",S.targets.map(x=>x.module)));
add("Exact four complete endpoints",fmt("EXPECTED_ENDPOINTS",U.assignment(old,"EXPECTED_ENDPOINTS")),fmt("EXPECTED_ENDPOINTS",S.targets.flatMap(x=>x.endpoints)));
add("Exact current three-target descriptor",'TARGET_DESCRIPTOR_SHA="'+U.assignment(old,"TARGET_DESCRIPTOR_SHA")+'"','TARGET_DESCRIPTOR_SHA="'+S.descriptor+'"');
const ip=U.assignment(old,"INPUT_PINS"),np=JSON.parse(JSON.stringify(ip));np["PROJECT_CLOSURE.json"]={bytes:S.project.pin.bytes,sha256:S.project.pin.sha256};np["FULL_TYPE_INVENTORY.json"]={bytes:S.inventory.pin.bytes,sha256:S.inventory.pin.sha256};
add("Only project and complete-type input pins",fmt("INPUT_PINS",ip),fmt("INPUT_PINS",np));
for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
 const arr=U.assignment(old,name);let expanded=false;const next=[];
 for(const x of arr){if(oldReviews.includes(x)){if(!expanded){next.push(...reviews);expanded=true;}}else next.push(x);}
 if(!expanded)throw Error("Prior review list absent "+name);
 add("Exact selected review filenames in "+name,fmt(name,arr),fmt(name,next));
}
const scalar=[
 ['assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-four-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-three-scope-v1"'],
 ['assert scope["new_module_count"]==4 and scope["new_endpoint_count"]==4','assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==4'],
 ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==12','assert scope["old_module_count"]==6 and scope["new_native_stages"]==9'],
 ['assert review["new_module_count"]==4 and review["new_endpoint_count"]==4','assert review["new_module_count"]==3 and review["new_endpoint_count"]==4'],
 ['assert review["old_module_count"]==6 and review["new_native_stages"]==12','assert review["old_module_count"]==6 and review["new_native_stages"]==9'],
 ['assert project["old_module_count"]==6 and project["new_module_count"]==4','assert project["old_module_count"]==6 and project["new_module_count"]==3'],
 ['assert project["new_endpoint_count"]==4 and project["new_native_stages"]==12','assert project["new_endpoint_count"]==4 and project["new_native_stages"]==9'],
 ['assert index in (0,1,2,3)','assert index in (0,1,2)'],
 ['assert len(self.receipts)==12 and len(self.accepted)==4','assert len(self.receipts)==9 and len(self.accepted)==3'],
 ['"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,','"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,'],
 ['for index in range(1,5):','for index in range(1,4):']
];
for(const [before,after]of scalar)add("Fixed scope/cardinality literal",before,after);
const controller=U.forward(old,patches);
C("exact18 bounded controller substitutions",patches.length===18);C("whole controller inverse",U.forward(controller,patches,true)===old);
const wd=[
 ["name: Verify Serotine95 four new affine consumers with four complete endpoints","name: Verify Serotine95 three new affine consumers with four complete endpoints"],
 ["      - name: Check four reviewed modules, four endpoints and six original imports","      - name: Check three reviewed modules, four endpoints and six original imports"],
 ["      - name: Four strict compiles, official same-object replays and four-type imported audits","      - name: Three strict compiles, official same-object replays and four-type imported audits"]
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
const donorGuard=before.find(x=>x.name==="NativeGate.direct_dependencies"),currentGuard=after.find(x=>x.name==="NativeGate.direct_dependencies");
C("selected-provider completed-audit import guard unchanged",!!donorGuard&&!!currentGuard&&donorGuard.body===currentGuard.body&&currentGuard.body.includes('assert module in self.accepted, "new import has not completed its own expanded audit"'));
C("aggregate four-endpoint output literal unchanged",old.includes('"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,')&&controller.includes('"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,'));
const result={controller:{content:controller,pin:H(controller)},workflow:{content:workflow,pin:H(workflow)},patches,workflow_patches:wp,regions,whole_callable_count:callables.length,unchanged_callable_count:callables.filter(x=>x.unchanged).length,nested_closures:2,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
if(result.checks_failed){const e=new Error("Controller adaptation failed");e.result=result;throw e;}return result;
}

function assembleThreeFiveThirteenControlFiles(I,S,A,H){
 const files={},put=(n,t)=>{if(files[n]!==undefined)throw Error("Duplicate path "+n);files[n]=t;},json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),pin=r=>({commit:r.commit,path:r.path,...r.pin}),B=I.baseline_files,id=I.identity,P=id.gate_prefix,base=id.baseline_copy_directory;
 for(const[n,r]of Object.entries(B))put(base+"/"+n,r.content);
 for(const[n,r]of [["COMBINED_CONTROL_REVIEW.json",I.baseline_peer],["ROOT_CONTROL_REVIEW.json",I.baseline_root],["ORIGINAL_RESULT.json",I.accepted_result],["EXECUTED_SCOPE.json",I.executed_scope]])put(base+"/"+n,r.content);
 put(base+"/PUBLICATION_CUSTODY_QUALIFICATION.json",json(I.baseline_publication_qualification));
 put("prepare_affine_nine_consumers_gate.py",A.controller.content);put("research-serotine95-affine-nine-consumers.yml.txt",A.workflow.content);put("FULL_TYPE_INVENTORY.json",S.inventory.content);put("PROJECT_CLOSURE.json",S.project.content);
 for(const n of ["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json"])put(n,B[n].content);
 for(let n=0;n<I.selected.length;n++){const x=I.selected[n],short=x.module.split(".").pop();put("sources/"+short+".lean.txt",x.source.content);put("sources/ImportedAudit"+(n+1)+".lean.txt",x.audit.content);put("reviews/"+short+".COMBINED_REVIEW.json",x.peer.content);}
 const scope=clone(JSON.parse(B["scope.json"].content));
 Object.assign(scope,{schema:"p196-r95-affine-nine-consumers-fixed-three-scope-v1",status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets:S.targets,new_module_count:3,new_endpoint_count:4,new_native_stages:9});
 put("scope.json",json(scope));
 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"},contract=clone(JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content));
 Object.assign(contract,{reviewed_commit:null,source_snapshot:null,new_module_count:3,new_endpoint_count:4,new_native_stages:9,target_descriptor_sha256:S.descriptor});
 for(const[role,n]of Object.entries(roles))contract.roles[role]={path:P+"/"+n,...H(files[n])};
 put("CONTROL_REVIEW_CONTRACT.json",json(contract));
 const authorship={control_preparer:"Incoming /root/incoming_repair_gate",source_preparation_edits:0,source_roles:I.selected.map(x=>{const r=JSON.parse(x.peer.content);return{module:x.module,source_author:x.source_author,genuine_source_reviewer:r.reviewer,genuine_report:pin(x.peer),preparer_prior_source_role:"No current selected source authorship or mathematical approval is inferred from control preparation"};}),disclosure:"Incoming authors these current controls. R126 authored the main FiveThirteen profile and its separate width-five closure; Root authored NineTwoSevenEvenThird. Their actual independent source/API reports are retained unchanged. Mathematical proofs, accepted donors and scalar diagnostics are not rerun. Root and a separate current control reviewer must review this actual packet before activation; any selected source authorship of a control reviewer remains distinct from the genuine source review."};
 put("SOURCE_API_BINDINGS.json",json({schema:"p196-three-five-thirteen-source-api-bindings-v1",targets:S.sourceBindings,authorship,preparer_source_edit:false,mathematical_review_reexecution:false,same_batch_dependency:{provider:S.targets[0].module,consumer:S.targets[2].module,consumer_imports:S.targets[2].imports,provider_must_complete_full_audit_before_import:true,current_controller_guard_unchanged:true}}));
 put("SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json",json(I.source_review_publication_qualifications));
 const counts={new_modules:3,new_endpoints:4,new_stages:9,old_imports:6};
 const delta={schema:"p196-three-five-thirteen-control-delta-v1",baseline:{core:id.baseline_core,final:id.baseline_final,genuine_independent:pin(I.baseline_peer),genuine_root:pin(I.baseline_root),genuine_independent_final:id.baseline_peer_final,genuine_root_final:id.baseline_root_final,actual_accepted_evidence:pin(I.accepted_result)},controller:{before:pin(B["prepare_affine_nine_consumers_gate.py"]),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...A.controller.pin},patches:A.patches,complete_before:B["prepare_affine_nine_consumers_gate.py"].content,complete_after:A.controller.content,inverse_recovers_complete_baseline:true,unchanged_aggregate_endpoint_literal:"endpoint_count=4 and explicit_imported_types=4 remain unchanged; no no-op substitution is counted"},workflow:{before:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:{path:P+"/research-serotine95-affine-nine-consumers.yml.txt",...A.workflow.pin},patches:A.workflow_patches,complete_before:B["research-serotine95-affine-nine-consumers.yml.txt"].content,complete_after:A.workflow.content,inverse_recovers_complete_baseline:true},restorer:{before:pin(B["restore_original_members.py"]),after:{path:P+"/restore_original_members.py",...H(files["restore_original_members.py"])},changed:false,substitutions:0},counts:{before:{new_modules:4,new_endpoints:4,new_stages:12,old_imports:6},after:counts},source_edits_by_preparer:0};
 put("CONTROL_DELTA.json",json(delta));
 put("FUNCTION_BINDINGS.json",json({schema:"p196-three-five-thirteen-function-bindings-v1",controller:{before:delta.controller.before,after:delta.controller.after,regions:A.regions,total_regions:35,unchanged_regions:A.regions.filter(x=>x.unchanged).length,whole_callables:32,unchanged_whole_callables:27,nested_closures:2,unchanged_nested_closures:2},same_batch_dependency_guard_unchanged:true,restoration_routines_unchanged:true,original_provider_unchanged:true}));
 return{files,roles,scope,contract,authorship,delta,counts};
}

function addThreeFiveThirteenDocumentation(I,S,A,O,H,U){
 const files={...O.files},json=x=>JSON.stringify(x,null,2)+"\n",pin=r=>({commit:r.commit,path:r.path,...r.pin}),put=(n,t)=>{if(files[n]!==undefined)throw Error("Duplicate path "+n);files[n]=t;},id=I.identity,B=I.baseline_files,result=JSON.parse(I.accepted_result.content),counts=O.counts;
 put("NATIVE_ATTEMPT_LINEAGE.json",json({schema:"p196-three-five-thirteen-native-lineage-v1",prior:{receipt:pin(I.accepted_result),identity:result.identity,status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,accepted_module_count:4,accepted_endpoint_count:4,native_stage_count:12,partition:result.partition,accepted_records:result.accepted,original_terminal_requests_by_root:1,original_parser_invocations_by_root:1,original_payloads_read_by_preparer:0},known_accepted_targets_excluded:I.known_accepted,successor:{counts,selected_modules:S.targets.map(x=>x.module),new_original_objects_required:0,current_native_acceptance:false,same_batch_provider:S.targets[0].module,same_batch_consumer:S.targets[2].module},accepted_proof_reexecutions:0,original_requests:0,native_actions:0,original_transcript_reparsed:false}));
 put("BASELINE_BINDINGS.json",json({schema:"p196-three-five-thirteen-baseline-bindings-v1",reviewed_core:id.baseline_core,documentary_final:id.baseline_final,genuine_control:pin(I.baseline_peer),genuine_root_control:pin(I.baseline_root),genuine_control_final:id.baseline_peer_final,genuine_root_control_final:id.baseline_root_final,actual_base:id.inactive_base,actual_base_tree:id.inactive_tree,baseline_native_outcome:result.status,saved_original_acceptance:pin(I.accepted_result),original_member_subtree_unchanged:I.original_member_subtree,unchanged_grafts:111,actual_accepted_exclusions:52,acceptance_count_is_measured_not_predicted:true,current_source_reviews:I.selected.map(x=>pin(x.peer)),baseline_publication_qualification:I.baseline_publication_qualification}));
 put("READINESS.json",json({schema:"p196-three-five-thirteen-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:S.descriptor,source_review_count:3,complete_public_type_count:4,old_original_imports:6,old_original_grafts:111,measured_accepted_targets_excluded:52,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0,required_source_review_ancestors:I.selected.map(x=>x.peer_final),current_control_reviews_must_be_activation_ancestors:true,same_batch_provider_precedes_consumer:true,provider_expanded_audit_required_before_consumer_import:true}));
 put("REACHABILITY_REQUIREMENTS.json",json({schema:"p196-three-five-thirteen-reachability-v1",planned_core_parents:id.intended_core_parents,selected_source_and_report_paths:I.reachability.required_ancestor_paths,metadata_paths_authenticate_existing_ancestors_only:true,core_publication_metadata_must_authenticate_actual_parent_vector:true,required_current_source_review_finals:I.selected.map(x=>x.peer_final),current_control_review_commits_pending:true,activation_policy:"Both actual current control-review finals and all selected source/report commits must be actual ancestors of eventual activation. Root alone freezes the current expected head after both genuine control reviews. No preflight fetch may rely on an unadvertised commit.",main_joint_source_review_receipt_qualification_preserved:true,baseline_custody_amendment_preserved:true,source_and_control_edits_after_core:false,ref_actions:0}));
 put("PREPARER_READ_QUALIFICATIONS.json",json(I.read_qualifications));
 const frames=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_API_BINDINGS.json","CONTROL_REVIEW_CONTRACT.json"].map(name=>({path:name,complete_before:B[name].content,complete_after:files[name],before:H(B[name].content),after:H(files[name]),semantic_changes:U.semanticChanges(JSON.parse(B[name].content),JSON.parse(files[name]))}));
 put("METADATA_DELTA.json",json({schema:"p196-three-five-thirteen-metadata-delta-v1",frames,source_edits:0,old_original_import_bindings_changed:false}));
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
 for(const[role,name]of Object.entries(O.roles)){const r=O.contract.roles[role],h=H(files[name]);C("current complete role binding "+role,r.bytes===h.bytes&&r.sha256===h.sha256&&r.git_blob===h.git_blob&&r.path===id.gate_prefix+"/"+name);}
 C("all three source reviews present unchanged",I.selected.every(x=>files["reviews/"+x.module.split(".").pop()+".COMBINED_REVIEW.json"]===x.peer.content));
 C("all six source/audit files unchanged",I.selected.every((x,n)=>files["sources/"+x.module.split(".").pop()+".lean.txt"]===x.source.content&&files["sources/ImportedAudit"+(n+1)+".lean.txt"]===x.audit.content));
 C("three source reviews are bound in descriptor",S.targets.every(t=>t.original_source_review.commit&&t.original_source_review.local_file));
 const bc=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"].content);
 C("standard current control schema preserved",O.contract.required_schema===bc.required_schema&&O.contract.required_status===bc.required_status&&O.contract.old_module_count===6&&Object.keys(O.contract.roles).length===8);
 C("approvals and activation unbound",O.scope.status==="UNFROZEN"&&O.scope.source_commit===null&&O.scope.activation_base===null&&O.scope.root_control_review===null&&O.scope.independent_control_review===null&&O.contract.reviewed_commit===null&&O.contract.source_snapshot===null);
 C("whole source and audit inventory cardinality",Object.keys(files).filter(x=>x.startsWith("sources/")).length===6&&Object.keys(files).filter(x=>x.startsWith("reviews/")).length===3);
 C("all restoration files unchanged",["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json"].every(n=>files[n]===B[n].content));
 C("same batch provider is a new selected target",S.targets[2].imports.includes(S.targets[0].module)&&!I.known_accepted.includes(S.targets[0].module)&&S.targets[0].explicit_imported_types===1);
 return{...O,files,checks};
}
function finalizeThreeFiveThirteenPacket(I,S,A,O,V,H){
 const checks=[...V.checks,...S.checks,...A.checks,...O.checks],summary={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length},files={...O.files},json=x=>JSON.stringify(x,null,2)+"\n",id=I.identity,pin=r=>({commit:r.commit,path:r.path,...r.pin}),prior=JSON.parse(I.accepted_result.content);
 if(summary.checks_failed){const e=new Error("Current three preparation failed");e.result={...summary,checks};throw e;}
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-three-five-thirteen-author-static-checks-v1",...summary,checks,interpretation:"Preparation-only source, metadata and exact-control checks. No Lean process, compiler, native replay, original parser or scalar diagnostic was invoked."});
 files["PREPARATION_MANIFEST.json"]=json({schema:"p196-three-five-thirteen-preparation-v1",status:"UNFROZEN_CURRENT_CONTROLS_PENDING",source_commit:null,reviewed_commit:null,counts:O.counts,target_descriptor_sha256:S.descriptor,baseline_core:id.baseline_core,baseline_final:id.baseline_final,preparation_evidence_base:id.inactive_base,preparation_evidence_tree:id.inactive_tree,publication_parent:id.intended_core_parents[0],additional_ancestry:id.intended_core_parents.slice(1),known_accepted_targets_excluded:I.known_accepted,actual_prior_accepted_modules:4,actual_prior_accepted_endpoints:4,actual_prior_failed:[],actual_prior_unattempted:[],controller_substitutions:18,workflow_substitutions:3,total_regions:35,unchanged_regions:A.regions.filter(x=>x.unchanged).length,whole_callables:32,unchanged_callables:27,nested_closures:2,unchanged_nested_closures:2,old_imports:6,old_grafts:111,source_review_count:3,genuine_source_reports:I.selected.map(x=>pin(x.peer)),current_source_review_final_ancestors:I.selected.map(x=>x.peer_final),actual_control_ancestry_required_before_activation:true,current_controls:{root:null,independent:null},activation_allowed:false,expected_native_head:null,operations:I.operations,author_checks:summary,serialized_reproduction:"Required before publication; saved separately in preparation/REPRODUCTION.json",generated_file_pins:"preparation/GENERATED_CORE_FILE_PINS.json",input_manifest:"preparation/THREE_FIVE_THIRTEEN_INPUTS_MANIFEST.json",source_authorship:O.authorship,same_batch_provider_expanded_audit_required:true});
 files["CHECKPOINT.md"]="# Inactive three-module FiveThirteen verification preparation\n\nThe fixed order is FiveThirteenThreeAffineIncomingProfile, NineTwoSevenEvenThirdIncomingProfile, then FiveThirteenWidthFiveClosure. The packet contains three unchanged paired sources, four complete public endpoints and nine planned native stages. The closure imports the selected main profile. The unchanged direct-dependency guard requires the provider to complete its own expanded audit before the closure can import its object.\n\nThe preceding FOUR run "+prior.identity.run_id+" passed its saved "+prior.checks_passed+"-check parser with all four targets and four complete endpoints accepted. Its actual immutable result at "+id.inactive_base+" is preserved. All 52 measured accepted modules are excluded. This preparation did not reparse any original result or execute any accepted proof.\n\nThe controller is the complete reviewed and successfully executed 4a58 baseline with exactly eighteen bounded selection/count/pin substitutions. The full endpoint count stays four, so its aggregate output literal is unchanged. The workflow has three display-label substitutions. Original restoration algorithms, the old six bindings and all 111 original Git grafts remain exact. Twenty-seven of thirty-two whole callables and both nested closures are unchanged.\n\nAll three genuine source/API reports are copied exactly. The main profile's unchanged genuine receipt was published in substantive joint carrier 568125 with its original a95db report as an actual parent; the failed sole-report receipt plan remains explicitly unfulfilled. Incoming authors these controls. The source authors and genuine reviewers are separately disclosed. This preparation does not repeat mathematical proofs or scalar diagnostics. Both current control approvals and activation fields remain null. Root alone owns activation, original acquisition, native execution and intake. P196 remains UNDECIDED.\n";
 return{files,checks,...summary,selected:S,adaptation:A,counts:O.counts,descriptor:S.descriptor,generated_file_count:Object.keys(files).length};
}
function buildThreeFiveThirteenIncoming(I,H,parse,U,pythonRegions){
 if(I.identity.native_lineage_finalized!==true||I.selected.length!==3||I.selected.some(x=>!x.peer||!x.peer_final))throw Error("Actual preceding result and all current genuine source reviews are required");
 const V=verifyThreeFiveThirteenBaseline(I,H,U);
 const S=buildThreeFiveThirteenSelectedBindings(I,H,parse,U);
 const A=adaptThreeFiveThirteenController(I,S,H,U,pythonRegions);
 const O=assembleThreeFiveThirteenControlFiles(I,S,A,H);
 const Q=addThreeFiveThirteenDocumentation(I,S,A,O,H,U);
 return finalizeThreeFiveThirteenPacket(I,S,A,Q,V,H);
}
