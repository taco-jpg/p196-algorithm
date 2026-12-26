function reviewMinimalThree(I,H,P,regions,U){
const checks=[],C=(id,pass)=>checks.push({id,pass:!!pass}),{same,stable,assignment,forward,fullAudit,constructExpectedThree}=U,F=I.current_files,B=I.baseline_files,c=I.config,J=k=>JSON.parse(F[k].content),BJ=k=>JSON.parse(B[k].content);
const pin=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
const s=J("scope.json"),ct=J("CONTROL_REVIEW_CONTRACT.json"),bs=BJ("scope.json"),bc=BJ("CONTROL_REVIEW_CONTRACT.json"),d=J("CONTROL_DELTA.json");
for(const[k,r]of Object.entries(F))C("complete current text "+k,pin(r.content,r.pin)&&r.metadata.sha===H(r.content).git_blob&&r.metadata.size===H(r.content).bytes&&r.complete_read);
for(const[k,r]of Object.entries(B)){C("complete baseline text "+k,pin(r.content,r.pin)&&r.metadata.sha===H(r.content).git_blob&&r.metadata.size===H(r.content).bytes);if(I.authenticated_baseline_files[k])C("retained baseline identity "+k,r.content===I.authenticated_baseline_files[k].content);}
for(const[name,sha]of[["COMBINED_CONTROL_REVIEW.json","9da7b589b81c557ca8a934fb50e819c35d99ef18d4c0b4ef33ed7d718f441900"],["ROOT_CONTROL_REVIEW.json","692b42b9cfdd83613c8f89d98afdf060798bc76076601f69ebfe83d2b355392e"]]){
 const r=BJ(name);C("genuine prior control "+name,H(B[name].content).sha256===sha&&r.schema===bc.required_schema&&r.status===bc.required_status&&r.reviewed_commit===c.baseline_core&&r.source_snapshot===c.baseline_core&&r.checks_failed===0&&r.blockers.length===0);
 for(const[role,k]of Object.entries(roles))C("genuine prior whole role "+name+"/"+role,pin(B[k].content,r[role]));
}
const e=constructExpectedThree(I.selected,B["PROJECT_CLOSURE.json"].content,c.prefix,H,P,stable,fullAudit);
C("independent complete target descriptor",same(e.targets,s.targets)&&e.descriptor===c.expected_descriptor&&ct.target_descriptor_sha256===e.descriptor);
C("full raw inventory reconstruction",e.inventory.content===F["FULL_TYPE_INVENTORY.json"].content);
C("closed topological project reconstruction",e.project.content===F["PROJECT_CLOSURE.json"].content&&e.topological);
C("later two descriptors unchanged",same(s.targets.slice(1),bs.targets.slice(1)));
C("all endpoints unchanged",same(s.targets.map(x=>x.endpoints),bs.targets.map(x=>x.endpoints)));
C("exact3 full3 stages9 old6",s.new_module_count===3&&s.new_endpoint_count===3&&s.new_native_stages===9&&s.old_module_count===6);
C("unfrozen core approvals null",s.status==="UNFROZEN"&&s.source_commit===null&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null&&ct.reviewed_commit===null&&ct.source_snapshot===null);
C("old executions and verifier zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false);
const before='TARGET_DESCRIPTOR_SHA="'+bc.target_descriptor_sha256+'"',after='TARGET_DESCRIPTOR_SHA="'+e.descriptor+'"',a=B[roles.controller].content,b=F[roles.controller].content;
C("unique whole controller forward",a.split(before).length===2&&a.replace(before,after)===b);
C("unique whole controller inverse",b.split(after).length===2&&b.replace(after,before)===a);
C("exact single descriptor patch",d.controller.patches.length===1&&d.controller.patches[0].before===before&&d.controller.patches[0].after===after);
C("whole controller frame pins",d.controller.complete_before===a&&d.controller.complete_after===b&&pin(a,d.controller.before)&&pin(b,d.controller.after));
C("zero workflow patch",d.workflow.patches.length===0&&F[roles.workflow].content===B[roles.workflow].content);
for(const[role,k]of Object.entries(roles)){C("current complete role "+role,pin(F[k].content,ct.roles[role])&&ct.roles[role].path===c.prefix+"/"+k);if(role!=="controller")C("unchanged complete runtime role "+role,F[k].content===B[k].content&&same(ct.roles[role],bc.roles[role]));}
C("same eight role schema",same(Object.keys(ct.roles),Object.keys(bc.roles))&&ct.required_schema===bc.required_schema&&ct.required_status===bc.required_status);
C("fixed expected modules and endpoints",same(assignment(b,"EXPECTED_MODULES"),s.targets.map(x=>x.module))&&same(assignment(b,"EXPECTED_ENDPOINTS"),s.targets.flatMap(x=>x.endpoints)));
C("strict unchanged flags",same(assignment(b,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
for(const[k,p]of Object.entries(assignment(b,"INPUT_PINS")))C("actual runtime input "+k,F[k]&&H(F[k].content).bytes===p.bytes&&H(F[k].content).sha256===p.sha256);
const ra=regions(a),rb=regions(b),fb=J("FUNCTION_BINDINGS.json");
C("35 actual regions",ra.length===35&&rb.length===35&&fb.controller.regions.length===35);
for(let n=0;n<ra.length;n++){const x=ra[n],y=rb[n],q=fb.controller.regions[n];C("whole region "+x.name,x.name===y.name&&x.kind===y.kind&&x.body===y.body&&q.name===x.name&&q.unchanged&&pin(x.body,q.before)&&pin(y.body,q.after));}
C("all32 callable and2 closures unchanged",fb.callables===32&&fb.unchanged_callables===32&&fb.nested_closures===2&&fb.all_nested_closures_unchanged&&fb.restorer_unchanged);
for(const k of["FULL_TYPE_INVENTORY.json","PROJECT_CLOSURE.json","RESTORATION_CONTRACT.json"])C("unchanged structural file "+k,F[k].content===B[k].content);

const inv=J("FULL_TYPE_INVENTORY.json"),api=J("SOURCE_API_BINDINGS.json");
for(let n=0;n<3;n++){
 const t=s.targets[n],r=I.selected[n],q=JSON.parse(r.peer_origin.content);
 C("actual selected source "+n,F[t.source_path.slice(c.prefix.length+1)].content===r.source.content&&H(r.source.content).bytes===t.source_bytes&&H(r.source.content).sha256===t.source_sha256&&H(r.source.content).git_blob===t.source_git_blob);
 C("actual selected audit "+n,F[t.audit_path.slice(c.prefix.length+1)].content===r.audit.content&&H(r.audit.content).bytes===t.audit_bytes&&H(r.audit.content).sha256===t.audit_sha256&&H(r.audit.content).git_blob===t.audit_git_blob);
 C("actual genuine source peer "+n,F[t.original_source_review.local_file].content===r.peer_origin.content&&pin(r.peer_origin.content,t.original_source_review)&&r.peer_origin.commit===t.original_source_review.commit&&r.peer_origin.path===t.original_source_review.path);
 C("paired origin fields "+n,r.source.commit===t.source_origin_commit&&r.audit.commit===t.audit_origin_commit&&r.source.commit===r.audit.commit&&r.source.path===t.source_origin_path&&r.audit.path===t.audit_origin_path);
 C("genuine source native-format status "+n,q.schema==="p196-independent-source-api-review-v1"&&q.status==="SOURCE_API_PASS_NATIVE_PENDING"&&q.checks_failed===0&&q.blockers.length===0&&q.native_acceptance===false);
 C("genuine current paired identities "+n,q.reviewed_commit===r.source.commit&&q.source.commit===r.source.commit&&q.audit.commit===r.audit.commit&&pin(r.source.content,q.source)&&pin(r.audit.content,q.audit));
 const full=fullAudit(r.source.content,r.audit.content,t.module,P);
 C("ordered full1 endpoint "+n,full.length===1&&same(full.map(x=>x.endpoint),t.endpoints));
 C("literal imports "+n,same(t.imports,(r.source.content.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))&&same(q.direct_imports||q.imports,t.imports));
 C("literal axiom commands "+n,same((r.source.content.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),t.source_axiom_commands)&&same((r.audit.content.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),t.audit_axiom_commands)&&same(t.source_axiom_resolved_endpoints,t.endpoints));
 C("full audit equality flag "+n,q.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const x of full){
 C("whole raw type equality "+x.endpoint,x.raw_public_type===x.raw_audit_type);
 C("whole raw review and inventory types "+x.endpoint,q.raw_public_types[x.endpoint]===x.raw_public_type&&q.raw_expanded_types[x.endpoint]===x.raw_audit_type&&inv.modules[n].raw_public_types[x.endpoint]===x.raw_public_type&&inv.modules[n].raw_expanded_types[x.endpoint]===x.raw_audit_type);
 C("whole trimmed review and inventory types "+x.endpoint,q.full_public_types[x.endpoint]===x.raw_public_type.trim()&&q.full_expanded_types[x.endpoint]===x.raw_audit_type.trim()&&inv.modules[n].full_public_types[x.endpoint]===x.raw_public_type.trim()&&inv.modules[n].full_expanded_types[x.endpoint]===x.raw_audit_type.trim());
 C("complete literal caller application "+x.endpoint,x.arguments.length===[13,9,13][n]&&same(q.argument_order[x.endpoint],x.arguments)&&(q.explicit_argument_counts||q.public_argument_counts)[x.endpoint]===x.arguments.length&&x.application.split(/\s+/).join(" ")===x.endpoint+" "+x.arguments.join(" "));
 C("whole source API documentary maps "+x.endpoint,api.targets[n].module===t.module&&api.targets[n].raw_public_types[x.endpoint]===x.raw_public_type&&api.targets[n].raw_expanded_types[x.endpoint]===x.raw_audit_type&&api.targets[n].full_public_types[x.endpoint]===x.raw_public_type.trim()&&api.targets[n].full_expanded_types[x.endpoint]===x.raw_audit_type.trim());
 }
 if(n>0)C("later complete source audit peer unchanged "+n,r.source.content===I.prior_selected[n].source.content&&r.audit.content===I.prior_selected[n].audit.content&&r.peer_origin.content===I.prior_selected[n].peer_origin.content);
}
const source=I.selected[0].source.content,priorSource=I.prior_selected[0].source.content,repair=J("REPAIR_SOURCE_BINDINGS.json"),rd=repair.complete_author_delta;
C("four complete repair frames forward inverse",rd.frames.length===4&&forward(priorSource,rd.frames)===source&&forward(source,rd.frames,true)===priorSource);
C("minus50 source bytes audit identical",H(priorSource).bytes-H(source).bytes===50&&I.selected[0].audit.content===I.prior_selected[0].audit.content);
C("complete public declaration preserved",same(P(priorSource).filter(x=>!x.private).map(x=>x.text),P(source).filter(x=>!x.private).map(x=>x.text)));
C("repair public API consumer preservation",repair.current_provider_API_unchanged===true&&repair.consumer_uses_exact_same_public_type===true&&repair.source_edits_by_preparer===0);
const project=J("PROJECT_CLOSURE.json");
C("third imports only first two",same(s.targets[2].imports,s.targets.slice(0,2).map(x=>x.module)));
C("closed project order old6 then current3",same(project.project_order,project.old_modules.map(x=>x.module).concat(s.targets.map(x=>x.module)))&&project.old_modules.length===6&&project.new_modules.length===3&&project.unselected_dependencies.length===0);
C("prior selected complete audit guard",b.includes('assert module in self.accepted, "new import has not completed its own expanded audit"'));
C("acceptance follows all axiom audits",b.indexOf('self.accepted[module]=accepted')>b.indexOf('audit_axioms=observed_axioms(audited)')&&b.includes('assert audit_axioms==compile_axioms'));
C("same-object and exact9 stage guard",b.includes('assert after_object==before_object, "same-object replay/audit changed an object"')&&b.includes('assert len(self.receipts)==9 and len(self.accepted)==3'));
const line=J("NATIVE_ATTEMPT_LINEAGE.json"),result=BJ("ORIGINAL_RESULT.json"),err=B["LEAN_ERRORS.txt"].content;
for(const k of["ORIGINAL_RESULT.json","LEAN_ERRORS.txt"]){const r=I.saved_failure_origins[k];C("saved original actual origin "+k,r.commit===c.failure_base&&r.content===B[k].content&&H(r.content).git_blob===r.sha);}
C("saved original identity",result.identity.run_id===52015548580&&result.identity.job_id===160827629058&&result.identity.run_attempt===1&&result.identity.head==="94184bec07439731de23d2394e1cc76213dd6d04");
C("75 parser checks zero accepted",result.checks_passed===75&&result.checks_failed===0&&result.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&result.accepted.length===0&&result.accepted_module_count===0&&result.accepted_endpoint_count===0&&result.full_cohort_native_acceptance===false);
C("failed first and two unattempted",same(result.partition.failed,[s.targets[0].module])&&same(result.partition.unattempted,s.targets.slice(1).map(x=>x.module))&&result.stages.length===1&&result.stages[0].name==="01-compile");
C("four actual line diagnostics",[...err.matchAll(/\.lean:(\d+):(\d+): error: no goals to be solved/g)].map(x=>x[1]+":"+x[2]).join(",")==="234:4,249:6,254:6,259:6");
C("actual failed sorryAx retained",result.failed_stage_axiom_diagnostics.length===1&&result.failed_stage_axiom_diagnostics[0].accepted===false&&result.failed_stage_axiom_diagnostics[0].contains_unapproved_axioms===true&&Object.values(result.failed_stage_axiom_diagnostics[0].observed_axioms).some(x=>x.includes("sorryAx"))&&same(line.failed_stage_axiom_diagnostics,result.failed_stage_axiom_diagnostics));
C("full lineage result binding",pin(B["ORIGINAL_RESULT.json"].content,line.prior)&&line.prior.commit===c.failure_base&&same(line.prior.partition,result.partition));
C("all39 exclusions unchanged",line.known_accepted_targets_excluded.length===39&&same(line.known_accepted_targets_excluded,I.known_accepted)&&same(line.known_accepted_targets_excluded,BJ("NATIVE_ATTEMPT_LINEAGE.json").known_accepted_targets_excluded));
C("no accepted target selected",s.targets.every(t=>!line.known_accepted_targets_excluded.includes(t.module)));

const diff=(x,y,path="")=>{if(same(x,y))return[];if(x&&y&&typeof x==="object"&&typeof y==="object")return[...new Set([...Object.keys(x),...Object.keys(y)])].flatMap(k=>diff(x[k],y[k],path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1")));return[{path,before:x===undefined?{absent:true}:x,after:y===undefined?{absent:true}:y}];};
for(const x of J("METADATA_DELTA.json").frames){const k=x.path.slice(c.prefix.length+1);C("full documentary frame "+k,x.before===B[k].content&&x.after===F[k].content&&pin(x.before,x.before_pin)&&pin(x.after,x.after_pin));C("complete documentary semantic leaves "+k,same(x.changes,diff(JSON.parse(x.before),JSON.parse(x.after))));}
const meta=I.ancestry_metadata,edge=(x,y)=>meta[x]?.parents.some(t=>t.sha===y),ok=path=>path.every((x,n)=>n===path.length-1||edge(x,path[n+1]));
C("actual core metadata",meta[c.core].tree.sha===c.core_tree&&same(meta[c.core].parents.map(x=>x.sha),["ec5b4c462a4aaefc6d65ede86edd4fb12a6dacde","991d779aefe7b87dc7dc07b18a762fe1de7a5cb4"]));
const failurePath=[c.core,"ec5b4c462a4aaefc6d65ede86edd4fb12a6dacde","0c0edf5c8a17fac43ed7c55e840409933d952f22","693ae0f215770d33699a980bddd0bb987ae8703e","c9c88be9628a2beeca9715e67025afc79ef064b4","867ca34405e07239062198bb379de7c72371dce0",c.failure_base],sourcePath=[c.core,"991d779aefe7b87dc7dc07b18a762fe1de7a5cb4","aef34eef566d781a9edf62c4c3dbec1db2667471","7c071100a2aeae77a49d5fe6d5ec3edd55f79281","2e659479acbd32ef7e75045cfe2ab7c2d1f1b318"];
C("actual failure ancestry",ok(failurePath));C("actual source and peer ancestry",ok(sourcePath));
const reach=J("REACHABILITY_REQUIREMENTS.json");
for(const r of reach.inherited_actual_paths)C("actual inherited ancestor "+r.ancestor,ok(r.path));
for(const[t,final]of s.targets.slice(1).map((t,n)=>[t,["62f8f688e1d0a423abc957ad3b3fdda1ce951586","911f86e960d5cf6cf68be9d6833bd0a14c49fca0"][n]]))C("actual unchanged source ancestry "+t.module,ok([c.baseline_core,final,t.original_source_review.commit,t.source_origin_commit]));
for(const[label,chain]of Object.entries(I.tree_chains))C("complete actual root-to-gate path "+label,chain.length===4&&chain.every((x,n)=>!x.truncated&&(n===3||x.tree.some(t=>t.path===["research","checkpoints","serotine95-affine-nine-consumers-native-gate"][n]&&t.sha===chain[n+1].sha&&t.type==="tree"))));
const dir=I.tree_chains.core.at(-1),inactive=I.tree_chains.inactive.at(-1);
C("current gate subtree exact",dir.sha===c.gate_tree&&I.core_directory.sha===c.gate_tree);
const om=inactive.tree.find(x=>x.path==="original-members"),nm=dir.tree.find(x=>x.path==="original-members");
C("111 grafts same complete subtree",om?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&nm?.sha===om.sha&&J("BASELINE_BINDINGS.json").unchanged_grafts===111);
for(const[role,k]of Object.entries(roles))C("actual inactive role metadata "+role,inactive.tree.some(x=>x.path===k&&x.sha===H(B[k].content).git_blob));
C("unfulfilled original parent plan retained",same(reach.planned_core_parents,[c.failure_base,"d7e63c2001cd7172551772fa33ac746c8f662950"])&&!meta[c.core].parents.some(x=>x.sha==="d7e63c2001cd7172551772fa33ac746c8f662950"));
C("current control ancestry still required",reach.current_control_review_commits_pending&&reach.actual_current_control_reviews.root===null&&reach.actual_current_control_reviews.independent===null&&reach.activation_policy.includes("must be reachable"));
C("accurate source control authorship",api.authorship.preparer==="R126 /root/earlier_witness_source"&&api.authorship.current_control_reviewer_assigned==="Incoming /root/incoming_repair_gate"&&api.authorship.source_authors[0].author==="R134 /root/verification_access"&&api.authorship.source_authors[2].author==="Root R95 /root"&&api.authorship.source_authors[2].reviewer==="Incoming /root/incoming_repair_gate"&&api.preparer_source_edit===false);
C("author checks separately attributed",J("AUTHOR_CHECKS.json").checks_passed===278&&J("AUTHOR_CHECKS.json").checks_failed===0);
C("no restricted operation",Object.values(I.operations).every(x=>x===0));
return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,descriptor:e.descriptor,expected_targets:e.targets,expected_inventory:e.inventory,expected_project:e.project,region_bindings:rb.map(x=>({name:x.name,kind:x.kind,...H(x.body)})),failure_ancestry:failurePath,source_ancestry:sourcePath};
}
