function reviewCurrent240(s){
 const {fs,old,idx,oldIdx,H,applyMetadata,sourcePeer}=s,rows=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>rows.push({name,pass:!!pass});
 const pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const byPath=new Map(idx.members.map(x=>[x.path,x]));
 const delta=JSON.parse(fs["EXACT_SOURCE_AUTHORITY_BINDING_DELTA.json"]),meta=JSON.parse(fs["EXACT_METADATA_DELTA.json"]),I=JSON.parse(fs["INPUT_BINDINGS.json"]),A=JSON.parse(fs["ACTIVATION.TEMPLATE.json"]),SA=JSON.parse(fs["CURRENT_SOURCE_AUTHORITY.json"]),Q=JSON.parse(fs["QUERY_INVENTORY.json"]);
 check("26 current whole bodies match current origin index",Object.entries(fs).length===26&&Object.entries(fs).every(([p,r])=>pinEq(H.fingerprint(r),byPath.get(p))));
 check("496 unique complete origins",idx.members.length===496&&byPath.size===496);
 const preserved=oldIdx.members.map(row=>{const q=byPath.get(row.path),h=byPath.get("history/frozen_original240/"+row.path);return{path:row.path,pass:pinEq(row,q)||pinEq(row,h),retained_path:pinEq(row,q)?row.path:h?.path};});
 check("all444 original origins retained at exact current or historical paths",preserved.length===444&&preserved.every(x=>x.pass));
 check("all35 original current bodies retained as exact preimages",Object.entries(old).length===35&&Object.entries(old).every(([p,r])=>pinEq(H.fingerprint(r),byPath.get("history/frozen_original240/"+p))));
 function transform(raw,groups,inverse){let out=raw;for(const g of inverse?[...groups].reverse():groups){const from=inverse?g.after:g.before,to=inverse?g.before:g.after,count=g.count??1;if(out.split(from).length-1!==count)throw Error("span count "+g.label);out=out.split(from).join(to);}return out;}
 check("one TARGETS group only",delta.runner_groups.length===1&&delta.runner_groups[0].before.startsWith("TARGETS = ")&&delta.runner_groups[0].after.startsWith("TARGETS = "));
 check("two workflow runner hashes in one exact group",delta.workflow_groups.length===1&&delta.workflow_groups[0].count===2);
 check("whole runner forward",transform(old["HOSTED_RUNNER.py"],delta.runner_groups,false)===fs["HOSTED_RUNNER.py"]);
 check("whole runner inverse",transform(fs["HOSTED_RUNNER.py"],delta.runner_groups,true)===old["HOSTED_RUNNER.py"]);
 check("whole workflow forward",transform(old["HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups,false)===fs["HOSTED_WORKFLOW.yml.txt"]);
 check("whole workflow inverse",transform(fs["HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups,true)===old["HOSTED_WORKFLOW.yml.txt"]);
 check("all executable bytes outside TARGETS unchanged",fs["HOSTED_RUNNER.py"].replace(/^TARGETS = .*$/m,"TARGETS = <BOUND>")===old["HOSTED_RUNNER.py"].replace(/^TARGETS = .*$/m,"TARGETS = <BOUND>"));
 check("metadata9 documents279 values12 orders",meta.groups.length===9&&meta.groups.reduce((n,g)=>n+g.operations.length,0)===279&&meta.groups.reduce((n,g)=>n+g.object_key_orders.length,0)===12);
 for(const g of meta.groups){check("metadata exact forward:"+g.path,applyMetadata(old[g.path],g,false)===fs[g.path]);check("metadata exact inverse:"+g.path,applyMetadata(fs[g.path],g,true)===old[g.path]);}
 const targets=JSON.parse(fs["HOSTED_RUNNER.py"].match(/^TARGETS = (.*)$/m)[1]),target=targets[0],oldTarget=JSON.parse(old["HOSTED_RUNNER.py"].match(/^TARGETS = (.*)$/m)[1])[0];
 check("sole target exact",targets.length===1&&target.module==="OneEightLow111FourMiddleSuccessor");
 check("all current ordered_targets equal actual TARGETS",eq(I.ordered_targets,targets));
 const leaves=[];(function walk(v){if(v&&typeof v==="object"){Object.values(v).forEach(walk);}else leaves.push(v);})(targets);
 check("TARGETS valid Python literals without bare JSON null/boolean",leaves.every(v=>typeof v==="string"||typeof v==="number"));
 for(const key of ["module","source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations"])check("target stable field:"+key,eq(target[key],oldTarget[key]));
 check("current23220 source exact whole",pinEq(H.fingerprint(fs["source/OneEightLow111FourMiddleSuccessor.lean.txt"]),sourcePeer.source)&&target.source_git_sha1===sourcePeer.source.git_blob_sha1&&eq(target.source_pin,[sourcePeer.source.bytes,sourcePeer.source.sha256]));
 check("full21624 audit exact unchanged",fs["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]===old["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]&&pinEq(H.fingerprint(fs["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]),sourcePeer.full_audit));
 check("current genuine source receipt69/9 exact",SA.genuine_peer.git_blob_sha1==="6eb4e6c46dbf84e751d435c76a669febc3b8774e"&&SA.comparisons===69&&SA.assessments===9&&sourcePeer.current_evidence.comparisons===69&&sourcePeer.current_evidence.assessments===9);
 check("actual current source review publication670472",SA.review_publication==="670472c0534d1acc66d73303c8906b24af65a6eb"&&target.source_review_publication===SA.review_publication);
 check("prior Audit205/18 retained without rerun",SA.prior_genuine_source_authority.main.git_blob_sha1==="223b4ca84ff0630f10cc5031952c532fe0f76d2e"&&SA.prior_genuine_source_authority.comparisons===205&&SA.prior_genuine_source_authority.assessments===18&&SA.prior_suites_repeated===0);
 check("source authority is explicitly not native/control approval",SA.current_control_peer===null&&SA.fresh_native_authority===null&&SA.native_admission===false);
 check("full source authority copied exactly to template",eq(A.current_source_authority_required,SA));
 check("source peer reference consistent in template inputs target",pinEq(A.required_current_source_review_pin,SA.genuine_peer)&&pinEq(I.authority.genuine_source_review,SA.genuine_peer)&&target.source_review_blob===SA.genuine_peer.git_blob_sha1);
 check("full18/17 and4+4 interfaces retained",eq(SA.public_arities,[18,17])&&eq(SA.full_literal_arities,[18,17])&&SA.source_outputs===4&&SA.audit_outputs===4&&SA.full_literal_declarations===2&&Q.ordered_outputs===8);
 for(const [role,file] of [["source","source/OneEightLow111FourMiddleSuccessor.lean.txt"],["audit","source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"]]){
  const raw=fs[file],ns=raw.match(/^namespace (\S+)/m)?.[1],commands=[...raw.matchAll(/^(#check|#print axioms)\s+(\S+)\s*$/gm)].map(m=>m[1]+" "+m[2]),queries=commands.map(c=>[c.startsWith("#check ")?"check":"axioms",ns+"."+c.split(" ").at(-1)]);
  check(role+" complete exact ordered commands",eq(commands,target[role+"_commands"])&&commands.length===4);
  check(role+" exact fully qualified query identities",eq(queries,target[role+"_queries"])&&eq(queries,Q[role+"_queries"]));
  check(role+" exact direct imports",eq([...raw.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]),target[role+"_imports"]));
 }
 check("full literal declaration count2",([...fs["source/OneEightLow111FourMiddleSuccessorAudit.lean.txt"].matchAll(/^theorem literal_/gm)]).length===2);
 for(const [key,pin] of Object.entries(I.pins)){const path=I.pin_paths[key],row=byPath.get(path);check("current input exact path/pin:"+key,!!path&&pinEq(pin,row));}
 const oldI=JSON.parse(old["INPUT_BINDINGS.json"]),oldA=JSON.parse(old["ACTIVATION.TEMPLATE.json"]),oldC=JSON.parse(old["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),C=JSON.parse(fs["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 for(const key of ["provider_selection","count_joins","resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification","accounting","required_actual_actor"])check("unchanged control joins:"+key,eq(I[key],oldI[key]));
 for(const key of ["provider_restoration","limits","runner_budget_seconds","prior_accounting","deduplication","required_actual_actor","approved_public_evidence_helper"])check("unchanged activation boundary:"+key,eq(A[key],oldA[key]));
 check("all36 carrier rows and import rows exact",eq(C.objects,oldC.objects)&&eq(C.accepted_imports,oldC.accepted_imports));
 check("actual original238 baseline and current accounting whole unchanged",fs["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]===old["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]&&fs["CURRENT_PREPARATION_ACCOUNTING.json"]===old["CURRENT_PREPARATION_ACCOUNTING.json"]);
 check("fresh operative authority remains disabled/null",A.enabled===false&&A.task===null&&A.activation_id===null&&A.current_control_review_pin===null&&A.approved_task_id===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&I.authority.current_control_review===null&&I.authority.operative_ledger===null);
 check("exact797 current actor retained",I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797&&fs["HOSTED_RUNNER.py"].includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 check("operative current review alias remains root CURRENT_CONTROL_REVIEW.json",fs["HOSTED_WORKFLOW.yml.txt"].includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&fs["HOSTED_RUNNER.py"].includes('evidence / "control/CURRENT_CONTROL_REVIEW.json"'));
 return{schema:"p196-sole240-independent-final-successor-comparisons-v1",rows,comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),preserved_original_origins:preserved,metadata:{documents:9,operations:279,key_orders:12},prior109_rerun:false,prior69_join_observations_rerun:false,source_suites:0,native:0};
}