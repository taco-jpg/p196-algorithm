function checkSource03Control02Concrete(load,hash) {
 const c=load("n42s3c:CALLER"),b=load("n42s3:CALLER"),cfg=load("n42s3c:CFG"),p=load("n42s3c:PROGRAM_PINS"),env=load("n42s3c:ENVELOPE"),w=load("n42s3c:WORKFLOW_TEXT");
 const failures=[],groups={};let checks=0;const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const ck=(group,label,pass)=>{checks++;groups[group]=(groups[group]||0)+1;if(!pass)failures.push({group,label});};
 const gate=load("n42s3c:PROGRAM:gate"),required=gate.match(/assert c\['status'\] == '([^']+)'/)[1];
 ck("operative","actual caller status",c.status===required);
 ck("operative","fresh branch",c.branch===cfg.branch&&w.includes("branches: ["+cfg.branch+"]"));
 ck("operative","fresh parent",c.parent_commit===cfg.parent);
 ck("operative","gate identity",c.controller_sha256===p.gate.sha256);
 ck("operative","wrapper pin",eq(c.restoration_helper,p.wrapper));
 ck("operative","publication pin",eq(c.publication_helper,p.publication_helper));
 for(const k of ["target_order","targets","modules","accepted_context","interrupted_native_attempts","original_source_commit","artifact","expected_compiler_sha256","expected_checker_sha256","checker_source_commit","target_reachable_project_dependencies","target_reachable_project_dependency_count","accepted_after322_groups","local_original_entries"])ck("unchanged",k,eq(c[k],b[k]));
 ck("counts","42 targets",c.target_order.length===42&&Object.keys(c.targets).length===42);
 ck("counts","72 endpoints",Object.values(c.targets).reduce((n,t)=>n+t.endpoints.length,0)===72);
 ck("counts","412 modules",Object.keys(c.modules).length===412&&c.verified_dependency_count===412);
 ck("counts","1046 staged",load("n42s3c:PROGRAM:wrapper").includes("len(expected_files) == 1046"));
 ck("counts","two original unknown attempts",c.interrupted_native_attempts.length===2&&c.interrupted_native_attempts.every(x=>x.status==="UNKNOWN_UNCOLLECTED"));
 for(const [path,pin]of Object.entries(b.public_files))ck("old_public",path,eq(c.public_files[path],pin));
 const rows=new Map(load("n42s3c:CURRENT_KNOWN_ROWS").map(r=>[r.path,r]));
 for(const [path,pin]of Object.entries(c.public_files)){const r=rows.get(path);ck("actual_public_map",path,!!r&&r.sha256===pin.sha256&&r.bytes===pin.bytes);}
 for(const [name,key,op]of [["dual","DUAL_PLAN","copy_operation_id"],["adjacent","ADJACENT_PLAN","adjacent_copy_operation_id"]]){
  const plan=load("n42s3c:"+key),block=name==="dual"?c.selected_hosted_dual_copy:c.selected_hosted_adjacent_copy;
  ck("selective",name+" plan",eq(block.plan,load("n42s3c:"+key+"_pin")));
  ck("selective",name+" helper",eq(block.helper,plan.helper));
  ck("selective",name+" operation",plan.copy_operation_id===cfg[op]);
  ck("selective",name+" guard",plan.native_guard===cfg.guard);
  ck("selective",name+" helper literal",load("n42s3c:PROGRAM:"+(name==="dual"?"selected_hosted_helper":"selected_adjacent_helper")).includes(cfg[op]));
  ck("selective",name+" wrapper helper hash",load("n42s3c:PROGRAM:wrapper").includes(block.helper.sha256));
 }
 const caller=load("n42s3c:CALLER_pin"),ePin=load("n42s3c:ENVELOPE_pin");
 ck("envelope","exact file key",env.source_pins.file==="source_pins.json");
 ck("envelope","repository path",env.repository_path===ePin.path);
 ck("envelope","external acyclic",!(ePin.path in c.public_files));
 ck("envelope","branch guard",env.branch===cfg.branch&&env.native_guard===cfg.guard);
 ck("envelope","42 order72",eq(env.target_order,c.target_order)&&env.endpoint_audit_count===72);
 ck("envelope","inventory unchanged",env.inventory_blob===load("n42s3:SOURCE_RECORDS_pin").blob);
 for(const k of ["blob","sha256","bytes"]){ck("envelope","caller "+k,env.source_pins[k]===caller[k]);ck("envelope","helper "+k,env.publication_helper[k]===p.publication_helper[k]);}
 ck("envelope","caller cap",caller.bytes<=33554432);
 ck("workflow","caller SHA",w.includes(caller.sha256));ck("workflow","envelope SHA",w.includes(ePin.sha256));ck("workflow","manifest SHA",w.includes(load("n42s3c:CHECKOUT_MANIFEST_pin").sha256));
 ck("workflow","depth18",w.includes("--depth=18")&&!w.includes("--depth=16"));
 ck("workflow","single exact fetch",(w.match(/ fetch --no-tags --no-recurse-submodules/g)||[]).length===1);
 ck("workflow","fixed wall limits",w.includes("timeout-minutes: 165")&&w.includes("timeout-minutes: 155"));
 ck("workflow","fresh guard",w.includes(cfg.guard));
 const lines=load("n42s3c:CHECKOUT_MANIFEST_LINES"),set=new Set(lines);
 ck("checkout","exact sorted unique",eq(lines,[...set].sort()));
 for(const path of Object.keys(c.public_files))ck("sparse_public",path,set.has("/"+path));
 ck("checkout","only current report glob",lines.filter(x=>x.includes("*")).length===1&&set.has("/"+cfg.report_prefix+"/**"));
 ck("checkout","size cap",load("n42s3c:CHECKOUT_MANIFEST_pin").bytes<=2097152);
 ck("checkout","17 ancestors",load("n42s3c:ANCESTRY").expected_existing_ancestors.length===17);
 ck("closed","original1/0/0",eq(load("n42s3i:CLOSED_OUTCOME").counts,{log:1,carrier:0,decode:0}));
 ck("closed","new slotszero",Object.values(cfg.original_slots).every(x=>x===0)&&!cfg.guard_created&&!cfg.ref_created);
 return {schema:"p196.remaining42-source03-control02-concrete-author-checks.v1",status:failures.length?"FAIL":"PASS_METADATA_ONLY",effective_checks:checks,groups,failures,adopted_program_checks:84,independent_admission_contract_checks:83,independent_program_checks:272,executed_program_bodies:false,original_calls:0,native_calls:0,ref_actions:0};
}
