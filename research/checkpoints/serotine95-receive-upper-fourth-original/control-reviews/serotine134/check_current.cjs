"use strict";
// Source and ordinary-metadata checks only: no candidate Python, parser, native process, or archive.
module.exports=function review(I,H) {
 const checks=[],D={},R=Object.fromEntries(I.references.map(r=>[r.id,r]));
 const T=id=>{if(!R[id])throw Error("Missing "+id);return R[id].text;},J=id=>JSON.parse(T(id));
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),A=(name,pass)=>checks.push({name,pass:pass===true}),E=(name,a,b)=>A(name,eq(a,b));
 const K=o=>Object.keys(o).sort(),count=(s,x)=>s.split(x).length-1,pair=p=>({bytes:p.bytes,sha256:p.sha256}),pin=(s,p)=>eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const py=v=>JSON.stringify(canon(v),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
 const source="57f01e924b387b5a8b1930719652beffbb5bddb7",bindingCommit="609b75c702577a8a72d9dfcb386b55a04fe3adf5",prefix="research/checkpoints/serotine95-receive-upper-fourth-original";
 const program=T("core/receive_originals.py"),validator=T("core/validate_originals.py"),workflow=T("core/workflow_candidate.yml.txt"),stageRef=T("core/NativeGate.stage.py.txt");
 const delta=J("core/CONTROL_DELTA.json"),plan=J("core/RECEIVE_PLAN.json"),contract=J("binding/REVIEW_CONTRACT.json"),binding=J("binding/ACTUAL_SOURCE_BINDING.json");
 const C=J("core/cases/run-52362779322/CASE.json"),ia=J("core/INPUT_AUTHORITY.json"),scope=J("core/cases/run-52362779322/ORIGINAL_SCOPE.json"),inv=J("core/FULL_TYPE_INVENTORY.json");
 const res=J("authority/result_origin"),acc=J("authority/acceptance_origin"),union=J("authority/provider_union_origin"),SB=J("core/STAGE_RECORD_BINDINGS.json"),modules=plan.module_order,O=C.original,kinds=["compile","replay","audit"];
 E("fixed review identity",[I.source_commit,I.binding_commit,I.prefix],[source,bindingCommit,prefix]);
 A("unique references",I.references.length===K(R).length);
 for(const r of I.references) {A("whole ordinary reference "+r.id,pin(r.text,r.pin));A("immutable ordinary locator "+r.id,/^https:\/\/(?:raw\.githubusercontent\.com\/taco-jpg\/p196-algorithm\/[0-9a-f]{40}\/|api\.github\.com\/repos\/taco-jpg\/p196-algorithm\/(?:git\/|contents\/))/.test(r.url));}
 E("actual source parent",J("source-commit").parents.map(x=>x.sha),["512aa21b2f62085068657adef7f19899aea5b851"]);
 E("actual source tree",J("source-commit").tree.sha,"4ec6537fa3a133137e14b9a800ba92f4911dc76d");
 E("actual binding parent",J("binding-commit").parents.map(x=>x.sha),[source]);
 E("bound current identity",[binding.source_commit,binding.source_tree,binding.source_subtree,binding.prefix],[source,J("source-commit").tree.sha,"1b40022fa079cb37d9aed839ef0709884ce54749",prefix]);
 E("contract current identity",contract.reviewed_source_commit,source);
 E("current report schema",contract.report_schema,"p196-one-bundle-upper-fourth-receiver-control-review-v1");
 E("required report fields",contract.required_report_fields,["schema","status","source_commit","reviewer","checks_passed","checks_failed","receiver_sha256","validator_sha256","workflow_sha256","prepared_plan_sha256"]);
 E("exact excluded author",[binding.source_author,contract.author,contract.baseline_receiver_author,plan.source_author],Array(4).fill("Native117 /root/native117_retry"));
 A("two distinct nonauthor controls required",binding.independent_current_control_by_author===false&&contract.two_distinct_non_author_reviewers_required===true);
 const tree=J("actual/source-subtree"),dirs=J("actual/source-directory"),leaves=tree.tree.filter(x=>x.type==="blob");
 A("complete current subtree",tree.truncated===false&&tree.sha===binding.source_subtree);
 E("actual subtree vs documentary binding",tree,binding.actual_source_tree);
 E("exact source leaf set",leaves.map(x=>x.path).sort(),binding.files.map(x=>x.name).sort());A("twenty source leaves",leaves.length===20&&binding.files.length===20);
 for(const f of binding.files) {const l=leaves.find(x=>x.path===f.name);A("actual current leaf "+f.name,l&&l.mode==="100644"&&l.sha===f.git_blob&&l.size===f.bytes&&f.path===prefix+"/"+f.name&&pin(T("core/"+f.name),f));if(!f.name.includes("/"))A("source-addressed directory "+f.name,dirs.some(x=>x.path===f.path&&x.sha===f.git_blob&&x.size===f.bytes&&x.url.endsWith("?ref="+source)));}
 function apply(s,frames,label,reverse=false){let out=s;for(const [i,f]of(reverse?[...frames].reverse():frames).entries()){const a=reverse?f.after:f.before,b=reverse?f.before:f.after;A(label+" exact occurrence "+i,count(out,a)===f.count);out=out.split(a).join(b);}return out;}
 for(const [kind,file]of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]) {const b=T("baseline/"+file),a=T("core/"+file),d=delta[kind];A(kind+" baseline whole pin",pin(b,d.before));A(kind+" current whole pin",pin(a,d.after));E(kind+" exact forward",apply(b,d.frames,kind+" forward"),a);E(kind+" exact inverse",apply(a,d.frames,kind+" inverse",true),b);}
 E("exact adaptation scope",delta.scope,{providers:[3,3],endpoints:[7,9],members:[24,24],receipts:[9,9],historical_context:[126,129]});
 A("eight receiver frames seventeen occurrences",delta.receiver.frames.length===8&&delta.receiver.frames.reduce((n,f)=>n+f.count,0)===17);A("two workflow frames",delta.workflow.frames.length===2);
 function blocks(s){const ds=[...s.matchAll(/^(?:def|class) (\w+)[^\n]*\n/gm)];return Object.fromEntries(ds.map((d,i)=>[d[1],(i+1<ds.length?s.slice(d.index,ds[i+1].index):s.slice(d.index,s.indexOf('if __name__ == "__main__":',d.index)).trimEnd()+"\n")]));}
 const before=blocks(T("baseline/receive_originals.py")),current=blocks(program);
 E("all callable names",K(before),K(current));A("twenty-six callables",K(current).length===26);
 for(const f of delta.receiver.callable_ledger){A("complete callable pins "+f.name,pin(before[f.name],f.before)&&pin(current[f.name],f.after));A("literal callable classification "+f.name,(before[f.name]===current[f.name])===f.literal);}
 E("four changed callable blocks",K(current).filter(n=>before[n]!==current[n]),["main","publish_batch","publish_group","review_gate"]);A("twenty-two literal bodies",K(current).filter(n=>before[n]===current[n]).length===22);
 for(const [file,field]of [["validate_originals.py","validator"],["NativeGate.stage.py.txt","native_stage"]]){E("complete literal "+file,T("core/"+file),T("baseline/"+file));A("literal fixed pin "+file,pin(T("core/"+file),delta.literal[field]));}
 const controller=T("authority/current_controller_origin"),si=controller.indexOf("    def stage(self,index,kind,target):"),se=controller.indexOf("\n    def ",si+5);
 E("actual original NativeGate.stage",controller.slice(si,se<0?controller.length:se+1),stageRef);
 A("actual record serializer",controller.includes(delta.literal.record_function.text)&&pin(delta.literal.record_function.text,delta.literal.record_function.pin));E("serializer ledger",SB.original_record_function,delta.literal.record_function);
 E("literal inherited native intake",T("authority/current_native_intake_origin"),T("authority/baseline_native_intake_origin"));
 for(const id of ["baseline/root-control","baseline/peer-control"]){const old=J(id);A("historical baseline control "+id,old.status==="PASS"&&old.source_commit===delta.baseline.source_commit&&old.checks_failed===0&&old.checks_passed>0&&old.reviewer!==plan.source_author);A("baseline program pins "+id,old.receiver_sha256===delta.receiver.before.sha256&&old.validator_sha256===delta.literal.validator.sha256&&old.workflow_sha256===delta.workflow.before.sha256);}
 A("distinct historical baseline reviewers",J("baseline/root-control").reviewer!==J("baseline/peer-control").reviewer);
 E("prepared parent",plan.prepared_input_parent,binding.parent_commit);E("prepared status",plan.status,"PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
 const freeze=["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"];
 A("five future fields null",freeze.slice(1).every(k=>plan[k]===null));
 A("exact six freeze fields in code",program.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 E("fixed current cardinalities",[plan.group_count,plan.selected_module_count,plan.full_endpoint_count,plan.selected_member_count],[1,3,9,24]);
 E("provider order",C.providers.map(x=>x.module),modules);E("frozen scope order",scope.targets.map(x=>x.module),modules);
 for(const [file,p]of Object.entries(plan.input_pins))A("prepared complete input "+file,pin(T("core/"+file),p));
 for(const [key,file]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])A("contract current pin "+key,pin(T("core/"+file),contract[key]));
 E("workflow plan pin",plan.workflow_pin,contract.workflow_pin);
 E("exact configured case pin",plan.cases,[{case_id:C.case_id,path:"cases/"+C.case_id+"/CASE.json",pin:H(T("core/cases/"+C.case_id+"/CASE.json"))}]);

 E("fixed run tuple",[O.run_id,O.job_id,O.run_attempt,O.head,O.artifact_id],[52362779322,161958734246,1,"f55a35168bfbb279f7096a4eaeec606f91d8d1d2",18077828936]);
 E("saved result identity",res.identity,ia.native_identity);E("case run identity",res.identity,{run_id:O.run_id,job_id:O.job_id,run_attempt:O.run_attempt,head:O.head});
 const run=res.original_metadata.run,job=res.original_metadata.job;
 A("saved completed successful push and job",run.id===O.run_id&&run.head_sha===O.head&&run.event==="push"&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success"&&job.id===O.job_id&&job.run_id===O.run_id&&job.status==="completed"&&job.conclusion==="success");
 E("saved admission counts/status",[res.status,res.checks_passed,res.checks_failed,res.native_stage_count,res.accepted_module_count,res.accepted_endpoint_count],["TRANSCRIPT_VALID_FULL_NATIVE_RESULT",354,0,9,3,9]);
 A("full saved acceptance",res.full_cohort_native_acceptance===true&&res.all_selected_modules_admitted===true&&res.blockers.length===0&&res.failed_stages.length===0);
 E("case partition",C.original_partition,res.partition);E("no failed or unattempted modules",res.partition,{accepted:modules,failed:[],incomplete_unaccepted:[],unattempted:[]});
 E("native source authority",[C.original_source_packet_commit,res.source_core,acc.runtime_source,ia.native_source],Array(4).fill("680ec6f12f32fdbf8a7ec686bd2576424bb1bc8f"));
 E("acceptance exact accepted records",acc.accepted,res.accepted);E("acceptance exact accepted authorities",acc.accepted_authority,res.accepted_authority);
 E("case saved accepted records",C.original_accepted_records,res.accepted);E("INPUT_AUTHORITY exact accepted authorities",ia.accepted_authority,res.accepted_authority);
 E("complete frozen scope",C.original_scope,scope);E("scope actual bytes",T("core/cases/run-52362779322/ORIGINAL_SCOPE.json"),T("authority/original_scope_origin"));
 A("scope full pin",pin(T("core/cases/run-52362779322/ORIGINAL_SCOPE.json"),C.original_scope_pin));
 for(const [k,v]of Object.entries(ia).filter(([k,v])=>k.endsWith("_origin")&&v&&v.commit&&v.path))A("exact authority origin "+k,pin(T("authority/"+k),v));
 E("full type origin bytes",T("core/FULL_TYPE_INVENTORY.json"),T("authority/full_type_inventory_origin"));E("artifact metadata origin bytes",T("core/ARTIFACT_METADATA.json"),T("authority/artifact_metadata_origin"));
 const artifacts=J("core/ARTIFACT_METADATA.json"),matches=artifacts.artifacts.filter(a=>a.id===O.artifact_id),artifact=matches[0];
 A("one exact selected artifact",matches.length===1&&artifact.expired===false&&artifact.name===O.artifact_name);E("selected metadata complete",artifact,ia.selected_artifact);
 E("outer artifact exact tuple",[artifact.workflow_run.id,artifact.workflow_run.head_sha,artifact.size_in_bytes,artifact.digest],[O.run_id,O.head,O.zip_bytes,"sha256:"+O.zip_sha256]);
 E("saved inner bundle",res.original_inner_bundle,ia.inner_bundle);E("case inner bundle",[O.tar_member,O.tar_bytes,O.tar_sha256],[ia.inner_bundle.member,ia.inner_bundle.bytes,ia.inner_bundle.sha256]);
 E("external accounting",[acc.original_requests,acc.wrapper_invocations,acc.generic_invocations,acc.original_closed,acc.parser_closed,acc.archive_requests],[1,1,1,true,true,0]);
 E("case external original/parser counts",[C.original_parser_entry_accounting.original_acquisitions,C.original_parser_entry_accounting.wrapper_entries,C.original_parser_entry_accounting.generic_validator_entries,C.original_parser_entry_accounting.rejected_before_generic],[1,1,1,0]);
 A("pure counters separately zero",["original_endpoint_requests","artifact_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations"].every(k=>res[k]===0)&&res.actual_original_invocation_claimed_by_this_source===false);
 E("untouched archive latch",[C.archive_latch.owner,C.archive_latch.state,C.archive_latch.requests,C.archive_latch.maximum_requests],["Root95","UNREQUESTED0",0,1]);
 E("original/parser closed",[C.original_terminal_latch,C.saved_parser_latch],["CLOSED_SPENT1","CLOSED_SPENT1"]);
 A("receiving still pending",acc.receiving_complete===false&&acc.retained_provider_count===129&&acc.prospective_provider_count_after_receiving===132);
 E("historical union cardinalities",[union.provider_count,union.ready_provider_count,union.source_object_files,union.ready_source_object_files],[129,129,258,258]);
 E("historical union order",union.providers.map(x=>x.module),union.order);
 const oldObjects=Object.fromEntries(union.providers.map(p=>[p.module,pair(p.object)]));
 E("complete old object map in case",C.expected_old_objects,oldObjects);E("complete old object map in result",res.complete_expected_old_objects,oldObjects);E("complete old object map in authority",ia.expected_old_objects,oldObjects);
 A("129 old modules exclude all three new",K(oldObjects).length===129&&modules.every(n=>!(n in oldObjects))&&C.original_old_module_count===129);
 A("one exact dependency context hash",C.providers.every(p=>p.accepted_record.dependency_context_sha256===C.dependency_context_sha256));
 E("result full inventory",inv,res.full_type_inventory);E("acceptance full inventory",inv,acc.full_type_inventory);
 E("inventory cardinalities",[inv.new_module_count,inv.new_endpoint_count,inv.modules.length],[3,9,3]);E("inventory module order",inv.modules.map(x=>x.module),modules);
 const apiEvidence=[],stagePins=[],acceptedPins=[],selected=Object.values(C.shared_member_paths),available=Object.fromEntries(union.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}])),sourceMap=Object.fromEntries(C.providers.map(p=>[p.module,p.source.sha256]));
 let known=0,objects=0;
 C.providers.forEach((p,index)=>{
  const label=p.module.split(".").pop(),base="core/cases/"+C.case_id+"/",src=T(base+"sources/"+label+".lean.txt"),audit=T(base+"audits/"+label+".lean.txt"),target=scope.targets[index],authority=res.accepted_authority[index],inventory=inv.modules[index],record=res.accepted[index];
  E(label+" target position",[p.original_target_index,p.module],[index+1,target.module]);
  E(label+" complete accepted record",p.accepted_record,record);E(label+" complete full type",p.full_type,inventory);E(label+" accepted full type",authority.full_type_inventory,inventory);E(label+" authority accepted record",authority.accepted_record,record);
  E(label+" source authority",p.source_authority,authority.source_origin);E(label+" audit authority",p.audit_authority,authority.audit_origin);
  for(const [role,text]of [["source",src],["audit",audit]]){A(label+" "+role+" whole pin",pin(text,p[role]));E(label+" "+role+" actual origin",text,T("origin/"+label+"/"+role));E(label+" scope "+role+" pins",[target[role+"_bytes"],target[role+"_sha256"],target[role+"_git_blob"]],[p[role].bytes,p[role].sha256,p[role].git_blob]);}
  E(label+" exact imports",src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),p.imports);E(label+" direct dependency names",K(p.direct_dependency_pins),[...p.imports].sort());
  for(const dep of p.imports)E(label+" same available source/object "+dep,p.direct_dependency_pins[dep],available[dep]);
  E(label+" accepted endpoints",record.endpoints,p.endpoints);E(label+" inventory endpoints",inventory.endpoints,p.endpoints);
  A(label+" no invented canonical authority",record.status==="STANDALONE_ACCEPTED_MODULE"&&record.trace===null&&record.canonical_replay_key===null&&record.canonical_verifier_invoked===false&&record.ledger_written===false&&record.old_module_builds===0&&record.old_module_replays===0&&record.old_mathematical_credit===0&&p.accepted_key===null);
  E(label+" original accepted origins",[record.source_commit,record.original_source_packet_commit],[O.head,C.original_source_packet_commit]);E(label+" accepted source/object",[record.source_bytes,record.source_sha256,record.object],[p.source.bytes,p.source.sha256,p.object]);
  A(label+" numeric imported count",record.explicit_imported_types===p.endpoints.length);
  const examples=[...audit.matchAll(/^example([\s\S]*?):= by\s*\n\s*exact ([^\n]+)\n/gm)];
  A(label+" exact audit example count",examples.length===p.endpoints.length);
  E(label+" source prints",[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),p.endpoints);E(label+" audit prints",[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),p.endpoints);
  p.endpoints.forEach((ep,ei)=>{
   const short=ep.slice(p.module.length+1),start=src.indexOf("theorem "+short),endName=start+("theorem "+short).length,end=src.indexOf(":= by",endName),raw=src.slice(endName,end),args=inventory.argument_order[ep],ex=examples[ei];
   A(ep+" declaration extraction",start>=0&&end>endName);E(ep+" complete raw type",raw,inventory.raw_public_types[ep]);E(ep+" expanded raw type",inventory.raw_expanded_types[ep],raw);E(ep+" complete trimmed types",[inventory.full_public_types[ep],inventory.full_expanded_types[ep]],[raw.trim(),raw.trim()]);
   A(ep+" literal audit type and caller",!!ex&&ex[1]===raw&&ex[2]===ep+" "+args.join(" "));E(ep+" caller count",args.length,inventory.explicit_argument_counts[ep]);
   A(ep+" exact standard axioms",Array.isArray(record.observed_axioms[ep])&&new Set(record.observed_axioms[ep]).size===record.observed_axioms[ep].length&&record.observed_axioms[ep].every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
   apiEvidence.push({endpoint:ep,raw_pin:H(raw),full_pin:H(raw.trim()),arguments:args,caller_count:args.length});
  });
  E(label+" complete four maps",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].map(k=>K(inventory[k])),Array(4).fill([...p.endpoints].sort()));
  const pre=Object.fromEntries(modules.map((n,j)=>[n,j<index?C.providers[j].object:null])),post={...pre,[p.module]:p.object},path=p.module.replace(/\./g,"/");
  const paths={source:"actual-target-files/"+path+".lean",object:"actual-target-files/"+path+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
  for(const kind of kinds)paths[kind+"_receipt"]="stages/"+String(index+1).padStart(2,"0")+"-"+kind+".json";
  E(label+" seven original member names",p.member_paths,paths);selected.push(...Object.values(p.member_paths));objects+=p.object.bytes;
  const recordText=py(record),recordPin=H(recordText);acceptedPins.push({module:p.module,...recordPin});A(label+" exact record serialization",pin(recordText,SB.serialized_accepted_record_pins[index]));
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+recordPin.bytes;
  E(label+" three receipt names",record.stage_receipts.map(x=>x.name),kinds.map(kind=>String(index+1).padStart(2,"0")+"-"+kind));

  p.saved_stage_records.forEach((s,ki)=>{
   const kind=kinds[ki],name=String(index+1).padStart(2,"0")+"-"+kind,stage=res.stages.find(x=>x.name===name),without={...stage};delete without.name;
   E(name+" exact complete stage",s,without);E(name+" same source map",[s.source_hashes_before,s.source_hashes_after],[sourceMap,sourceMap]);E(name+" same object transitions",[s.object_hashes_before,s.object_hashes_after],[kind==="compile"?pre:post,post]);E(name+" direct dependency objects",s.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available[dep].object])));E(name+" context",s.dependency_context_sha256,C.dependency_context_sha256);
   A(name+" successful strict stage",s.status==="PASS"&&s.module===p.module&&s.kind===kind&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
   const lean=res.stages[0].command[0],checker=record.checker.path,cmd=kind==="compile"?[lean,...C.runtime.flags,"-o",path+".olean",path+".lean"]:kind==="replay"?[checker,"-v",p.module]:[lean,...C.runtime.flags,"ImportedAudit"+(index+1)+".lean"];
   E(name+" official command",s.command,cmd);E(name+" context directory",s.cwd,C.runtime.context_path);
   A(name+" exact execution environment",s.environment.LEAN_PATH===C.runtime.context_path&&s.environment.LEAN_SYSROOT===lean.split("/").slice(0,-2).join("/")&&s.environment.LC_ALL==="C"&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>s.environment[k]==="1"));
   E(name+" exact cap",s.address_space_limit_bytes,C.runtime.address_space_limit_bytes);
   A(name+" finite elapsed limits and one CPU",s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(s[k])&&s[k]>=0&&s[k]<=C.runtime.max_native_wall_seconds));
   const raw=py(s),p0=H(raw),receipt=record.stage_receipts[ki],sp=SB.serialized_record_pins.find(x=>x.name===name),rb=res.stage_record_bindings.find(x=>x.name===name);
   A(name+" serialized original receipt pin",p0.sha256===receipt.sha256&&pin(raw,sp)&&rb.receipt_sha256===p0.sha256&&receipt.status==="PASS");stagePins.push({name,...p0});known+=p0.bytes;
  });
  available[p.module]={source:pair(p.source),object:pair(p.object)};
 });
 E("all nine serialized pins",stagePins,SB.serialized_record_pins);E("all three accepted record pins",acceptedPins,SB.serialized_accepted_record_pins);E("all nine saved bindings",SB.bindings,res.stage_record_bindings);E("all accepted receipts",SB.accepted_receipts,res.accepted.flatMap(r=>r.stage_receipts));
 E("ordered nine stages",res.stages.map(s=>s.name),C.providers.flatMap((p,i)=>kinds.map(k=>String(i+1).padStart(2,"0")+"-"+k)));
 A("twenty-four unique selected members",selected.length===24&&new Set(selected).size===24);
 E("three shared members",C.shared_member_paths,{artifact_bindings:"artifact-bindings.json",dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json"});
 E("known selected byte calculation",known,5168353);E("aggregate selected cap",known+3*1048576,C.limits.max_selected_total_bytes);E("measured object cap",Math.max(...C.providers.map(p=>p.object.bytes)),C.limits.max_object_bytes);
 E("exact zip and inner caps",[C.limits.max_zip_bytes,C.limits.max_tar_gzip_bytes,C.limits.max_zip_uncompressed_bytes],[O.zip_bytes,O.tar_bytes,O.tar_bytes]);
 E("all current bounded extraction limits",C.limits,{max_metadata_bytes:1048576,max_object_bytes:2969992,max_selected_total_bytes:8314081,max_tar_gzip_bytes:10555974,max_tar_members:4096,max_total_uncompressed_bytes:134217728,max_zip_bytes:10523277,max_zip_members:32,max_zip_uncompressed_bytes:10555974});
 A("both 3-per-module formulas",count(program,'"original_stage_receipts": 3 * len(verified)')===2);A("batch9 constant",current.publish_batch.includes('"original_stage_receipts": 9'));
 const guardStrings=[
 ['report current schema/status','report["schema"] == "p196-one-bundle-upper-fourth-receiver-control-review-v1" and report["status"] == "PASS"'],
 ['report actual source','report["source_commit"] == source and report["checks_failed"] == 0 and report["checks_passed"] > 0'],
 ['current author excluded','report["reviewer"] != "Native117 /root/native117_retry"'],
 ['two distinct reviewers','require(len(reviewers) == 2'],
 ['complete report pin','require(pins(raw) == expected["pin"]'],
 ['actual activation parent','[row["sha"] for row in commit["parents"]] == [config["activation_base"]]'],
 ['no prior output','tree_lookup(commit["tree"]["sha"], config["output_prefix"], {}) is None'],
 ['closed original/parser','case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"'],
 ['no other active workflow','require(not (ROOT / relative(name)).exists()'],
 ['current control prefix','expected["path"].startswith(PREFIX + "/control-reviews/")'],
 ['attempt1','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
 ['current metadata success','run["status"] == "completed" and run["conclusion"] == case["original_conclusion"]']];
 for(const[n,s]of guardStrings)A("fail-closed "+n,program.includes(s));
 A("exact current program prefix and IDs",program.includes('PREFIX = "'+prefix+'"')&&program.includes("ORIGINAL_IDS = ((52362779322, 18077828936),)"));
 A("workflow four actual packet references",count(workflow,prefix)===4&&!workflow.includes("three-fourth-four"));
 A("workflow full history and token not persisted",workflow.includes("fetch-depth: 0")&&workflow.includes("persist-credentials: false"));
 A("workflow limits and evidence",workflow.includes("timeout-minutes: 12")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600")&&workflow.includes("if: always()")&&workflow.includes("retention-days: 90"));
 A("workflow no Lean invocation",!/\b(?:lake|lean|lean4checker)\b/.test(workflow));
 A("immutable Git operations only",eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&plan.forbidden_ref_mutation===true&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 A("sole archive request follows persisted latch",count(current.receive,'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"')===1&&current.receive.indexOf('"UNKNOWN_NO_RETRY"')<current.receive.indexOf('with api(')&&current.receive.indexOf('record_state()')<current.receive.indexOf('with api('));
 A("request cap and no repeated output",current.receive.includes('STATE["original_download_requests"] <= 1')&&current.main.includes("not OUT.exists() and not OUT.is_symlink()"));
 A("signed destination transfer anonymous",current.api.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&current.api.includes("no retry"));
 A("no transcript parser or log endpoint",!program.includes('"/logs"')&&!program.includes("native_transcript_parser"));
 A("exact single inner bundle",current.receive.includes("len(regular) == 1")&&current.receive.includes('regular[0].filename == original["tar_member"]')&&current.receive.includes("Actual raw tar.gz pin"));
 A("safe bounded regular extraction",current.relative.includes('".." not in path.parts')&&current.receive.includes("not item.flag_bits & 1")&&current.receive.includes("item.isfile() and not item.issparse() and not item.linkname")&&current.receive.includes("Duplicate tar member"));
 A("all selected members and aggregate bound",current.receive.includes("set(members) == set(wanted)")&&current.receive.includes('selected_total <= limits["max_selected_total_bytes"]'));
 A("failure retains bytes without retry",current.main.includes('STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"')&&current.main.includes('group[key] = pins(path.read_bytes())'));
 A("additive publication actual parents and leaves",current.publish_files.includes('tree_lookup(base_tree, path, cache) is None')&&current.publish_files.includes('[p["sha"] for p in actual["parents"]] == [parent]')&&current.publish_files.includes('leaf["sha"] == pins(raw)["git_blob"]'));
 A("current descriptor and batch schemas",current.publish_group.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&current.publish_batch.includes('"schema": "p196-verified-one-original-upper-fourth-bundle-batch-v1"'));
 A("no canonical promotion",current.publish_group.includes('"canonical_keys": {module: None for module in verified}')&&current.publish_group.includes('"accepted_proof_processes": 0, "native_processes": 0'));
 A("subprocesses are readonly Git",count(program,"subprocess.")===2&&program.includes('["git", "show"')&&program.includes('["git", "rev-parse", "HEAD"]'));
 A("literal validator receipt and same-object bindings",validator.includes('receipt["sha256"] == sha(raw)')&&validator.includes('available[dep] == provider["direct_dependency_pins"][dep]')&&validator.includes('stage["object_hashes_before"] == (before if kind == "compile" else after)'));
 A("literal validator axiom admission",validator.includes('ALLOWED = {"propext", "Classical.choice", "Quot.sound"}')&&validator.includes('set(values) <= ALLOWED'));
 A("literal complete historical context",validator.includes('set(context["dependencies"]) == set(case["expected_old_objects"])')&&validator.includes('context["source_object_files"] == 2 * case["original_old_module_count"]'));

 const ar=J("author/report"),ap=J("author/receipt"),ac=J("author/commit"),af=J("author/final-commit"),at=J("author/final-subtree");
 E("current author source/binding",[ar.source_commit,ar.binding_commit,ap.source_commit,ap.binding_commit],[source,bindingCommit,source,bindingCommit]);
 E("actual author sole bound parent",ac.parents.map(x=>x.sha),[bindingCommit]);
 E("actual final sole author parent",af.parents.map(x=>x.sha),[ac.sha]);
 E("actual final fixed identity",[af.sha,af.tree.sha],["696330082b21b6310499394368447e1be51da0ad","250efe8ad7b1c7d148fe5aee64d788114ba7faef"]);
 A("actual author subtree complete",at.sha==="64333d87bccf698204ede60f2d64b005f32a108e"&&at.truncated===false);
 for(const f of binding.files)A("author final unchanged source "+f.name,at.tree.some(l=>l.path===f.name&&l.type==="blob"&&l.mode==="100644"&&l.sha===f.git_blob&&l.size===f.bytes));
 for(const name of ["ACTUAL_SOURCE_BINDING.json","REVIEW_CONTRACT.json"])A("author final unchanged binding "+name,at.tree.some(l=>l.path==="binding/"+name&&l.sha===H(T("binding/"+name)).git_blob&&l.size===H(T("binding/"+name)).bytes));
 A("author own counts attributed only",ar.checks_passed===501&&ar.checks_failed===0&&ap.current_returned_mjs_checks===501&&ap.checks_failed===0&&ar.author===plan.source_author&&ap.source_corrections===0);
 E("author exact program pins",[ar.receiver_pin,ar.validator_pin,ar.workflow_pin,ar.prepared_plan_pin],[H(program),H(validator),H(workflow),H(T("core/RECEIVE_PLAN.json"))]);
 A("no author receiving/custody action",["receiver_invocations","original_requests","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations"].every(k=>ap[k]===0));

 Object.assign(D,{source_commit:source,binding_commit:bindingCommit,source_tree:binding.source_tree,source_subtree:binding.source_subtree,program_pins:{receiver:H(program),validator:H(validator),workflow:H(workflow),prepared_plan:H(T("core/RECEIVE_PLAN.json"))},scope:{groups:1,modules:3,endpoints:9,members:24,receipts:9,historical_providers:129},api_evidence:apiEvidence,stage_pins:stagePins,accepted_pins:acceptedPins,selected_paths:selected.sort(),caps:{known_selected_bytes:known,objects_total:objects,shared_caps:3*1048576,max_selected_total:known+3*1048576,max_object:C.limits.max_object_bytes},freeze_fields:freeze});
 return {schema:"p196-serotine134-upper-fourth-receiver-independent-checks-v1",source_commit:source,binding_commit:bindingCommit,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,derived:D,operations:{candidate_python_execution:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0}};
};
