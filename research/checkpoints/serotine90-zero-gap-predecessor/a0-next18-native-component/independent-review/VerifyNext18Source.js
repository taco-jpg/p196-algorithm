"use strict";
function verifyNext18IndependentSource(input,U) {
 const checks=[],groups={};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const rec=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
 const id=raw=>rec(U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)));
 const check=(group,name,value)=>{if(!value)throw Error(group+": "+name);checks.push({group,name,status:"PASS"});groups[group]=(groups[group]||0)+1;};
 const body=(row,pin,label)=>{check("input",label,eq(id(row.body),rec(row.record))&&(!pin||id(row.body).git_blob===pin));return row.body;};
 const I=JSON.parse(body(input.original_input,"11497e9c446eb1998f0442645f7cbf20e9cc10b7","whole author input"));
 const index=JSON.parse(body(input.original_index,"4ce9abe498f74936af9f462eb2d6e680bb303b59","author index"));
 const contract=JSON.parse(body(input.original_contract,"8a111834e5fe4352b6d6875646b97577c82b40e1","contract"));
 body(input.author_verifier,"4036af4abfb0212941c6137d443dba51c627a9e4","author verifier");
 body(input.author_checks,"66c037a1388c1e7efb239779976f193f7ba41511","author310 result");
 body(input.observed_author_reproduction,"66c037a1388c1e7efb239779976f193f7ba41511","observed author reproduction");
 check("input","author310 exact once; no old suite",input.observed_author_reproduction.executions===1&&input.observed_author_reproduction.body===input.author_checks.body&&JSON.parse(input.author_checks.body).checks===310);
 check("input","utility exact",input.utility.body===I.utility.body&&eq(id(input.utility.body),rec(input.utility.record)));
 for(const [k,r] of Object.entries(I.evidence))body(r,null,"complete evidence "+k);
 const D=JSON.parse(body(I.inverse,"1f952a76f0e48f8d4dec60aed70682df29863933","whole inverse"));
 const P=Object.fromEntries(D.pairs.map(p=>[p.key,p]));
 const pins={controller:"a3ba3cf4d2eafa5aa870d8321d2ff0defe0a9ab2",scope:"ad7c740fdeed7a4835616306a3be6a20eca265f7",binding:"e45c3f208c8a54de5915d9ec0ebfa1a2faa69133",source:"850f33c42c050d25f282ff83c6b0dbbfc7937da8",audit:"d3535f0fae42d48fb3766eeb0a42e41065ebe034",core_source:"a6c205af60fc347466da55164a85034f67159923",core_audit:"b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e",engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91",runtime_helper:"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c",parent_helper:"8a2dca84f2248ddfd722c43dd37675375f64bdb4"};
 check("inverse","exact11 unique pairs",D.pairs.length===11&&new Set(D.pairs.map(p=>p.path)).size===11&&eq(Object.keys(P).sort(),Object.keys(pins).sort()));
 let stages=0,changed=0;
 for(const p of D.pairs){
  check("inverse",p.key+" complete identities",(p.before_body===null?p.before_record===null:eq(id(p.before_body),rec(p.before_record)))&&eq(id(p.after_body),rec(p.after_record))&&id(p.after_body).git_blob===pins[p.key]);
  let v=p.before_body===null?"":p.before_body;
  for(const s of p.stages){if(!Number.isInteger(s.offset_utf16)||s.offset_utf16<0||v.slice(s.offset_utf16,s.offset_utf16+s.before.length)!==s.before)throw Error("forward span "+p.key+"/"+s.label);v=v.slice(0,s.offset_utf16)+s.after+v.slice(s.offset_utf16+s.before.length);stages++;}
  check("inverse",p.key+" forward",v===p.after_body);
  for(const s of [...p.stages].reverse()){if(v.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error("inverse span "+p.key+"/"+s.label);v=v.slice(0,s.offset_utf16)+s.before+v.slice(s.offset_utf16+s.after.length);}
  check("inverse",p.key+" inverse",v===(p.before_body===null?"":p.before_body));changed+=p.before_body!==p.after_body?1:0;
 }
 check("inverse","11/4/7/51/51",eq(D.counts,{file_pairs:11,changed:4,literal:7,stages:51,positions:51})&&stages===51&&changed===4);
 for(const k of ["source","audit","core_source","core_audit","engine","exporter","runtime_helper"])check("literal",k+" unchanged",P[k].before_body===P[k].after_body&&P[k].stages.length===0);
 const C=P.controller.after_body,old=P.controller.before_body,H=P.parent_helper.after_body,E=P.engine.after_body,S=JSON.parse(P.scope.after_body),B=JSON.parse(P.binding.after_body),O=JSON.parse(P.scope.before_body),R=S.accepted_a0_requirement;
 function funcs(raw){const lines=raw.split("\n"),out=[];for(let i=0;i<lines.length;i++){const m=lines[i].match(/^([ \t]*)def ([A-Za-z_]\w*)\(/);if(!m)continue;let end=lines.length;for(let j=i+1;j<lines.length;j++)if(lines[j].trim()&&!lines[j].trim().startsWith("#")&&lines[j].search(/\S/)<=m[1].length){end=j;break;}out.push({name:m[2],body:lines.slice(i,end).join("\n")});}return out;}
 const F=funcs(C),OF=funcs(old),EF=funcs(E),get=(a,n)=>[...a].reverse().find(x=>x.name===n).body;
 const cm=raw=>raw.slice(raw.indexOf("class CompactInput:"),raw.indexOf("\nclass ",raw.indexOf("class CompactInput:")+1));
 check("literal","whole CompactInput unchanged",cm(C)===cm(old));
 for(const n of ["local_module","pin","valid_pin","sha_record","exact_paths","validate_parent_receipt","observed_compiler","export"])check("literal",n+" unchanged",get(F,n)===get(OF,n));
 for(const k of ["runtime","limits","allowed_axioms","parent_context","parent_contract","admitted_parent","compact_producer","preparation_limits"])check("literal",k+" baseline unchanged",eq(S[k],O[k]));

 check("scope","one/2/18/3 and26/63→65→27/66",eq(S.counts,{fresh_modules:1,new_full_endpoints:2,explicit_arguments:18,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_base_parent_objects:25,retained_base_parent_context_files:60,additional_accepted_objects:1,additional_accepted_context_files:3,retained_parent_objects:26,retained_parent_context_files:63,new_fixed_source_audit_files:2,initial_context_files:65,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0}));
 check("scope","one target/no infrastructure",S.targets.length===1&&S.infrastructure.length===0);
 check("scope","whole accepted core row literal",eq(R.core,O.targets[0]));
 check("scope","exact baseline producer control/scope",eq(rec(R.controller_record),id(old))&&eq(rec(R.scope_record),id(P.scope.before_body)));
 for(const f of [...S.fixed_input_files,...S.helpers]){const p=D.pairs.find(p=>p.path===f.path);check("scope","file "+f.path,!!p&&eq(rec(f.record),id(p.after_body)));}
 const row=S.targets[0],imports=raw=>[...raw.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),count=(text,needle)=>text.split(needle).length-1;
 check("interface","new source imports accepted core only",eq(imports(P.source.after_body),row.imports)&&eq(row.imports,[R.core.module]));
 check("interface","core imports Foundation only",eq(imports(P.core_source.after_body),R.core.imports)&&eq(R.core.imports,["P196.Foundations.LychrelDigitSums"]));
 check("interface","full9+9 argument order",eq(row.full_statements.map(x=>x.explicit_arguments),[9,9])&&row.full_statements.every(x=>x.argument_names.length===9));
 for(const t of row.full_statements)check("interface",t.endpoint+" full header/call/axioms",count(P.source.after_body,t.public_header+" := by")===1&&count(P.audit.after_body,t.full_header+t.header_delimiter)===1&&count(P.audit.after_body,t.full_call)===1&&count(P.audit.after_body,"#print axioms "+t.endpoint)===1);
 check("interface","two actual source prints in namespace",P.source.after_body.includes("namespace Direct196Overflow.AZeroMinimumWidthPalindromicCore")&&eq([...P.source.after_body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.endpoints.map(x=>x.split(".").pop())));
 check("interface","full type text covers both complete headers",row.full_statements.every(x=>I.types.body.includes(x.public_header)&&I.types.body.includes(x.full_header)));
 check("interface","full audit imports exact target",eq(imports(P.audit.after_body),[row.module]));
 check("interface","no added trusted assertion",!/\b(sorry|admit|native_decide)\b/.test(P.source.after_body)&&!/^axiom /m.test(P.source.after_body));
 const CL=JSON.parse(I.closure.body),API=JSON.parse(I.api.body);
 for(const [k,r] of [["api",I.api],["types",I.types],["closure",I.closure]])body(r,null,k+" exact");
 check("metadata","three source nodes/two project edges",CL.source_nodes.length===3&&eq(CL.project_edges,[[row.module,R.core.module],[R.core.module,"P196.Foundations.LychrelDigitSums"]]));
 check("metadata","eleven runtime bodies",CL.runtime_repository_files===11&&CL.runtime_files.length===11&&CL.runtime_files.every(r=>D.pairs.some(p=>p.path===r.path&&eq(rec(p.after_record),rec(r.record)))));
 check("metadata","API literal complete statements",eq(API.full_statements,row.full_statements)&&API.arguments===18&&API.endpoints===2);
 const raw31=["a0-core14-parent-validation.json","a0-core14-acceptance.json","attempt-result.json"];
 for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;raw31.push(...["started.json","process-result.json","stdout.bin","stderr.bin"].map(x=>"stages/"+n+"/"+x),n+".json");}
 for(const n of ["01-compile","02-replay","03-audit"])raw31.push(...["started.json","process-result.json","stdout.bin","stderr.bin"].map(x=>"stages/"+n+"/"+x),"stage-inputs/"+n+".json","stage-results/"+n+".json");
 const seteq=(a,b)=>a.length===b.length&&eq([...a].sort(),[...b].sort());
 check("inputs","exact31 original native records",new Set(raw31).size===31&&seteq(raw31,R.raw_members)&&seteq(raw31,CL.whole_parent31_required));
 const carried=R.raw_members.map(x=>R.raw_prefix+"/"+x).concat([R.root_binding_file,R.effective_binding_file,R.object_file]),full37=carried.concat([R.carrier_binding_file,...Object.values(R.review_files)]);
 check("inputs","34 carried plus3 separate authority files",carried.length===34&&new Set(full37).size===37&&seteq(full37,CL.exact_parent_input37));
 check("inputs","binding34 remains entirely unbound",seteq(Object.keys(B.accepted_a0.evidence_members),carried)&&Object.values(B.accepted_a0.evidence_members).every(x=>x.primary_member===null&&x.record===null));
 check("inputs","bounded archive/object/metadata",R.archive_cap_bytes===8589934592&&R.object_cap_bytes===536870912&&R.metadata_file_cap_bytes===8388608&&H.includes('<= 1024 * 1024 * 1024'));
 const tokens=(text,items)=>items.every(s=>text.includes(s));
 check("inputs","owned exact37 disjoint evidence root",tokens(H,['actual_paths == expected_paths and len(expected_paths) == 37','root == gate.tmp / r["evidence_root_directory"]','not root.is_relative_to(gate.work)','not path.is_symlink()']));
 check("inputs","whole parent byte authentication/protection",tokens(H,['g.require_identity(record, b["carrier"]["archive_record"], "whole accepted A0 carrier")','gate.protected_inputs[str(archive)] = record','carrier["status"] == "COMPLETE_OUTPUT_INVENTORY"','identity(carrier["files"][entry["primary_member"]]) == identity(entry["record"])']));
 check("inputs","actual reviews separately pinned; no invented schema",tokens(H,['for role, key in (("root", "root_admission_record"), ("peer", "independent_review_record")):','read(r["review_files"][role], b[key]'])&&R.actual_review_schema_policy.includes("No unseen future"));
 check("inputs","two bindings differ only in actual materialization fields",tokens(H,['set(root_binding) == set(effective)','set(root_binding) - {"input_root", "runtime_root", "whole_current_carrier_custody"}'])&&tokens(old,['binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),','whole_current_carrier_custody=str(prepared.archive))']));

 check("producer","complete original actual acceptance",tokens(old,['"schema": "p196-compact25-a0-core14-scoped-acceptance-v1"','"A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"'])&&tokens(H,['attempt["failure"] is None','receipt["status"] == r["native_acceptance_status"]','attempt["accepted_fresh_modules"] == receipt["fresh_modules"]']));
 check("producer","source/full14/same object exact",tokens(H,['accepted["full_statements"] == core["full_statements"]','identity(accepted["object"]) == identity(b["object_record"])','identity(accepted["source"]) == identity(core["source"])']));
 check("producer","literal original336 history and11/11",eq(R.prior_native_history,O.retry_history)&&eq(R.prior_native_budget_debits,O.retry_budget)&&tokens(H,['value["prior_native_history"] == r["prior_native_history"]','value["prior_native_budget_debits"] == r["prior_native_budget_debits"]']));
 check("producer","actual fingerprint includes bytes and size",tokens(get(EF,"file_record"),['"bytes": total','"size": after.st_size'])&&tokens(H,['type(record.get("bytes")) is int','record["git_blob"] == record["computed_git_blob"]']));
 check("producer","full historical epochs retained losslessly",tokens(H,['before == prior_after and after == before','all(after[p] == old for p, old in before.items())','parent["parent_context_epoch"] == base_epoch','receipt["final_context_records"] == prior_after']));
 check("producer","restoration compares byte identity and records separate epoch",tokens(H,['{p: identity(v) for p, v in current.items()} ==','{p: identity(v) for p, v in prior_after.items()}','"original_final26_context": prior_after, "new_parent26_context_epoch": current']));
 check("producer","exact original process command constructors",tokens(H,['[lean, *g.FLAGS, "--root=" + cwd, "-o", core["context_object"], core["context_source"]]','[checker, "-v", core["module"]]','[lean, *g.FLAGS, "--root=" + cwd, core["context_audit"]]','cwd = old_tmp + "/p196-original18-standalone/context"'])&&E.includes('WORK_NAME = "p196-original18-standalone"'));
 check("producer","complete process/start/schema/success joins",tokens(H,['for key in set(start) - {"schema", "status"}:','process["raw_streams_complete"] is True','process["returncode"] == 0 and process["timed_out"] is False','process["cleanup_error"] is None','process["residual_group_after_leader_exit"] is False']));
 check("producer","raw streams hashes/UTF8/warning bounds",tokens(H,['identity(process[stream]) == identity(g.byte_identity(body))','process["warning_seen"] is False','body.decode("utf-8", errors="strict")']));
 check("producer","two authentic compiler observations",tokens(H,['receipt["compiler_observations"] == observations','observations["before-native"]["lean_identity"] == observations["after-native"]["lean_identity"]'])&&get(EF,"compiler_observation").includes('self.compiler_records[phase] = rec'));
 check("producer","actual last phase compiler-after-native",H.includes('attempt["last_started_stage"] == "compiler-after-native"')&&get(EF,"process").includes('self.current_stage = name')&&old.includes('self.observed_compiler("after-native")'));
 check("producer","qualified full14 axiom maps and duplicate rejection",tokens(H,['set(result) == set(core["endpoints"])','all(set(v) <= set(s["allowed_axioms"]) for v in result.values())','printed == axiom_map("03-audit") == accepted["observed_axioms"]','require(match[1] not in result, "Duplicate A0 axiom report")']));
 check("producer","replay output and None axiom schema",tokens(H,['"replaying " + core["module"] + "\\n"','stage["observed_axioms"] == (None if kind == "replay" else printed)'])&&get(EF,"stage").includes('axioms = None'));
 check("producer","stage record identity and actual attempt joins",tokens(H,['identity(ref["record"]) == identity(g.byte_identity(original_bytes("stage-results/" + name + ".json")))','attempt["completed_stage_records"] == stages']));
 check("producer","restore exact source/audit/object without native rerun",tokens(H,['gate.objects[core["module"]] = gate.install(core["context_object"], raw[r["object_file"]])','"accepted_source_compiles": 0, "accepted_object_replays": 0, "accepted_full_audit_reruns": 0']));
 check("producer","no synthetic ledger or trace",tokens(H,['stage["canonical_replay_key"] is None and stage["ledger_written"] is False','stage["trace_synthesized"] is False','receipt["whole_genuine_ledger_unchanged"] is True']));
 const prepare=get(F,"prepare"),run=get(F,"run");
 check("current","base25 before core restore before new target",prepare.indexOf('len(self.objects) == 25')<prepare.indexOf('self.a0_validation = a0.restore(g, self)')&&prepare.indexOf('self.a0_validation = a0.restore(g, self)')<prepare.indexOf('for row in s["targets"]'));
 check("current","parent63 then initial65",tokens(prepare,['len(self.objects) == 26 and len(self.parent_snapshot) == 63','len(self.context_snapshot()) == 65 and len(self.objects) == 26']));
 check("current","three native stages only",tokens(run,['for row in self.scope["targets"]:','for kind in ("compile", "replay", "audit"):','len(self.stage_records) == 3']));
 check("current","final27/66 with unchanged full parent epoch",tokens(run,['len(self.objects) == 27 and len(final) == 66','all(self.objects[m] == old for m, old in self.parent_objects.items())','all(final[p] == old for p, old in self.parent_snapshot.items())']));
 check("current","source/full audit observations equal",tokens(run,['self.observed_compiler("before-native")','self.observed_compiler("after-native")','observations["compile"] == observations["audit"]'])&&eq(row.source_axiom_endpoints,row.endpoints));

 check("current","new1200 cap with zero prior charge",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&S.native_prior_debits.wall_seconds===0&&S.native_prior_debits.cpu_seconds===0&&tokens(get(F,"remaining"),['caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)','caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)']));
 check("current","1800/audit60/cleanup3/8GiB/j1/defaultstack",S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3&&S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.default_stack_unchanged===true);
 check("current","strict flags unchanged",E.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'));
 check("current","partial failure cannot claim acceptance",tokens(get(F,"close_receipt"),['"FAILED_NO_FULL_NEXT18_ACCEPTANCE"','"partial_object_presence_is_not_acceptance": True']));
 check("current","null gate before preparation/native",get(F,"main").indexOf("check_binding(binding, spec)")<get(F,"main").indexOf("prepared = CompactInput")&&get(F,"check_binding").includes('a0.check_parent_binding(g, binding, spec)'));
 check("current","new supplier has no native/network entry point",!/\b(subprocess|Popen|urlopen|requests\.|urllib|socket|http\.client)\b/.test(H)&&!/\bself\.stage\(/.test(H));
 check("current","new raw31 kept separate from inherited originals",H.includes('gate.evidence / "original-a0"')&&seteq(contract.current_output.raw_success_paths,raw31.map(x=>x==="a0-core14-parent-validation.json"?"next18-parent26-validation.json":x==="a0-core14-acceptance.json"?"next18-acceptance.json":x)));
 check("inactive","all current execution/carrier values NULL",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","accepted_a0_root","whole_a0_carrier_custody"].every(k=>B[k]===null));
 check("inactive","all accepted core execution/object/reviews NULL",Object.values(B.accepted_a0.execution).every(v=>v===null)&&Object.values(B.accepted_a0.carrier).every(v=>v===null)&&["object_record","root_admission_record","independent_review_record","carrier_binding_record","carrier_payload_files","carrier_binding_schema","root_input_review"].every(k=>B.accepted_a0[k]===null));
 check("inactive","scope no future acceptance invented",S.future_compact_authority===null&&S.future_current_execution===null&&S.future_accepted_a0_authority===null&&["actual_object","actual_acceptance","actual_root_admission","actual_independent_review","actual_source_commit","actual_base_commit","actual_run_id","actual_job_id","actual_attempt","actual_carrier","actual_carrier_binding"].every(k=>R[k]===null));
 check("inactive","binding exact controller/scope",eq(rec(B.controller_record),id(C))&&eq(rec(B.scope_record),id(P.scope.after_body)));
 check("inactive","no host or activation selected",CL.activation_paths.length===0&&contract.future.host===null&&contract.future.activation===null&&input.actual_parent===null&&input.actual_execution===null&&input.actual_carrier===null);
 const pool=[...D.pairs.map(p=>({body:p.after_body,record:p.after_record})),I.inverse,I.api,I.types,I.closure,input.original_input,input.author_verifier,input.author_checks,input.original_contract,input.utility],map=new Map(pool.map(x=>[id(x.body).git_blob,x.body]));
 check("publication","all20 listed bodies exact",index.publication.length===20&&index.publication.every(r=>map.has(rec(r.record).git_blob)&&eq(id(map.get(rec(r.record).git_blob)),rec(r.record))));
 check("publication","20 paths plus sole21st index",new Set(index.publication.map(r=>r.path)).size===20&&index.total_publication_files_including_index===21&&index.self_publication_path.endsWith("/Index.json"));
 check("publication","source-only contract; no full17",contract.status==="SOURCE_ONLY_INACTIVE_REQUIRES_GENUINE_CORE14"&&contract.mathematical_scope.full17_consumer_selected===false&&contract.source_checks.positive_runtime_fixtures===0);
 check("boundary","authorship and zero prohibited actions",input.authorship_disclosure.includes("did not author this next18")&&Object.values(input.excluded_operations).every(v=>v===0));
 return {schema:"p196-next18-independent-component-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE_PARENT_PENDING",checks:checks.length,groups,results:checks,selected:pins,inverse:{pairs:11,changed:4,literal:7,stages:51,positions:51},scope:{modules:1,endpoints:2,arguments:18,native_stages:3,parent_inputs:37,parent_objects:26,parent_files:63,initial_files:65,final_objects:27,final_files:66},author_reproduction:{checks:310,executions:1,exact:true},limitations:["Source/data review only; no Python AST, controller or Lean execution.","Genuine accepted A0 object, raw31, both original bindings, carrier, and complete Root/peer documents remain unbound.","Future Root/peer documents require later exact reviewed binding; no unseen document schema is invented.","Original full physical epochs remain intact; restoration compares byte identities and establishes a distinct current epoch."],actions:input.excluded_operations};
}
