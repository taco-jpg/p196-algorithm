"use strict";
function verifyA0Next18Component(input,U) {
 const checks=[];
 function check(name,value){if(!value)throw Error(name);checks.push({name,status:"PASS"});}
 function eq(a,b){return U.equalLosslessValues(a,b);}
 function record(body){return U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));}
 function pin(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob};}
 function sameRecord(body,r){return eq(pin(record(body)),pin(r));}
 function occurrences(t,x){return t.split(x).length-1;}
 function between(t,start,end){const p=t.indexOf(start),q=t.indexOf(end,p+start.length);if(p<0||q<0)throw Error("Missing section "+start);return t.slice(p,q);}
 function lexicalPython(t) {
  const stack=[];let i=0,state=null,triple=false;
  while(i<t.length) {
   const ch=t[i];
   if(state==="comment"){if(ch==="\n")state=null;i++;continue;}
   if(state) {
    if(ch==="\\"){i+=2;continue;}
    const end=triple?state.repeat(3):state;
    if(t.slice(i,i+end.length)===end){i+=end.length;state=null;triple=false;continue;}
    if(!triple && (ch==="\n"||ch==="\r"))return false;i++;continue;
   }
   if(ch==="#"){state="comment";i++;continue;}
   if(ch==="'"||ch==='"'){state=ch;triple=t.slice(i,i+3)===ch.repeat(3);i+=triple?3:1;continue;}
   if("([{".includes(ch))stack.push(ch);
   if(")]}".includes(ch)&&stack.pop()!=={")":"(","]":"[","}":"{"}[ch])return false;
   i++;
  }
  return stack.length===0&&(state===null||state==="comment")&&!t.includes("\t");
 }
 check("source-only input schema",input.schema==="p196-next18-complete-source-input-v1");
 check("no observed runtime input",input.actual_parent===null&&input.actual_execution===null&&input.actual_carrier===null);
 check("utility exact",sameRecord(input.utility.body,input.utility.record)&&input.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 for(const [name,row] of Object.entries(input.evidence))check("complete immutable evidence "+name,sameRecord(row.body,row.record));
 check("baseline component identity",input.evidence.baseline_index.record.computed_git_blob==="e5059f7b70523a85d23d9532d0a2f3509509a577");
 check("source repair peer identity",input.evidence.repair_index.record.computed_git_blob==="4b910f46dbbad1ff0c58bb67c2d43c4490e2101d");
 const repair=JSON.parse(input.evidence.repair_review.body);
 check("final repair63 reused without invocation",repair.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&repair.checks===63&&repair.native===null&&input.actions.previous_proof_suites_executed===0);
 const inverse=JSON.parse(input.inverse.body);
 check("whole inverse identity",sameRecord(input.inverse.body,input.inverse.record));
 check("eleven complete pairs",inverse.pairs.length===11&&inverse.counts.file_pairs===11);
 let positions=0,changed=0,literal=0;const files={};
 for(const p of inverse.pairs) {
  check("full before "+p.path,p.before_body===null?p.before_record===null:sameRecord(p.before_body,p.before_record));
  check("full after "+p.path,sameRecord(p.after_body,p.after_record));
  let forward=p.before_body||"";
  for(let n=0;n<p.stages.length;n++){
   const d=p.stages[n];
   check("forward span "+p.path+" "+n,Number.isInteger(d.offset_utf16)&&d.offset_utf16>=0&&forward.slice(d.offset_utf16,d.offset_utf16+d.before.length)===d.before);
   forward=forward.slice(0,d.offset_utf16)+d.after+forward.slice(d.offset_utf16+d.before.length);positions++;
  }
  check("whole forward "+p.path,forward===p.after_body);
  let reverse=p.after_body;
  for(let n=p.stages.length-1;n>=0;n--){
   const d=p.stages[n];
   check("inverse span "+p.path+" "+n,reverse.slice(d.offset_utf16,d.offset_utf16+d.after.length)===d.after);
   reverse=reverse.slice(0,d.offset_utf16)+d.before+reverse.slice(d.offset_utf16+d.after.length);
  }
  check("whole inverse "+p.path,reverse===(p.before_body||""));
  if(p.before_body===p.after_body)literal++;else changed++;
  check("unique selected path "+p.path,files[p.path]===undefined);files[p.path]=p;
 }
 check("exact four changed/seven literal pairs",changed===4&&literal===7&&inverse.counts.changed===4&&inverse.counts.literal===7);
 check("every51 stage/position",positions===51&&inverse.counts.stages===51&&inverse.counts.positions===51);
 const c=files["a0_next18.py"].after_body,old=files["a0_next18.py"].before_body;
 const s=JSON.parse(files["scope.json"].after_body),oldScope=JSON.parse(files["scope.json"].before_body);
 const b=JSON.parse(files["run-binding.inactive.json"].after_body),helper=files["helpers/accepted_a0_parent.py"].after_body;
 const core=s.accepted_a0_requirement.core,target=s.targets[0],r=s.accepted_a0_requirement;
 const source=files[target.source.path].after_body,audit=files[target.audit.path].after_body;
 check("next18 exact selected source",target.git_blob==="850f33c42c050d25f282ff83c6b0dbbfc7937da8"&&sameRecord(source,target.source));
 check("next18 exact selected audit",target.audit.git_blob==="d3535f0fae42d48fb3766eeb0a42e41065ebe034"&&sameRecord(audit,target.audit));
 check("supplied source and audit literally copied",files[target.source.path].before_body===source&&files[target.audit.path].before_body===audit);
 check("pending core14 exact producer source",core.git_blob==="a6c205af60fc347466da55164a85034f67159923"&&eq(core,oldScope.targets[0]));
 check("core14 literal source and audit copies",sameRecord(files[r.repository_files.source.path].after_body,core.source)&&sameRecord(files[r.repository_files.audit.path].after_body,core.audit));
 check("one new module and no infrastructure",s.targets.length===1&&s.infrastructure.length===0);
 check("module namespace distinction",target.module==="P196.Direct196Overflow.AZeroMinimumWidthPalindromicCore"&&source.includes("namespace Direct196Overflow.AZeroMinimumWidthPalindromicCore\n"));
 check("single actual core14 import",eq([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[core.module])&&eq(target.imports,[core.module]));
 check("two endpoints/full18 count",target.endpoints.length===2&&target.full_statements.length===2&&target.full_statements.reduce((n,x)=>n+x.explicit_arguments,0)===18);
 const prefix="Direct196Overflow.AZeroMinimumWidthPalindromicCore.";
 const localNames=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>prefix+m[1]);
 check("two exact qualified source query names",eq(localNames,target.endpoints)&&eq(target.source_axiom_endpoints,target.endpoints));
 check("two exact audit query names",eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),target.endpoints));
 check("two complete examples",occurrences(audit,"\nexample\n")===2);
 for(const [i,row] of target.full_statements.entries()){
  check("full9 header "+i,row.explicit_arguments===9&&row.argument_names.length===9&&occurrences(source,row.public_header+" := by")===1&&occurrences(audit,row.full_header+row.header_delimiter)===1);
  check("full9 exact caller "+i,row.full_call===row.endpoint+" "+row.argument_names.join(" ")&&occurrences(audit,row.full_call)===1&&row.audit_git_blob===target.audit.git_blob);
  check("header public/example equality "+i,row.public_header.replace(/^theorem \S+/,"example")===row.full_header);
 }
 check("no source/public theorem mutation",repair.source.git_blob===target.git_blob&&repair.audit.git_blob===target.audit.git_blob);
 check("exact finite resource source scope",eq(s.limits,oldScope.limits)&&s.limits.virtual_memory_bytes===8589934592&&s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.per_audit_wall_seconds===60&&s.limits.cleanup_wall_seconds===3);
 check("new group1200 and no A0 debit transfer",eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.native_prior_debits.wall_seconds===0&&s.native_prior_debits.cpu_seconds===0&&!Object.hasOwn(s,"retry_budget")&&!Object.hasOwn(s,"retry_history"));
 check("parent original336 debit/history literal",eq(r.prior_native_budget_debits,oldScope.retry_budget)&&eq(r.prior_native_history,oldScope.retry_history)&&eq(r.prior_native_budget_debits.aggregate_debit,{wall_seconds:11,cpu_seconds:11}));
 check("exact counts",eq(s.counts,{fresh_modules:1,new_full_endpoints:2,explicit_arguments:18,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_base_parent_objects:25,retained_base_parent_context_files:60,additional_accepted_objects:1,additional_accepted_context_files:3,retained_parent_objects:26,retained_parent_context_files:63,new_fixed_source_audit_files:2,initial_context_files:65,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0}));
 for(const key of ["runtime","parent_context","admitted_parent","parent_contract","compact_producer","preparation_limits","allowed_axioms","exporter_limits"])
  check("literal base/R95 contract "+key,eq(s[key],oldScope[key]));
 check("retained source/runtime base25 only",Object.keys(s.parent_context).length===60&&Object.keys(s.parent_context).filter(x=>x.endsWith(".olean")).length===25);
 check("future parent object/authority null",["actual_object","actual_acceptance","actual_root_admission","actual_independent_review","actual_source_commit","actual_base_commit","actual_run_id","actual_job_id","actual_attempt","actual_carrier","actual_carrier_binding"].every(x=>r[x]===null));
 check("future current/compact null",s.future_compact_authority===null&&s.future_current_execution===null&&s.future_accepted_a0_authority===null);
 check("inactive binding schema",b.schema==="p196-a0-next18-run-binding-v1"&&b.state==="INACTIVE_NO_GENUINE_A0_PARENT26_OR_CURRENT_EXECUTION");
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody","accepted_a0_root","whole_a0_carrier_custody"])
  check("unbound current "+key,b[key]===null);
 check("all parent execution unbound",Object.values(b.accepted_a0.execution).every(x=>x===null));
 check("all parent carrier unbound",Object.values(b.accepted_a0.carrier).every(x=>x===null));
 for(const key of ["object_record","root_admission_record","independent_review_record","carrier_binding_record","carrier_payload_files","carrier_binding_schema","root_input_review"])
  check("unbound accepted parent "+key,b.accepted_a0[key]===null);
 const expectedRaw=["a0-core14-parent-validation.json","a0-core14-acceptance.json","attempt-result.json"];
 for(const name of ["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"]){
  for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedRaw.push("stages/"+name+"/"+leaf);
  if(name.startsWith("compiler-"))expectedRaw.push(name+".json");
  else expectedRaw.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
 }
 check("exact original success31 set",r.raw_members.length===31&&new Set(r.raw_members).size===31&&eq([...r.raw_members].sort(),expectedRaw.sort()));
 const ePaths=[...r.raw_members.map(x=>"native/"+x),r.root_binding_file,r.effective_binding_file,r.object_file];
 check("exact34 future carried originals",Object.keys(b.accepted_a0.evidence_members).length===34&&eq(Object.keys(b.accepted_a0.evidence_members).sort(),ePaths.sort())&&Object.values(b.accepted_a0.evidence_members).every(x=>x.primary_member===null&&x.record===null));
 check("binding known runtime pins",sameRecord(c,b.controller_record)&&sameRecord(files["scope.json"].after_body,b.scope_record));
 check("parent required producer fixed",b.accepted_a0.controller_record.git_blob==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"&&b.accepted_a0.scope_record.git_blob==="8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94");
 for(const p of ["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"]){
  check("literal helper "+p,files[p].after_body===files[p].before_body);
  const sr=s.helpers.find(x=>x.path===p);
  check("helper pin "+p,sameRecord(files[p].after_body,sr.record));
 }
 check("new helper exact pin",sameRecord(helper,s.helpers.find(x=>x.path==="helpers/accepted_a0_parent.py").record));
 for(const [constant,path] of [["SPEC","scope.json"],["A0_PARENT_HELPER","helpers/accepted_a0_parent.py"],["ENGINE","helpers/standalone_gate.py"],["EXPORTER","helpers/export_stage_bytes.py"],["RUNTIME_HELPER","helpers/exact_r95.py"]]){
  const m=c.match(new RegExp("^"+constant+" = (.+)$","m"));
  check("load-time exact pin "+constant,!!m&&sameRecord(files[path].after_body,JSON.parse(m[1])));
 }
 check("compact local-only reader literal",between(c,"class CompactInput","class AZeroNextCore")===between(old,"class CompactInput","class AZeroCore"));
 check("base25 native validator literal",between(c,"    def validate_parent_receipt","    def prepare")===between(old,"    def validate_parent_receipt","    def prepare"));
 check("both compiler observation wrapper literal",between(c,"    def observed_compiler","    def run")===between(old,"    def observed_compiler","    def run"));
 check("checked_pin baseline alias retained",c.includes("checked_pin = valid_pin"));
 check("new own module disjoint work directory",c.includes('g.WORK_NAME = "p196-a0-next18"')&&s.work_directory==="p196-a0-next18"&&c.includes('HERE / "a0_next18.py"'));
 check("parent gate precedes preparation",c.indexOf("check_binding(binding, spec)\n    prepared")>0&&c.indexOf("a0.check_parent_binding(g, binding, spec)")<c.indexOf("class CompactInput"));
 check("parent restore before source/native",c.indexOf("self.a0_validation = a0.restore(g, self)")<c.indexOf('        for row in s["targets"]:')&&c.indexOf("self.prepare()",c.indexOf("    def run"))<c.indexOf('self.observed_compiler("before-native")'));
 check("new only triple",c.includes('for kind in ("compile", "replay", "audit"):')&&c.includes('self.stage(number, kind, row, "NEW_SOURCE")')&&c.includes("len(self.stage_records) == 3"));
 check("parent26 immutability final",c.includes("len(self.objects) == 27 and len(final) == 66")&&c.includes("all(self.objects[m] == old for m, old in self.parent_objects.items())")&&c.includes("all(final[p] == old for p, old in self.parent_snapshot.items())"));
 check("new target group budget all checks",c.includes('caps = self.scope["native_group_caps"]')&&c.includes('caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)')&&c.includes('caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)'));
 check("final budget guard before success",c.includes('        self.remaining()\n        self.status = "A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED"'));
 check("no inherited old target stage loop",!c.includes('self.scope["retry_budget"]')&&!c.includes("self.stage(number, kind, core"));
 check("new helper Python lexical closure only",lexicalPython(helper));
 check("controller Python lexical closure only",lexicalPython(c));
 const engine=files["helpers/standalone_gate.py"].after_body;
 for(const name of [...new Set([...helper.matchAll(/\bg\.([A-Za-z_]\w*)/g)].map(m=>m[1]))])
  check("helper engine symbol "+name,new RegExp("^(?:def "+name+"\\(|"+name+"\\s*=)","m").test(engine));
 for(const token of [
 'status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14"',
 'len(expected_paths) == 37',
 'carrier["files"][entry["primary_member"]]',
 'g.require_identity(record, b["carrier"]["archive_record"]',
 'gate.protected_inputs[str(archive)] = record',
 'root_binding["schema"] == "p196-compact25-a0-core14-run-binding-v1"',
 'set(root_binding) - {"input_root", "runtime_root", "whole_current_carrier_custody"}',
 'attempt["failure"] is None',
 'receipt["fresh_explicit_arguments"] == 14',
 'receipt["final_context_objects"] == 26',
 'receipt["final_context_files"] == 63',
 'receipt["whole_genuine_ledger_unchanged"] is True',
 'accepted["full_statements"] == core["full_statements"]',
 '"compiler-before-native": [lean, "--version"]',
 '"compiler-after-native": [lean, "--version"]',
 'process["raw_streams_complete"] is True',
 'start["virtual_memory_bytes"] == 8 * 1024 * 1024 * 1024',
 'start["cpu_remaining_seconds"] <= 1189',
 'observations["before-native"]["lean_identity"] == observations["after-native"]["lean_identity"]',
 'set(result) == set(core["endpoints"])',
 'printed == axiom_map("03-audit") == accepted["observed_axioms"]',
 'inputs["source"] == before[core["context_source"]]',
 'before == prior_after and after == before',
 'attempt["last_started_stage"] == "compiler-after-native"',
 'g.byte_identity(original_bytes("stage-results/" + name + ".json"))',
 'gate.install(core["context_object"], raw[r["object_file"]])',
 '"accepted_source_compiles": 0, "accepted_object_replays": 0',
 ])check("parent actual-data guard "+token,helper.includes(token));
 check("parent old caps checked against producer",old.includes('"cumulative_native_group_caps"')&&old.includes('caps["wall_seconds"]')&&old.includes('prior["wall_seconds"]'));
 check("actual last process derived from exact producer",engine.includes("self.current_stage = name")&&old.indexOf('self.observed_compiler("after-native")')<old.indexOf('self.status = "A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"'));
 check("fixed helper never runs a provider or native process",!/\b(?:subprocess|requests|urllib)\b|\.stage\(|\.process\(|\.compiler_observation\(/.test(helper));
 check("original31 bytes retained rather than rebuilt",helper.includes('raw[relative] = body')&&helper.includes('g.write_new(gate.evidence / "original-a0" / g.safe_relative(relative), body, True)'));
 check("unseen review schemas not invented",r.actual_review_schema_policy.includes("No unseen future")&&b.accepted_a0.carrier_binding_schema===null);
 const api=JSON.parse(input.api.body),closure=JSON.parse(input.closure.body);
 check("whole API/types/closure identities",[input.api,input.types,input.closure].every(x=>sameRecord(x.body,x.record)));
 check("full API literal",eq(api.full_statements,target.full_statements)&&api.arguments===18&&api.endpoints===2&&api.new_modules===1&&api.excluded_full17===true&&api.native===null);
 check("whole type artifact",target.full_statements.every(x=>input.types.body.includes(x.public_header)&&input.types.body.includes(x.full_call)));
 check("closure exact11 local files",closure.runtime_repository_files===11&&eq(closure.runtime_files.map(x=>x.path).sort(),Object.keys(files).sort()));
 check("closure exact3 source nodes/2 edges",closure.source_nodes.length===3&&closure.project_edges.length===2&&closure.source_nodes[1].object===null&&closure.source_nodes[1].native_acceptance===null);
 check("Foundation source literal accepted dependency",input.evidence.foundation.record.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&s.dependency_closure[0].object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
 check("parent input37 exact no archive duplication",closure.exact_parent_input37.length===37&&new Set(closure.exact_parent_input37).size===37&&closure.local_only_carriers.length===2);
 check("no workflow or activation emitted",closure.activation_paths.length===0&&closure.future_carrier===null);
 check("source-only no positive fixtures or execution",eq(input.actions,{python_processes:0,python_AST_runs:0,Lean_processes:0,controller_execution:0,provider_requests:0,ref_updates:0,previous_proof_suites_executed:0,actual_parent_success_fixtures:0}));
 return {schema:"p196-next18-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE_PARENT_PENDING",checks:checks.length,groups:checks,
  counts:s.counts,selected:{controller:record(c),scope:record(files["scope.json"].after_body),binding:record(files["run-binding.inactive.json"].after_body),parent_helper:record(helper),source:record(source),audit:record(audit)},
  inverse:inverse.counts,parent_actual_native_acceptance:null,next18_actual_native_acceptance:null,
  qualification:"Pure-JS complete-source/inverse/API checks only. The lexical check is not a Python AST or runtime check. No original native success fixture, controller execution, proof suite rerun, provider or ref action occurred."};
}
