function verifyOlderThirdSecondFull69Component(input,U){
 const checks=[];function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("full69 source check failed: "+id);}
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>stable(a)===stable(b);
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
 const ident=t=>{const r=U.rawIdentity(U.utf8Encode(t,U.LIMITS.logical_record_bytes));return{bytes:r.bytes,sha256:r.sha256,git_blob:r.computed_git_blob};};
 const body=key=>{if(!input.pool[key])throw Error("missing full body "+key);return input.pool[key].body;};
 const json=key=>JSON.parse(body(key));
 const row=role=>input.selected.find(x=>x.role===role),oldrow=role=>input.baseline.find(x=>x.role===role);
 check("source-only schema",input.schema==="p196-older-third-second-full69-component-complete-source-input-v1");
 check("no actual fixture",input.status==="SOURCE_ONLY_NO_ACTUAL_FIXTURE"&&input.future_actual_input===null);
 check("eight runtime files",input.selected.length===8&&input.baseline.length===8&&new Set(input.selected.map(x=>x.path)).size===8);
 check("source-only actions",Object.values(input.actions).every(x=>x===0));
 for(const [key,entry] of Object.entries(input.pool)){
  check("full body identity "+key,entry.encoding==="utf-8"&&eq(ident(entry.body),pin(entry.record))&&entry.record.git_blob===key);
 }
 for(const group of ["baseline","selected"])for(const r of input[group]){
  check(group+" file "+r.path,r.body_ref===r.record.git_blob&&eq(ident(body(r.body_ref)),pin(r.record)));
 }
 const inv=input.inverse;
 check("complete inverse eight pairs",inv.pair_count===8&&inv.pairs.length===8);
 check("complete inverse24 stages53 positions",inv.stage_count===24&&inv.position_count===53&&inv.pairs.reduce((n,p)=>n+p.stages.length,0)===24&&inv.pairs.reduce((n,p)=>n+p.stages.reduce((m,s)=>m+s.positions.length,0),0)===53);
 for(let p=0;p<inv.pairs.length;p++){
  const pair=inv.pairs[p],base=input.baseline[p],next=input.selected[p];
  check("inverse path map "+p,pair.before_path===base.path&&pair.after_path===next.path&&pair.before.body_ref===base.body_ref&&pair.after.body_ref===next.body_ref);
  let current=body(pair.before.body_ref);
  for(let j=0;j<pair.stages.length;j++){
   const s=pair.stages[j],positions=s.positions;
   check("stage before "+p+"."+j,eq(ident(current),pin(s.before_record)));
   let stop=-1;
   for(const x of positions){
    check("forward span "+p+"."+j+"."+x.offset,Number.isInteger(x.offset)&&x.offset>=stop&&current.slice(x.offset,x.offset+x.before.length)===x.before);
    stop=x.offset+x.before.length;
   }
   for(const x of [...positions].reverse())current=current.slice(0,x.offset)+x.after+current.slice(x.offset+x.before.length);
   check("stage after "+p+"."+j,eq(ident(current),pin(s.after_record)));
  }
  check("whole forward pair "+p,current===body(pair.after.body_ref));
  for(let j=pair.stages.length-1;j>=0;j--){
   const s=pair.stages[j];let delta=0;
   const positions=s.positions.map(x=>{const a={...x,after_offset:x.offset+delta};delta+=x.after.length-x.before.length;return a;});
   for(const x of [...positions].reverse()){
    check("inverse span "+p+"."+j+"."+x.after_offset,current.slice(x.after_offset,x.after_offset+x.after.length)===x.after);
    current=current.slice(0,x.after_offset)+x.before+current.slice(x.after_offset+x.after.length);
   }
   check("inverse stage "+p+"."+j,eq(ident(current),pin(s.before_record)));
  }
  check("whole reverse pair "+p,current===body(pair.before.body_ref));
  if(pair.kind==="BYTE_EXACT_COPY")check("literal helper pair "+p,pair.stages.length===0&&pair.before.body_ref===pair.after.body_ref);
 }
 const c=body(row("controller").body_ref),s=json(row("scope").body_ref),b=json(row("inactive_binding").body_ref);
 const bc=body(oldrow("controller").body_ref),bs=json(oldrow("scope").body_ref),bb=json(oldrow("inactive_binding").body_ref);
 const source=body(row("selected_source").body_ref),audit=body(row("selected_audit").body_ref),t=s.targets[0];
 const mod="P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion";
 const short=["physical_fifteen_forward_necessity","physical_second_profile_fifteen_impossible"],endpoints=short.map(x=>mod+"."+x);
 const counts={fresh_modules:1,new_full_endpoints:2,explicit_arguments:69,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:2,initial_context_files:62,final_context_objects:26,final_context_files:63,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:69,supplemental_explicit_arguments:0,full_audit_examples:2};
 check("new scope schema",s.schema==="p196-compact25-older-third-second-full69-spec-v1");
 check("exact counts",eq(s.counts,counts));
 check("one target no infrastructure",s.targets.length===1&&s.infrastructure.length===0&&t.module===mod);
 check("literal selected supplier source",row("selected_source").record.git_blob==="cc2c57961c25757cc0f0c90749165072df197a0f"&&eq(pin(t.source),pin(row("selected_source").record)));
 check("literal selected supplier audit",row("selected_audit").record.git_blob==="f24906a7a60e30bb6edf8baf0c5382e9e1cdb56f"&&eq(pin(t.audit),pin(row("selected_audit").record)));
 check("exact source audit file paths",t.source.path===row("selected_source").path&&t.audit.path===row("selected_audit").path);
 check("exact context paths",t.context_source===mod.replaceAll(".","/")+".lean"&&t.context_object===mod.replaceAll(".","/")+".olean"&&t.context_audit==="ImportedAudits/OlderThirdSecondProfileSeventhExclusion.full69.lean");
 check("fixed two file pins",eq(s.fixed_input_files,[{path:t.source.path,record:pin(t.source)},{path:t.audit.path,record:pin(t.audit)}]));
 check("only accepted Foundation import",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&eq(t.imports,["P196.Foundations.LychrelDigitSums"]));
 check("audit only exact selected import",eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[mod]));
 check("public namespace literal",source.includes("namespace "+mod+"\n")&&source.includes("\nend "+mod));
 check("exact two public declarations",eq([...source.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),short));
 check("exact endpoint arrays",eq(t.endpoints,endpoints)&&eq(t.source_axiom_endpoints,endpoints)&&eq(t.audit_axiom_endpoints,endpoints));
 check("source two print queries",eq([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),short)&&eq(t.source_print_names,short));
 check("audit two full print queries",eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints));
 check("complete axiom query status",t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED");
 check("full25 full44 metadata",t.full_statements.length===2&&eq(t.audit_example_arities,[25,44])&&t.audit_examples===2&&t.primary_explicit_arguments===69&&t.audit_explicit_arguments===69);
 check("no supplemental caller",eq(t.supplemental_statements,[])&&t.supplemental_explicit_arguments===0);
 check("two complete audit examples",([...audit.matchAll(/^example(?=\s)/gm)]).length===2);
 function binders(header,prefix){
  let at=prefix.length;const groups=[],names=[],types=[];
  while(at<header.length){
   while(at<header.length&&/\s/.test(header[at]))at++;
   if(header[at]!=="(")break;
   const start=at;let depth=0;
   do{if(header[at]==="(")depth++;if(header[at]===")")depth--;at++;}while(depth>0&&at<header.length);
   if(depth!==0)throw Error("unclosed Lean binder");
   const group=header.slice(start,at),inner=group.slice(1,-1),colon=inner.indexOf(":");
   if(colon<0)throw Error("missing binder type");
   const ns=inner.slice(0,colon).trim().split(/\s+/),type=inner.slice(colon+1).trim();
   groups.push(group);names.push(...ns);types.push(...ns.map(name=>({name,type})));
  }
  if(header[at]!==":")throw Error("missing Lean result");
  return{groups,names,types,result:header.slice(at+1).trim()};
 }
 const norm=x=>x.replace(/\s+/g,"");
 for(let i=0;i<2;i++){
  const st=t.full_statements[i],p=binders(st.public_header,"theorem "+short[i]),a=binders(st.full_header,"example");
  check("full header occurrence "+i,source.split(st.public_header+" := by").length===2&&audit.split(st.full_header+st.header_delimiter).length===2);
  check("full exact audit block "+i,audit.split(st.full_block).length===2&&audit.split(st.full_call).length===2);
  check("full arity "+i,st.endpoint===endpoints[i]&&st.explicit_arguments===[25,44][i]&&p.names.length===[25,44][i]&&a.names.length===[25,44][i]);
  check("full binder grouping "+i,eq(p.groups,st.complete_public_binders)&&eq(p.names,st.argument_names)&&eq(p.types,st.argument_types));
  for(let j=0;j<p.types.length;j++)check("complete caller type "+i+"."+j,p.types[j].name===a.types[j].name&&norm(p.types[j].type)===norm(a.types[j].type));
  check("complete return type "+i,norm(p.result)===norm(a.result)&&p.result===st.complete_public_result);
  const prefix="exact "+endpoints[i];
  check("exact argument order "+i,st.full_call.startsWith(prefix+" ")&&eq(st.full_call.slice(prefix.length).trim().split(/\s+/),p.names));
  check("exact audit identity "+i,st.audit_git_blob===row("selected_audit").record.git_blob&&st.header_delimiter===" := by\n");
 }
 const sourceReview=json(input.provenance.source_review),repro=json(input.provenance.source_review_reproduction),handoff=json(input.provenance.handoff),basePeer=json(input.provenance.base_independent_index);
 check("actual full69 supplier handoff",input.provenance.handoff==="0d5fe365d669505f7f35b88271d67946a9d5cddb"&&handoff.source.git_blob===row("selected_source").record.git_blob&&handoff.audit.git_blob===row("selected_audit").record.git_blob);
 check("source-only supplier verdict",sourceReview.status==="PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&sourceReview.checks_passed===52&&sourceReview.findings_count===12);
 check("literal reused supplier reproduction",repro.status===sourceReview.status&&repro.checks===52&&repro.findings===12&&repro.physical_source===row("selected_source").record.git_blob&&repro.native===0);
 check("selected supplier review pins",t.source_author_index===input.provenance.handoff&&t.source_cross_review===input.provenance.source_review&&t.source_review_reproduction===input.provenance.source_review_reproduction);
 check("selected source provenance records",s.source_control.independent_review_status===sourceReview.status&&s.source_control.independent_review.git_blob===input.provenance.source_review&&s.source_control.source_handoff.git_blob===input.provenance.handoff&&s.source_control.independent_reproduction.git_blob===input.provenance.source_review_reproduction);
 check("old mathematical suites not rerun",s.source_control.source_suites_rerun===0&&s.source_control.prior_review_reproductions_rerun===0);
 check("literal proofs no actual24 target",s.source_control.source_bytes_changed===false&&s.source_control.audit_bytes_changed===false&&s.source_control.actual24_adapter_included===false&&t.source_native_acceptance===null);
 check("reviewed full24 baseline only",input.provenance.base_index==="1a467fbab45568699b9cb5a891053d7c162a3df0"&&input.provenance.base_independent_index==="baadbfac20d5fee4c01146e9d04d55817c8eeb06"&&basePeer.check_count===180);
 for(const key of ["repository","branch","infrastructure","runtime","limits","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context","dependency_closure","compact_producer","preparation_limits","helpers","native_group_caps","prior_native_costs","no_new_object_from_interoperability_required","whole_genuine_ledger_preserved","provider_requests_by_component","accepted_prefix_native_runs"]){
  check("unchanged baseline boundary "+key,eq(s[key],bs[key]));
 }
 check("Foundation exact source object authority",s.dependency_closure.length===1&&s.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums"&&s.dependency_closure[0].source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&s.dependency_closure[0].object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
 check("parent25 complete60",Object.keys(s.parent_context).length===60&&Object.keys(s.parent_context).filter(k=>k.endsWith(".olean")).length===25);
 check("new module absent from parent",!Object.hasOwn(s.parent_context,t.context_object)&&!s.parent_contract.modules.includes(t.module));
 check("whole group1200 nominal1800",eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800);
 check("one CPU8GiB default stack",s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.virtual_memory_bytes===8589934592&&s.limits.default_stack_unchanged===true);
 check("zero previous native costs",eq(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&t.prior_native_attempts===0);
 check("future scope authorities NULL",s.future_compact_authority===null&&s.future_current_execution===null);
 check("exact selected scope controller pin",eq(JSON.parse(c.match(/^SPEC = (.+)$/m)[1]),pin(row("scope").record)));
 check("exact inactive controller scope pins",eq(b.controller_record,pin(row("controller").record))&&eq(b.scope_record,pin(row("scope").record)));
 check("inactive schema state mode",b.schema==="p196-compact25-older-third-second-full69-run-binding-v1"&&b.state==="INACTIVE_SOURCE_ONLY_OLDER_THIRD_SECOND_FULL69_FUTURE_COMPACT25_UNBOUND"&&b.supplier_mode==="RESTORE_ACCEPTED25_BUILD_OLDER_THIRD_SECOND_FULL69");
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])check("unbound current field "+key,b[key]===null);
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"])check("unbound compact field "+key,b.compact_parent[key]===null);
 check("literal historical parent binding",eq(b.parent,bb.parent)&&eq(b.parent,s.admitted_parent)&&eq(b.compact_parent,bb.compact_parent));
 function block(text,start,end){const a=text.indexOf(start),z=text.indexOf(end,a+start.length);if(a<0||z<0)throw Error("missing block");return text.slice(a,z);}
 check("compact input reader unchanged",block(c,"class CompactInput:","\n\nclass ")===block(bc,"class CompactInput:","\n\nclass "));
 check("parent receipt validator unchanged",block(c,"    def validate_parent_receipt(","    def prepare(")===block(bc,"    def validate_parent_receipt(","    def prepare("));
 check("exact local helper authentication unchanged",block(c,"def local_module(","g = local_module(")===block(bc,"def local_module(","g = local_module("));
 check("compiler observation path unchanged",block(c,"    def observed_compiler(","    def run(")===block(bc,"    def observed_compiler(","    def run("));
 check("raw export guard unchanged",block(c,"    def export(","    def validate_parent_receipt(")===block(bc,"    def export(","    def validate_parent_receipt("));
 check("current guard before materialization",c.indexOf("    check_binding(binding, spec)")<c.indexOf("        prepared = CompactInput(spec, binding)"));
 const patterns=[
 'and binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_OLDER_THIRD_SECOND_FULL69"',
 '== [[25, 44]]','== [2], "Changed two full25/full44 examples"',
 'and len(r["source_print_names"]) == len(r["endpoints"]) == 2',
 'require(spec["counts"] == '+JSON.stringify(counts),
 'for kind in ("compile", "replay", "audit"):',
 'observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")',
 'require(observations["compile"] == observations["audit"]',
 'self.observed_compiler("before-native")','self.observed_compiler("after-native")',
 'require(len(self.objects) == 25 and len(self.context_fixed) == 35',
 'require(len(self.parent_snapshot) == 60',
 'require(len(self.context_snapshot()) == 62',
 'require(len(self.accepted) == 1 and len(self.objects) == 26 and len(final) == 63',
 'and len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records)',
 'require(all(self.objects[m] == old for m, old in self.parent_objects.items())',
 'and all(final[p] == old for p, old in self.parent_snapshot.items())',
 'require(not self.export_errors and not self.raw_exporter.missing_members',
 'self.status = "OLDER_THIRD_SECOND_ONE_MODULE_TWO_FULL_ENDPOINTS69_ACCEPTED"',
 '"fresh_module_count": 1, "fresh_full_endpoint_count": 2',
 '"fresh_explicit_arguments": 69, "fresh_primary_explicit_arguments": 69',
 '"fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 2',
 'wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))',
 'cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))',
 'self.export("required", "older-third-second-full69-parent-validation.json")',
 'self.export("required", "older-third-second-full69-acceptance.json")',
 'self.export("required", "attempt-result.json")',
 '"partial_object_presence_is_not_acceptance": True',
 '"retained_prefix_native_runs": 0, "provider_requests_by_component": 0'
 ];
 for(let i=0;i<patterns.length;i++)check("runtime required boundary "+i,c.includes(patterns[i]));
 check("no old selected-scope identifiers",!/third.sixth|THIRD_SIXTH|full24|Full24|ENDPOINT24/.test(c));
 check("no component network or native bypass",!/\b(?:requests|urllib|httpx|socket|subprocess)\b/.test(c)&&!/\bnative_decide\b/.test(c));
 const expectedHelpers=["c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","690777b2d99c3ea6284581dbe5f4f1c423d58e91","9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"];
 check("literal helpers exact",eq(s.helpers.map(x=>x.record.git_blob),expectedHelpers)&&eq(input.selected.filter(x=>x.role==="literal_helper").map(x=>x.record.git_blob),expectedHelpers));
 const engine=body(expectedHelpers[0]);
 check("strict source and audit axiom parser retained",engine.includes('require(set(values) == set(expected), "Incomplete or unexpected printed axioms")')&&engine.includes('require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")'));
 check("standard permitted axioms only",eq([...s.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"].sort()));
 check("native warning rejection retained",engine.includes('declaration uses')&&engine.includes('sorry')&&engine.includes('warning'));
 check("source-level options remain literal",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000"));
 return {schema:"p196-older-third-second-full69-author-source-checks-v1",status:"PASS_INACTIVE_FULL69_COMPONENT_SOURCE",check_count:checks.length,failed_checks:0,checks,selected:{controller:pin(row("controller").record),scope:pin(row("scope").record),inactive:pin(row("inactive_binding").record),source:pin(row("selected_source").record),audit:pin(row("selected_audit").record)},scope:{modules:1,endpoints:2,full_arguments:[25,44],total_arguments:69,stages:3,parent_objects:25,parent_files:60,initial_files:62,final_objects:26,final_files:63},inverse:{pairs:8,stages:24,positions:53},disclosure:"This is source author validation. It reuses the reviewed full24 transport/runtime baseline and existing full69 source review without re-executing their suites. No Python, AST, Lean, kernel replay, original provider acquisition, current fixture, or native acceptance.",current_execution:null,current_native_acceptance:null,actions:input.actions};
}
