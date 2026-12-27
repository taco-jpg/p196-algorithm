function checkActual196LastOneSource(I,U){
const checks=[];const ok=(value,label)=>{if(!value)throw Error("Actual196 last1 source: "+label);checks.push(label);};
const same=(a,b,label)=>ok(U.equalLosslessValues(a,b),label);
const pin=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const hash=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const native=r=>({bytes:r.bytes??r.size,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
const project=m=>Object.fromEntries(Object.entries(m).map(([key,r])=>[key,native(r)]));
ok(I.schema==="p196-actual196-last1-after395-source-input-v1","Exact complete source-input schema");
U.assertIdentity(hash(I.inverse.body),pin(I.inverse.record),"Whole positioned inverse");
const inverse=JSON.parse(I.inverse.body),pool={...inverse.pool,...I.support_pool};
for(const [git,w]of Object.entries(pool)){U.assertIdentity(hash(w.body),pin(w.record),"Whole source body "+git);ok(hash(w.body).computed_git_blob===git,"Pooled Git key "+git);}
function read(role){const r=I.roles[role];ok(!!r,"Declared source role "+role);const w=pool[pin(r).computed_git_blob];ok(w&&typeof w.body==="string","Complete source role "+role);U.assertIdentity(hash(w.body),pin(r),"Source role "+role);return w;}
const C=read("controller").body,S=JSON.parse(read("scope").body),B=JSON.parse(read("inactive").body),H=read("parent_helper").body,E=read("engine").body,X=read("exporter").body;
const A=JSON.parse(read("api").body),O=JSON.parse(read("output_contract").body),T=JSON.parse(read("handoff").body),R=JSON.parse(read("source_repair").body),RP=JSON.parse(read("source_repair_peer").body);
const D=read("donor_controller").body,DS=JSON.parse(read("donor_scope").body),DB=JSON.parse(read("donor_inactive").body),DH=read("donor_parent_helper").body;
const F=read("source").body,FA=read("audit").body,RA=JSON.parse(read("root_adoption").body),RR=JSON.parse(read("root_prefix").body),PR=JSON.parse(read("independent_prefix").body);
const STW=read("original_stage03"),ST=U.parseLosslessJSON(STW.body).value,OI=JSON.parse(read("outer_interface").body);
function body(record){const w=pool[pin(record).computed_git_blob];ok(!!w,"Inverse whole body available");return w.body;}
let stages=0,positions=0;
for(const p of inverse.pairs){
 let current=p.before?body(p.before):"";
 const original=current;
 for(const s of p.stages){
  same(hash(current),pin(s.before),"Complete inverse stage before "+p.role+"/"+stages);
  let next=current;
  for(const e of [...s.edits].sort((a,b)=>b.before_offset-a.before_offset)){
   ok(next.slice(e.before_offset,e.before_offset+e.removed.length)===e.removed,"Exact removed source span "+p.role+"/"+positions);
   next=next.slice(0,e.before_offset)+e.inserted+next.slice(e.before_offset+e.removed.length);positions++;
  }
  ok(next===body(s.after),"Whole after body reconstructed "+p.role+"/"+stages);
  let back=next;
  for(const e of [...s.edits].sort((a,b)=>b.after_offset-a.after_offset)){
   ok(back.slice(e.after_offset,e.after_offset+e.inserted.length)===e.inserted,"Exact inverse inserted source span "+p.role);
   back=back.slice(0,e.after_offset)+e.removed+back.slice(e.after_offset+e.inserted.length);
  }
  ok(back===current,"Whole source inverse reconstruction "+p.role+"/"+stages);
  current=next;stages++;
 }
 ok(current===(p.after?body(p.after):""),"Pair selected whole final body "+p.role);
 if(!p.stages.length)ok(current===original,"Literal unchanged body "+p.role);
}
same(inverse.counts,{pairs:15,stages:16,positions:113,complete_pool_bodies:25},"Complete declared inverse scope");
ok(inverse.pairs.length===15&&stages===16&&positions===113,"Full inverse totals reproduced");
const expectedRuntime=new Map(inverse.pairs.filter(p=>p.after&&p.after_path&&!["api","output_contract"].includes(p.role)).map(p=>[p.after_path,pin(p.after)]));
ok(I.runtime_files.length===11&&expectedRuntime.size===11,"Exactly eleven runtime source files");
for(const row of I.runtime_files)same(pin(row.record),expectedRuntime.get(row.path),"Exact supplied runtime source "+row.path);
const specConst=JSON.parse(C.match(/^SPEC = (\{.*\})$/m)[1]);
same(pin(specConst),pin(I.roles.scope),"Controller authenticates selected scope");
same(pin(B.controller_record),pin(I.roles.controller),"Inactive controller pin");
same(pin(B.scope_record),pin(I.roles.scope),"Inactive scope pin");
same(JSON.parse(C.match(/^COUNTS = (\{.*\})$/m)[1]),S.counts,"Controller literal counts equal selected scope");
same(S.targets,T.targets,"Complete Root handoff target metadata remains literal");
ok(F===T.source.body&&FA===T.audit.body&&F===R.after.body,"Original repaired source and audit full bytes");
same(pin(R.after.record),pin(I.roles.source),"Selected source equals complete Root repair");
same(pin(RP.selected.wrapper),pin(I.roles.source),"Selected source equals narrow peer selection");
same(pin(RP.selected.audit),pin(I.roles.audit),"Selected audit equals narrow peer selection");
same(pin(T.accepted395_authority.record),pin(I.roles.root_adoption),"Handoff exact final395 adoption");
same(pin(T.original_stage03.record),pin(I.roles.original_stage03),"Handoff exact original03 raw bytes");
ok(T.accepted395_authority.body===read("root_adoption").body&&T.original_stage03.body===STW.body,"Complete embedded historical bodies are unchanged");
ok(R.public_statement_changed===false&&R.imports_changed===false&&R.options_changed===false&&R.full_audit_changed===false&&R.native_compiles===0,"Existing source-only proof repair reused without new theorem work");

const counts={fresh_modules:1,new_full_endpoints:1,explicit_arguments:5,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:3,retained_parent_context_files:8,new_fixed_source_audit_files:2,initial_context_objects:3,initial_context_files:10,final_context_objects:4,final_context_files:11,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:5,supplemental_explicit_arguments:0,full_audit_examples:1};
same(S.counts,counts,"Exact one-module full5 three-stage count boundary");
same(A.counts,counts,"API exact native count boundary");
same(O.counts,counts,"Output contract exact native count boundary");
same(S.runtime,DS.runtime,"Literal R95 descriptor and all4672 runtime pins preserved");
same(S.limits,DS.limits,"Original finite1800/8GiB/oneCPU limits preserved");
same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative ancestry native caps remain1200");
same(S.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Exact ancestry prior charge");
for(const k of ["retry_history","retry_history385","retry_history391"])same(S[k],DS[k],"Historical "+k+" preserved literally");
same(S.foundation,DS.foundation,"Foundation source/object pair literal");
same(S.foundation_context,DS.foundation_context,"Foundation two-file identity context literal");
same(S.foundation_authority,DS.foundation_authority,"Historical Foundation admission metadata literal");
same(S.allowed_axioms,DS.allowed_axioms,"Allowed standard axioms unchanged");
const limits={...DS.exporter_limits,raw_export_max_files:31};same(S.exporter_limits,limits,"Only bounded native member count49 to31 changes");
same(pin(S.helpers[0].record),pin(I.roles.engine),"Exact inherited engine");
same(pin(S.helpers[1].record),pin(I.roles.exporter),"Exact inherited raw exporter");
same(pin(S.helpers[2].record),pin(I.roles.parent_helper),"Exact new accepted395 helper");
ok(S.helpers[2].path==="helpers/accepted395_parent.py"&&C.includes('"helpers/accepted395_parent.py"'),"New helper path and loader agree");
same(pin(JSON.parse(C.match(/^p395 = local_module\([^,]+, [^,]+, (\{.*\})\)$/m)[1])),pin(I.roles.parent_helper),"Loader exact helper byte identity");
same(S.fixed_input_files,[T.targets[0].source,T.targets[0].audit],"Only the selected source/audit are fixed target texts");
same(S.direct_input_paths,OI.direct_input_paths,"Exact outer/native thirteen-file agreement");
same(S.host_input_validation_contract.required_fields,OI.host_input_validation.required_fields,"Exact37-field reader/writer agreement");
ok(S.host_input_validation_contract.schema===OI.host_input_validation.schema&&S.host_input_validation_contract.status===OI.host_input_validation.status,"Literal current validation schema/status agreement");
same(A.binding,OI.binding,"API literal24 binding fields/state/mode");
same(Object.keys(B).sort(),OI.binding.keys.slice().sort(),"Inactive binding exact24-field set");
const nulls=Object.keys(B).filter(k=>B[k]===null);
same(nulls,Object.keys(DB).filter(k=>DB[k]===null),"All fourteen current execution/materialization inputs remain NULL");
ok(nulls.length===14&&B.current_native_prior_attempts===4&&B.provider_requests_by_component===0&&B.accepted_dependency_native_runs===0,"Inactive current boundary and prior attempts");
same(pin(B.root_parent_admission_record),pin(I.roles.root_adoption),"Current binding fixed final395 adoption");
same(pin(B.independent_parent_review_record),pin(I.roles.independent_prefix),"Current binding fixed395 peer");
same(S.source_control.selected_source_native_attempts,[0],"Selected repaired4dc4 exact bytes remain uncompiled");
same(S.source_control.logical_module_prior_attempts,[1],"Logical actual196 failed once under old3f403");
ok(S.targets[0].prior_native_attempts===0&&S.targets[0].selected_source_native_attempts===0&&S.targets[0].source_native_acceptance===null,"Literal handoff selected-source attempt fields retained");
ok(S.full28_native_costs_included===false&&T.full28_native_costs_included===false&&A.full28_native_costs_included===false,"No full28 cost or dependency is inherited");
ok(S.infrastructure.length===0&&S.dependency_closure.old_native_stages===0&&S.dependency_closure.retained_prefix_native_runs===0,"No infrastructure or accepted native rerun");
same(S.dependency_closure.only_new_targets,[T.module],"Only repaired actual196 is a fresh target");
same(S.dependency_closure.retained_modules,Object.keys(T.accepted_context).filter(k=>k.endsWith(".olean")).map(k=>k.slice(0,-6).replaceAll("/",".")),"Exactly three retained accepted project modules");
same(S.dependency_closure.initial_context_paths,[...Object.keys(T.accepted_context),T.targets[0].context_source,T.targets[0].context_audit],"Exact3-object ten-file initial project context");
same(S.dependency_closure.final_object_paths,[...Object.keys(T.accepted_context).filter(k=>k.endsWith(".olean")),T.targets[0].context_object],"Exact four final objects");
const row=S.targets[0],stmt=row.full_statements[0];
ok(row.module===T.module&&row.full_statements.length===1&&stmt.explicit_arguments===5,"One whole full5 public endpoint");
same(stmt.argument_names,["t","d","L","hc","hL"],"All five original argument names");
same(stmt.arguments,[{name:"t",type:"Nat"},{name:"d",type:"Nat → Nat"},{name:"L",type:"Nat"},{name:"hc",type:"Canonical (orbit 196 t) d L"},{name:"hL",type:"9 ≤ L"}],"All five original binder types");
ok(F.split(stmt.public_header+" := by").length===2&&FA.split(stmt.full_block).length===2&&FA.split(stmt.full_call).length===2,"Exact unchanged full public statement and imported caller");
same([...F.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),row.imports,"Exact source import closure");
same([...FA.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[row.module],"Exact imported audit dependency");
same([...F.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.source_print_names,"Exact source axiom query token");
same([...FA.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.audit_axiom_endpoints,"Exact audit axiom query token");
ok(!/\b(?:sorry|admit)\b/.test(F+"\n"+FA)&&!/^\s*(?:axiom|unsafe)\b/m.test(F+"\n"+FA),"No proof escape in the exact selected source or audit");
same(row.source_axiom_endpoints,row.endpoints,"All public source endpoints queried");
same(row.audit_axiom_endpoints,row.endpoints,"All public audit endpoints queried");
same(row.supplemental_statements,[],"No supplemental or mixed wrapper target");

const P=S.parent395;
ok(P.state==="ROOT_AND_PEER_ADMITTED_ACCEPTED395_THREE_OBJECTS_EIGHT_FILES","Exact operative historical-parent state");
ok(RA.schema==="p196-root179-actual395-final-root-adoption-v1"&&RA.status==="ROOT_AND_PEER_ADMITTED_GENERIC_TRIPLE_ONLY","Final395 adoption schema/status");
ok(RR.schema==="p196-root179-actual395-partial-native-admission-v1"&&RR.status==="ROOT_ADMITTED_GENERIC_THREE_ENDPOINTS_ONLY_INDEPENDENT_ACTUAL_PENDING","Original Root-prefix pending label is preserved historically");
ok(PR.schema==="p196-zero-gap-independent-actual395-completed-generic-prefix-review-v1"&&PR.status==="PASS_INDEPENDENT_ACTUAL395_ONE_GENERIC_MODULE_THREE_FULL_ENDPOINTS_ONLY","Exact independent395 prefix status");
same(pin(RA.root_partial_admission),pin(I.roles.root_prefix),"Final adoption joins exact Root prefix");
same(pin(RA.independent_review),pin(I.roles.independent_prefix),"Final adoption joins exact independent prefix");
same(pin(PR.root_partial_record),pin(I.roles.root_prefix),"Independent report joins same Root prefix");
for(const [name,value]of [["adoption",RA],["root",RR],["peer",PR]]){
 same(value.execution,P.execution,"Exact395 execution "+name);
 same(project(value.accepted_context),project(P.accepted_context),"Exact accepted395 eight-file identity projection "+name);
 ok(value.accepted_context_files===8&&value.accepted_context_objects===3,"Only3/8 admitted "+name);
 same(value.cumulative_conservative_debit,S.prior_native_costs,"Cumulative ancestry debit "+name);
 same(value.full_endpoints,P.accepted_generic_endpoints,"Whole admitted generic endpoint list "+name);
 same(value.full_statements,P.accepted_generic_statements,"Whole admitted generic statements "+name);
 ok(value.full_endpoint_count===3&&value.explicit_argument_count===10,"Historical generic3/full10 scope "+name);
}
same(project(P.accepted_context),project(T.accepted_context),"Handoff and native context selection identical");
ok(Object.keys(P.accepted_context).length===8&&Object.keys(P.accepted_context).filter(k=>k.endsWith(".olean")).length===3,"Exactly three accepted objects/eight files");
same(pin(P.root_adoption_record),pin(I.roles.root_adoption),"Pinned final adoption in scope");
same(pin(P.root_prefix_record),pin(I.roles.root_prefix),"Pinned Root prefix in scope");
same(pin(P.independent_review_record),pin(I.roles.independent_prefix),"Pinned independent prefix in scope");
same(pin(P.original_stage03_record),pin(I.roles.original_stage03),"Pinned genuine stage03 in scope");
same(pin(RA.original_stage03_record),pin(I.roles.original_stage03),"Adoption original03 join");
same(pin(PR.original_stage03_record),pin(I.roles.original_stage03),"Peer original03 join");
same(pin(RR.original_stage03_original.record),pin(I.roles.original_stage03),"Root original03 join");
ok(RR.original_stage03_original.body===STW.body,"Whole original03 body is preserved without serialization");
ok(ST.schema==="p196-original18-native-stage-v1"&&ST.status==="PASS"&&ST.kind==="audit"&&ST.module===P.accepted_generic_module,"Original03 is the genuine completed generic audit");
same(ST.context_before,ST.context_after,"Original full ten-file audit epoch unchanged");
same(ST.context_after,RR.original_stage03_context,"Lossless raw epoch equals Root-authored integer tokens");
same(ST.context_after,PR.original_completed_context,"Lossless raw epoch equals independent-authored integer tokens");
ok(Object.keys(ST.context_after).length===10,"Complete original ten-file context retained");
const excluded=Object.keys(ST.context_after).filter(k=>!(k in P.accepted_context)).sort();
same(excluded,P.excluded_uncompiled_context_paths.slice().sort(),"Only failed wrapper source and its audit excluded from accepted8");
same(project(Object.fromEntries(Object.keys(P.accepted_context).map(k=>[k,ST.context_after[k]]))),project(P.accepted_context),"Original10 to accepted8 preserves every byte identity");
ok(!(row.context_object in ST.context_after),"No failed wrapper object in the original accepted epoch");
same(pin(ST.context_after[row.context_source]),pin(P.failed_wrapper_source),"Excluded original3f403 source stays historical");
same(pin(ST.context_after[row.context_audit]),pin(row.audit),"Excluded audit remains exact7bce for new selection");
same(pin(P.failed_wrapper_source),pin(R.before.record),"Complete repair before-source joins actual395 failure");
same(pin(RA.wrapper_repair_source),pin(row.source),"Final Root adoption names repaired4dc4 source only");
same(ST.observed_axioms,PR.observed_axioms,"Original full generic audit axioms match admitted peer");
ok(ST.process.status==="PASS"&&ST.process.returncode===0&&ST.process.failure===null&&ST.process.timed_out===false&&ST.process.warning_seen===false,"Original03 strict process PASS");
ok(PR.failed_object_admitted===false&&PR.failed_stage_embedded_process===null&&PR.failed_stage_context_after===null&&RA.failed_wrapper_new_credit===0&&RA.wrapper_repair_compiled===false,"Original failed wrapper receives no source/object admission");
ok(RR.full_component_admission===false&&PR.full_component_admission===false&&RA.full_batch_admission===false,"Historical partial batch never becomes full batch success");
same(P.historical_primary_artifact,RA.current_primary_artifact,"Historical395 archive identity is provenance only");
same(P.historical_primary_artifact,RR.current_primary_artifact,"Root historical archive join");
same(P.historical_primary_artifact,PR.current_primary_artifact,"Peer historical archive join");
same(pin(P.historical_primary_binding_record),pin(RA.current_primary_binding),"Historical395 binding join");
ok(P.future_physical_carrier_equality_to_historical395===false,"Future physical carrier is explicitly independent of395 archive");
const hist=S.retry_history395;
same(hist.measured_cost_lexemes,RR.current_measured_cost_lexemes,"Exact original395 measured decimal lexemes");
same(hist.measured_cost_lexemes,PR.current_measured_cost_lexemes,"Independent measured lexemes");
same(hist.measured_cost_lexemes,RA.measured_current_costs,"Final adoption measured lexemes");
function ceilDecimal(text){ok(/^(0|[1-9][0-9]*)(?:\.[0-9]+)?$/.test(text),"Canonical nonnegative original decimal");const [whole,fraction=""]=text.split(".");return Number(BigInt(whole)+(/[1-9]/.test(fraction)?1n:0n));}
ok(ceilDecimal(hist.measured_cost_lexemes.wall_seconds)===30&&ceilDecimal(hist.measured_cost_lexemes.measured_child_cpu_seconds)===5,"Exact positive decimal ceilings30/5");
same(hist.previous_charge,{attempts:3,wall_seconds:201,cpu_seconds:152},"Prior ancestry charge3/201/152 unchanged");
same(hist.current_charge,{attempts:1,wall_seconds:30,cpu_seconds:5},"Current395 conservative charge1/30/5");
same(hist.cumulative_charge,{attempts:hist.previous_charge.attempts+1,wall_seconds:hist.previous_charge.wall_seconds+30,cpu_seconds:hist.previous_charge.cpu_seconds+5},"Additive cumulative4/231/157");
same(hist.cumulative_charge,S.prior_native_costs,"Only cumulative ancestry charge feeds remaining()");
same(hist.remaining_budget,{wall_seconds:1200-231,cpu_seconds:1200-157},"Exact remaining ancestry allowance969/1043");
ok(hist.charged_integers_are_measurements===false&&RR.charged_integers_are_measurements===false&&PR.charged_integers_are_measurements===false,"Charged ceilings are never called measured CPU/wall");

function section(source,start,next){const p=source.indexOf(start);ok(p>=0,"Complete source section "+start);const q=next?source.indexOf(next,p+start.length):source.length;ok(q>p,"Closed source section "+start);return source.slice(p,q);}
same(section(C,"    def remaining(self):","    def export("),section(D,"    def remaining(self):","    def export("),"Literal inherited cumulative remaining() implementation");
same(section(C,"    def measured_costs(self):","    def prepare("),section(D,"    def measured_costs(self):","    def prepare("),"Literal measured child CPU/wall receipt method");
same(section(C,"    def observed_compiler(self, phase):","    def run("),section(D,"    def observed_compiler(self, phase):","    def run("),"Both compiler observation/export implementation unchanged");
const loadSpec=section(C,"def load_spec():","def check_binding("),binding=section(C,"def check_binding(","class Actual196LastOne"),prepare=section(C,"    def prepare(self):","    def observed_compiler("),run=section(C,"    def run(self):","    def close_receipt("),close=section(C,"    def close_receipt(self, failure):","def main():");
ok(loadSpec.match(/spec\["schema"\] == "([^"]+)"/)[1]===S.schema,"Real load_spec schema predicate applies");
ok(loadSpec.match(/spec\["status"\] == "([^"]+)"/)[1]===S.status,"Real load_spec source state predicate applies");
ok(binding.match(/binding\["schema"\] == "([^"]+)"/)[1]===A.binding.schema,"Real binding schema agrees with API");
ok(binding.match(/binding\["state"\] == "([^"]+)"/)[1]===A.binding.state,"Real active binding state agrees with API");
ok(binding.match(/binding\["supplier_mode"\] == "([^"]+)"/)[1]===A.binding.supplier_mode,"Real binding mode agrees with API");
ok(B.state!==A.binding.state&&B.state==="INACTIVE_SOURCE_ONLY_ACCEPTED395_BOUND_NO_CURRENT_EXECUTION","Published binding cannot activate");
same(JSON.parse(C.match(/^BINDING_KEYS = (\[.*\])$/m)[1]),A.binding.keys,"Actual current-binding key allowlist is exact24");
ok(binding.includes('binding["current_native_prior_attempts"] == 4')&&binding.includes('spec["parent395"]["root_adoption_record"]')&&binding.includes('spec["parent395"]["independent_review_record"]'),"Binding uses genuine adoption/peer and cumulative attempt4");
ok(!binding.includes('["archive"]')&&!binding.includes("historical_primary_artifact")&&!binding.includes("parent391"),"No inherited equality to a historical physical archive");
ok(prepare.includes('self.carrier_path = g.regular_path')&&prepare.includes('g.require_identity(self.carrier_record, b["current_carrier_record"]')&&E.includes('if self.carrier_path is not None:'),"Whole new physical carrier has regular-file identity and inherited protection");
ok(prepare.includes('g.runtime_inventory(s, self.runtime)')&&E.includes('require(now == self.runtime_records, "Runtime inventory or epoch changed")'),"Exact independent runtime inventory and epoch protection retained");
ok(prepare.includes('parent_receipt = p395.authenticate_parent395(self, g)')&&prepare.includes('len(initial) == 10 and len(self.objects) == 3'),"Real preparation selects3/8 then installs only two texts");
ok(prepare.includes('handoff["targets"] == s["targets"]')&&prepare.includes('source_text == handoff["source"]["body"] == repair["after"]["body"]')&&prepare.includes('audit_text == handoff["audit"]["body"]'),"Runtime compares complete literal handoff/source/audit bodies");
ok(prepare.includes('source_peer["status"] == "PASS_SOURCE_ONLY_139"')&&prepare.includes('repair["native_compiles"] == 0'),"Runtime retains narrow source-only repair qualification");
ok(run.includes('for row in self.scope["targets"]:')&&run.includes('for kind in ("compile", "replay", "audit"):')&&run.includes('self.stage(number, kind, row, "NEW_SOURCE")'),"Exactly one selected sequential fresh compile/replay/audit triple");
ok(run.includes('self.observed_compiler("before-native")')&&run.includes('self.observed_compiler("after-native")'),"Both current compiler observations remain mandatory");
ok(run.includes('observations["compile"] == observations["audit"]'),"New source and full imported audit axiom equality retained");
ok(run.includes('len(self.accepted) == 1 and len(self.objects) == 4 and len(final) == 11')&&run.includes('len(self.stage_records) == 3'),"Success exact1 fresh module/3 stages/final4/11");
ok(run.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&run.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'),"Every accepted object and eight-file epoch preserved unchanged");
ok(run.includes('"fresh_explicit_arguments": 5')&&run.includes('"fresh_source_compilations": 1')&&run.includes('"retained_parent_context_files": 8'),"Fresh full5 receipt scope matches fixed source");
ok(run.includes('"original395_stage03_context": self.original_parent_context')&&run.includes('"accepted395_authority": self.scope["parent395"]'),"Receipt preserves genuine ten-file original and exact accepted395 authority");
for(const key of ["prior_native_history","current_retry_native_history","continuation391_native_history","continuation395_native_history","logical_module_prior_attempts","selected_source_native_attempts","full28_native_costs_included"]){ok(run.includes('"'+key+'"')&&close.includes('"'+key+'"'),"Success and failure preserve "+key);}
ok(close.includes('"partial_object_presence_is_not_acceptance": True')&&close.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None'),"Present or partially completed output never grants automatic admission");
ok(close.includes('"FAILED_NO_ACTUAL196_LAST1_ACCEPTANCE"')&&close.includes('len(self.raw_exporter.completed) == 31'),"Exact failure state and successful31 raw-export guard");
ok(!C.includes('self.scope["parent391"]')&&!C.includes("Actual196AncestryRemainingTwo")&&!C.includes("critical-ancestry3-remaining2-acceptance.json"),"No executable donor target/parent/acceptance aliases remain");

function fieldKeys(source,name,value){const expression=new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]","g");const keys=[...new Set([...source.matchAll(expression)].map(m=>m[1]))];for(const key of keys)ok(Object.prototype.hasOwnProperty.call(value,key),"Literal "+name+" field exists: "+key);}
for(const [name,value]of [["adoption",RA],["root",RR],["peer",PR],["p",P],["s",S],["b",B],["stage",ST],["process",ST.process]])fieldKeys(H,name,value);
for(const [name,value]of [["handoff",T],["repair",R],["source_peer",RP],["spec",S]])fieldKeys(C,name,value);
const validationAccess=new Set([...H.matchAll(/validation\["([^"]+)"\]/g)].map(m=>m[1]));
for(const key of ["primary_binding_record","parent_custody_validation_record","runtime_materialization_record"])validationAccess.add(key);
same([...validationAccess].sort(),S.host_input_validation_contract.required_fields.slice().sort(),"Every37 current receipt field matches the literal reader access");
ok(H.includes('validation["accepted395_execution"] == p["execution"]')&&H.includes('physical_parent = validation["parent_execution"]'),"Physical parent and fixed395 mathematical parent are separate roles");
ok(H.includes('identity(validation["current_carrier_record"]) == identity(b["current_carrier_record"])'),"Current receipt joins the new physical carrier identity");
ok(!H.includes('validation["current_carrier_record"]) == identity(p["historical')&&!H.includes('b["current_carrier_record"]) == identity(p["historical'),"No hidden historical-carrier equality");
ok(H.includes('authored_numbers(root["original_stage03_context"]) == full_epoch')&&H.includes('authored_numbers(peer["original_completed_context"]) == full_epoch'),"Authored integer tags normalize only pinned historical reports");
ok(H.includes('stage = g.load_json(stage_raw')&&!H.includes('authored_numbers(stage)'),"Genuine native original JSON retains native exact integers");
ok(H.includes('actual_paths == set(s["direct_input_paths"]) and len(actual_paths) == 13')&&H.includes('len(gate.parent_snapshot) == 8 and len(gate.objects) == 3'),"Exactly13 direct files and exact3/8 restoration");
ok(H.includes('validation["full28_target_objects_installed"] == 0')&&H.includes('validation["full28_native_costs_included"] is False'),"Full28 stays outside mathematical dependencies and ancestry charges");
const nativeMembers=[];
for(const phase of ["before-native","after-native"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/compiler-"+phase+"/"+tail);nativeMembers.push("compiler-"+phase+".json");}
for(const name of ["01-compile","02-replay","03-audit"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/"+name+"/"+tail);nativeMembers.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
nativeMembers.push("accepted395-parent-validation.json","actual196-last1-acceptance.json","attempt-result.json");
ok(nativeMembers.length===31&&new Set(nativeMembers).size===31,"Exact31 native original member set");
same(I.native_success_members,nativeMembers,"Complete source input31 original contract");
same(A.output.native_success_members,nativeMembers,"API31 original contract");
same(O.native31.success_members,nativeMembers,"Output31 original contract");
same(A.output.host_separate_export,OI.host_binding_export,"Separate host framing remains outside native31");
same(O.separate_originals,OI.host_binding_export,"Output separate binding/validation contract literal");
ok(OI.host_binding_export.prefix==="ACTUAL196_LAST1_HOST_BINDING"&&OI.host_binding_export.first_transfer_id===9600000000&&OI.host_binding_export.native_raw_members_added===0,"Exact separate prefix/IDs9600000000-1 with zero native members added");
for(const f of S.output_contract.extra_native_members)ok(C.includes('"'+f+'"'),"Current producer writes and exports "+f);
ok(C.includes('"ACTUAL196_LAST1_ATTEMPT "')&&C.includes('"ACTUAL196_LAST1_FAILURE "'),"Exact native attempt/failure markers");

for(const [key,role]of [["controller","controller"],["scope","scope"],["inactive","inactive"],["parent_helper","parent_helper"],["source","source"],["audit","audit"],["handoff","handoff"]])same(pin(A.selected[key]),pin(I.roles[role]),"API exact selected "+key);
same(O.selected,A.selected,"Output contract exact selected component");
ok(S.future_current_execution===null&&S.future_carrier_authority===null&&S.future_direct_input_validation===null&&I.future_execution===null&&I.future_current_carrier===null&&I.future_native_result===null,"All future current execution/carrier/data slots stay unobserved");
ok(A.future_execution===null&&A.future_current_carrier===null&&A.future_runtime_location===null&&A.future_native_acceptance===null,"API invents no future current observations");
for(const key of ["current_source","current_execution","current_log","current_carrier","current_runtime_location","current_output","current_object","current_native_result","Root_admission","independent_actual_review"])ok(O[key]===null,"Output template future slot NULL: "+key);
ok(I.object_binary_payloads_held===false,"No unacquired accepted object bytes are claimed held");
ok(I.source_checker_invocations_before_this_gate===0,"First focused author source/data gate");
for(const [key,count]of Object.entries(I.operations))ok(count===0,"No "+key+" invocation");
return {schema:"p196-actual196-last1-after395-source-checks-v1",status:"PASS_SOURCE_DATA_INVERSE_ONLY_CURRENT_NATIVE_UNRUN",check_count:checks.length,checks,source_gate_ordinal:1,selected:A.selected,counts:S.counts,source_runtime_files:11,direct_input_files:13,host_validation_fields:37,binding_fields:24,native_originals:31,separate_originals:2,prior_native_costs:S.prior_native_costs,remaining_native_budget:S.retry_history395.remaining_budget,selected_source_native_attempts:0,logical_module_prior_attempts:1,full_inverse:inverse.counts,operations:I.operations,authorship:I.authorship,qualification:"Author source/data/inverse gate only. Existing Root/peer mathematical admission is read as fixed authority; no old proof gate, current native/actual/decoder fixture, provider original or archive was invoked. Future physical carrier remains independent of historical395 and all current execution slots remain NULL."};
}
