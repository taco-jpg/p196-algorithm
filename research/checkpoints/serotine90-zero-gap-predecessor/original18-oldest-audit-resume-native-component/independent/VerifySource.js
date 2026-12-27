function reviewOldestAuditOnlySource(I,U) {
"use strict";
const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);},same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
const normalized=r=>{
 if(r.bytes!==undefined&&r.size!==undefined&&r.bytes!==r.size)throw Error("Conflicting byte fields");
 if(r.git_blob!==undefined&&r.computed_git_blob!==undefined&&r.git_blob!==r.computed_git_blob)throw Error("Conflicting Git fields");
 return {bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob};
};
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
function auth(o,label){req(o&&typeof o.body==="string",label+" complete body");U.assertIdentity(id(o.body),normalized(o.record),label);return o.body;}
function pin(a,b,label){U.assertIdentity(normalized(a),normalized(b),label);}
function count(s,t){return s.split(t).length-1;}
function contains(s,t,label){req(s.includes(t),label);}
function method(source,name){const at=source.indexOf("    def "+name+"(");if(at<0)throw Error("Missing inherited/new method "+name);const tail=source.slice(at+1);const m=/\n(?:    def |def |class )/.exec(tail);return source.slice(at,m?at+1+m.index:source.length);}
const c=auth(I.selected.controller,"Selected audit-only controller"),s=JSON.parse(auth(I.selected.scope,"Selected scope")),b=JSON.parse(auth(I.selected.inactive,"Inactive execution binding"));
req(I.schema==="p196-oldest-original356-audit-only-independent-input-v1","Scoped current-source review only");
req(I.selected.controller.record.computed_git_blob==="6d494e5b926c8b71a9022448b24c38aebcb952fa"&&I.selected.scope.record.computed_git_blob==="164b834247ad4e7163eb16ce0d80c6c763670dd0"&&I.selected.inactive.record.computed_git_blob==="0bcdccbe7d0fe8f9b7ea979effc433fe29259e70","Exact selected frozen3 bodies");
req(I.helpers.length===3,"Three inherited helpers only");
const helpers={};
for(const item of I.helpers){helpers[item.path]=auth(item,"Inherited "+item.path);const expected=s.helper_files.find(x=>x.path===item.path);req(!!expected,"Selected inherited path "+item.path);pin(item.record,expected.record,item.path);}
const engine=helpers["helpers/standalone_gate.py"],exporter=helpers["helpers/export_stage_bytes.py"],rt=helpers["helpers/exact_r95.py"];
req(I.helpers.map(x=>x.record.computed_git_blob).join(",")==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a,690777b2d99c3ea6284581dbe5f4f1c423d58e91,9508f5a49a780be7e3a6f3bc698c6cf46ebae62c","Literal engine/exporter/runtime helpers");
for(const [constant,index] of [["ENGINE",0],["EXPORTER",1],["RUNTIME_HELPER",2]]){
 const match=new RegExp("^"+constant+" = (\\{.*\\})$","m").exec(c);req(!!match,"Exact helper constant "+constant);pin(JSON.parse(match[1]),I.helpers[index].record,constant);
}
const spec=/^SPEC = (\{.*\})$/m.exec(c);pin(JSON.parse(spec[1]),I.selected.scope.record,"Controller scope pin");
pin(b.controller_record,I.selected.controller.record,"Inactive controller pin");pin(b.scope_record,I.selected.scope.record,"Inactive scope pin");
const row=s.targets[0],module="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile";
req(s.targets.length===1&&row.module===module&&s.infrastructure.length===0,"Only one Oldest audit target and no infrastructure native stage");
same(row.endpoints,["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile.original88_retained_oldest_actual_predecessor"],"Exact full18 endpoint namespace");
req(row.full_statements.length===1&&row.full_statements[0].explicit_arguments===18&&row.full_statements[0].argument_names.length===18&&row.full_statements[0].argument_types.length===18,"Complete18 explicit arguments retained");
const originalScope=JSON.parse(auth(I.original_executed_scope,"Whole original356 executed scope")),old=originalScope.targets.find(x=>x.module===module);
req(!!old,"Oldest exists in genuine prior scope");
same(row.full_statements,old.full_statements,"Every original full type, caller and argument descriptor stays literal");
same(row.imports,old.imports,"All original source imports retained");
same(row.endpoints,old.endpoints,"Original complete endpoint set retained");
same(s.allowed_axioms,originalScope.allowed_axioms,"Unchanged allowed axiom policy");
const source=auth(I.selected.source,"Unchanged compiled Lean source"),audit=auth(I.selected.audit,"Corrected whole imported audit"),failedAudit=auth(I.original_failed_audit,"Original failed imported audit");
pin(I.selected.source.record,row.source,"Selected unchanged source");pin(I.selected.audit.record,row.audit,"Selected corrected audit");pin(I.original_failed_audit.record,s.original356.failed_audit,"Historical failed audit");
req(normalized(I.selected.source.record).computed_git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&I.selected.audit.record.computed_git_blob==="6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea","Exact source/corrected-audit identities");
let changed=failedAudit;
for(const short of ["ZeroGapGrowingNineCorridorFirstDeparture","ZeroGapGrowingNineMirrorTailForcesHighCut"]){
 const before="open "+short+"\n",after="open P196.Actual196NongrowthAdjacency."+short+"\n";
 req(count(changed,before)===1,"One original unqualified open "+short);changed=changed.replace(before,after);
}
req(changed===audit,"Only the two exact namespace opens changed");
const full=row.full_statements[0];
req(count(source,full.public_header+" := by")===1&&count(audit,full.full_header+full.header_delimiter)===1&&count(audit,full.full_call)===1,"Exact source declaration/full imported example/caller");
same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),row.imports,"Source import lines match target");
same([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[module],"Full audit imports target object only");
same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),row.endpoints,"One qualified full-audit axiom query");
req([...audit.matchAll(/^example(?:\s|$)/gm)].length===1,"Exactly one full18 imported example");
req(s.fixed_input_files.length===2,"Exactly source and revised audit repository inputs");
for(const r of s.fixed_input_files){const expected=r.path===row.source.path?row.source:r.path===row.audit.path?row.audit:null;req(!!expected,"Fixed selected source/audit path");pin(r.record,expected,"Fixed source/audit pin");}
same(s.counts,{pending_audit_modules:1,full_endpoints:1,explicit_arguments:18,source_compiles:0,same_object_replays:0,full_imported_audits:1,native_stages:1,restored_objects:34,restored_context_files:89,prior_fully_accepted_objects:33,compiled_replayed_audit_pending_objects:1,new_object_files:0,audit_file_replacements:1,source_file_replacements:0,final_context_objects:34,final_context_files:89,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audit_reruns:0,canonical_ledger_entries_added:0},"Exact audit-only operation/context counts");
const raw={},records={};
req(I.original_files.length===64&&s.original_files.length===64,"All64 genuine historical native originals are complete inputs");
for(const f of I.original_files){
 req(!own(raw,f.member),"Unique original member "+f.member);
 const expected=s.original_files.find(r=>r.member===f.member);req(!!expected&&expected.path===f.path,"Original member/path correspondence "+f.member);
 const body=auth(f,"Original356 "+f.member);pin(f.record,expected.record,"Original selected pin "+f.member);
 raw[f.member]=body;records[f.member]=f.record;
}
const orig=member=>U.parseLosslessJSON(raw[member]).value;
const compile=orig("stage-results/07-compile.json"),replay=orig("stage-results/08-replay.json"),failed=orig("stage-results/09-audit.json"),attempt=orig("attempt-result.json"),prefix=orig("stage-results/06-audit.json");
same(compile.context_after,replay.context_before,"Genuine07→08 complete epoch");
same(replay.context_before,replay.context_after,"Genuine08 exact replay epoch");
same(replay.context_after,failed.context_before,"Genuine08→failed09 before epoch");
same(compile.context_before,prefix.context_after,"Compiled Oldest starts after complete accepted prefix");
const projection=o=>Object.fromEntries(Object.entries(o).map(([p,r])=>[p,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}]));
same(projection(replay.context_after),s.original_context_projection,"Whole original34/89 byte authority equals scope");
req(Object.keys(s.original_context_projection).length===89&&Object.keys(s.original_context_projection).filter(p=>p.endsWith(".olean")).length===34,"Exact34 objects/89 original context files");
const revised={...s.original_context_projection,[row.context_audit]:{bytes:row.audit.bytes,sha256:row.audit.sha256,git_blob:row.audit.git_blob}};
same(revised,s.revised_context_projection,"Only one audit file changes in the restored context");
req(!Object.keys(s.original_context_projection).some(x=>x.endsWith(".trace")||x.endsWith(".hash")||x.includes("kernel-replay-ok")),"Context fits literal engine no-synthetic-ledger invariant");
pin(replay.context_after[row.context_object],s.original356.compiled_replayed_object,"Exact original compiled/replayed object");
pin(replay.context_after[row.context_source],row.source,"Exact original compiled source");
pin(replay.context_after[row.context_audit],s.original356.failed_audit,"Original failed audit bytes stay separately retained");
for(const r of [compile,replay])req(r.status==="PASS"&&r.error===null&&r.process?.returncode===0&&r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false,"Genuine successful compile/replay qualifications");
req(failed.status==="FAILED"&&failed.process===null&&failed.context_after===null&&failed.observed_axioms===null,"No fabricated failed09 process or after-state");
const failedProcess=orig("stages/09-audit/process-result.json");
req(failedProcess.returncode===1&&failedProcess.timed_out===false&&failedProcess.raw_streams_complete===true,"Exact actual failed audit outcome");
req(!own(raw,"compiler-after-native.json")&&!own(raw,"original18-remaining3-acceptance.json"),"Absent historical complete-success evidence is not reconstructed");
req(!own(attempt.accepted_fresh_modules,module)&&Object.keys(attempt.accepted_fresh_modules).length===2,"Oldest full18 remains historical pending");
for(const dep of row.imports)req(own(s.original_context_projection,dep.replace(/\./g,"/")+".olean")&&dep!==module,"Every direct dependency is restored and is not a fresh current target");
pin(attempt.present_fresh_objects[module],s.original356.compiled_replayed_object,"Same provisional object observed at original attempt close");
const required=new Set([...Object.keys(s.original_context_projection).map(p=>s.paths.context+"/"+p),...s.original_files.map(f=>f.path),s.paths.root_admission,s.paths.independent_review,s.paths.host_validation]);
req(required.size===156&&s.input_contract.total_files===156&&s.input_contract.authority_files===3&&s.input_contract.runtime_zip_files===0,"Exact156 direct inputs=89context+64originals+3authority");
req(s.input_contract.older_archive_extractions===0&&s.input_contract.original352_or349_zip_required===false&&s.input_contract.current_archive_provider_requests_by_component===0,"Direct current356 route requires no old endpoint or nested extraction");
req(s.input_contract.whole_current356_retained_once===true&&s.input_contract.runtime_zip_host_owned===true,"Whole current carrier and host-owned exact R95 ZIP stay separate");
same(b.parent_execution,s.original356.execution,"Inactive binding exact genuine parent execution");
same(b.parent_archive_record,s.original356.archive_record,"Inactive binding exact genuine parent archive");
req(b.parent_artifact_id===17969286790&&s.original356.archive_record.bytes===5356322182,"Exact current356 archive metadata, no current request");
for(const field of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","parent_authority_status","parent_root_admission_record","parent_independent_review_record","host_parent_validation_record","input_root","runtime_root","whole_current_carrier_custody"])req(b[field]===null,"Future authority remains unbound "+field);
req(s.future_current_execution===null&&s.future_current_carrier===null,"No future execution or carrier invented");
same(s.prior_native_costs,{wall_seconds:1000,cpu_seconds:894},"Exact conservative original356 prior cost");
same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Finite cumulative group1200");
same(s.limits,originalScope.limits,"Original finite process/memory/stream controls remain literal");
const costs=attempt.retry_cumulative_costs,lex=x=>typeof x==="number"?String(x):x.source;
for(const [key,text] of Object.entries(s.original356.observed_cost_decimal_literals))req(lex(costs[key])===text,"Original decimal cost lexeme retained "+key);
same(costs.conservative_prior_debit,s.original356.previous_debit,"Earlier662/605 debit is provenance, not charged twice");
const remaining=method(c,"remaining");
for(const text of ['wall, cpu = super().remaining()','caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)','caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)','wall -= prior["wall_seconds"]','cpu -= prior["cpu_seconds"]','require(wall > 0','require(cpu >= 1'])contains(remaining,text,"Cumulative remaining implementation "+text);
req(count(remaining,'wall -= prior["wall_seconds"]')===1&&count(remaining,'cpu -= prior["cpu_seconds"]')===1,"Prior1000/894 charged once per cumulative observation");
contains(method(c,"validate_originals"),"parse_float=Decimal","Original numeric costs parsed exactly");
contains(method(c,"validate_originals"),"ROUND_CEILING","Conservative original-cost ceilings checked");
const init=method(engine,"__init__"),prepare=method(c,"prepare"),run=method(c,"run"),stage=method(engine,"stage"),guard=method(engine,"protected_unchanged"),proc=method(engine,"process");
for(const field of ["protected_inputs","context_fixed","objects","accepted","stage_records","compiler_records","runtime_records","carrier_record","carrier_path","started","cpu_start","current_stage"])contains(init,"self."+field+" =","Inherited constructor defines "+field);
contains(c,'g.WORK_NAME = "p196-original18-oldest-audit-resume"',"Isolated exact work directory");
contains(method(c,"__init__"),"super().__init__(scope, scope_raw, binding, binding_raw)","Inherited constructor receives current scope and actual binding");
for(const name of ["remaining","install","protected_unchanged","context_snapshot","direct_dependencies","child_limits","process","compiler_observation","stage"])req(count(c,"    def "+name+"(")===(name==="remaining"?1:0),"No unintended inherited method replacement "+name);
const gNames=[...new Set([...c.matchAll(/\bg\.([A-Za-z_][A-Za-z_0-9]*)\(/g)].map(m=>m[1]))];
for(const name of gNames)req(engine.includes("def "+name+"(")||engine.includes("class "+name+":"),"Every invoked engine symbol exists "+name);
contains(prepare,"self.carrier_path = g.regular_path(","Whole current carrier is a physical checked regular path");
contains(prepare,'g.file_record(self.carrier_path, s["original356"]["archive_record"]["bytes"])',"Exact explicit5.35GB carrier streaming bound");
contains(guard,'if self.carrier_path is not None:',"Literal engine carrier protection branch");
contains(guard,'require(file_record(self.carrier_path, old["bytes"]) == old, "Whole carrier changed")',"Final complete carrier bytes and epoch rechecked");
contains(guard,'runtime_inventory(self.scope, self.runtime, full, self.runtime_records)',"Exact complete runtime protected through inherited guard");
contains(prepare,"self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime, True)","Original4672 runtime inventory authenticated before audit");
contains(prepare,'g.write_new(self.evidence / "original356" / "native" /',"Every historical native original is physically retained");
contains(prepare,"exact_paths(self.inputs) == expected_paths","No missing/extra direct input accepted");
contains(prepare,'self.protected_inputs)',"All current direct inputs enter inherited integrity set");
contains(prepare,"fixed == revised_audit","Runtime enforces only the two exact open replacements");
contains(prepare,"require(raw == source,","Original compiled source bytes cannot change");
contains(prepare,"self.initial_context = self.context_snapshot()","New restoration epoch is independently measured");
contains(stage,'require(kind == "audit" and module in self.objects',"Audit-only classification is compatible with inherited audit branch");
contains(stage,'expected_prints = [s["endpoint"] for s in row["full_statements"]]',"Inherited audit requires every full endpoint observation");
contains(stage,'require(after == before, "Imported audit changed objects or source bytes")',"Imported audit must preserve every object/source/context fingerprint");
contains(stage,'"canonical_replay_key": None, "ledger_written": False, "trace_synthesized": False',"Inherited stage grants no synthetic ledger/trace");
req(count(c,"self.stage(")===1&&run.includes('self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")'),"Exactly one actual audit stage; no compile or replay call");
req(!/\b(?:subprocess|urllib|requests)\./.test(c),"New component contains no direct process or provider call");
contains(run,'self.observed_compiler("before-native")',"Before-native compiler observation retained");
contains(run,'self.observed_compiler("after-native")',"After-native compiler observation retained");
contains(run,'observed == self.original_compile_axioms',"Current full-audit axiom map must equal genuine original compilation");
contains(run,'self.protected_unchanged(full=True)',"Full final input/carrier/runtime integrity check");
contains(run,"final == self.initial_context and self.objects == self.initial_objects","All34/89 final fingerprints stay identical");
req(run.indexOf("self.remaining()")>run.indexOf("self.protected_unchanged(full=True)")&&run.indexOf("self.remaining()")<run.indexOf("self.accepted[row"),"Final cumulative budget checked after full integrity before acceptance");
contains(proc,"wall, cpu = self.remaining()","Every process uses overridden cumulative remaining");
contains(proc,"timeout = min(wall, stage_limit)","Audit/compiler timeout is capped by cumulative wall");
contains(stage,'cap = self.limits["per_audit_wall_seconds"]',"Audit ceiling remains60");
contains(method(engine,"child_limits"),'resource.RLIMIT_AS',"8GiB child address-space limit retained");
contains(method(engine,"child_limits"),'resource.RLIMIT_CPU',"Measured remaining child CPU limit retained");
contains(proc,"self.limits[\"cleanup_wall_seconds\"]","Cleanup remains bounded3seconds");
contains(proc,'self.limits["per_stream_bytes"]',"Raw stdout/stderr bounds remain enforced");
contains(proc,'require(passed, "Native process failed; exact raw/partial streams are retained: " + name)',"Failed native process cannot create audit success");
const direct=method(engine,"direct_dependencies");
contains(direct,'fresh is None or module in self.accepted',"Only fully accepted restored direct supplier objects can be used");
req(row.imports.every(dep=>!s.targets.some(r=>r.module===dep)),"Restored Unguarded dependency does not hit fresh-target guard");
const names=[];
for(const phase of ["before-native","after-native"]){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/compiler-"+phase+"/"+leaf);names.push("compiler-"+phase+".json");}
for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/01-audit/"+leaf);
names.push("stage-inputs/01-audit.json","stage-results/01-audit.json","oldest-audit-resume-parent-validation.json","oldest-audit-resume-acceptance.json","attempt-result.json");
req(names.length===19&&new Set(names).size===19,"Exact19 success raw originals");
for(const member of ["oldest-audit-resume-parent-validation.json","oldest-audit-resume-acceptance.json","attempt-result.json"])contains(c,'self.export("required", "'+member+'")',"Required current original export "+member);
contains(run,'self.export("stage", "01-audit")',"Full audit6-file bundle exported in finally");
contains(method(c,"observed_compiler"),'self.export("process", "compiler-" + phase)',"Both compiler process bundles exported even on failure");
contains(exporter,'if member in self.completed:',"Unchanged exporter deduplicates original files");
contains(exporter,'raw_bytes_not_reserialized',"Original byte framing remains exact");
req(s.exporter_limits.raw_export_max_files>=19&&s.exporter_limits.raw_export_chunk_bytes===32768&&s.exporter_limits.raw_export_wall_seconds===60,"Finite raw19 exporter controls");
const qualification=JSON.parse(auth(I.completed_original_review,"Previously sealed original356 review"));
req(qualification.status==="PASS_INDEPENDENT_COMPLETED_TWO_MODULE_PREFIX_OLDEST_NOT_ADMITTED"&&qualification.oldest.full_endpoint_admitted===false,"Prior accepted-prefix review is reused without rerun");
req(I.operations&&Object.values(I.operations).every(x=>x===0),"No native/actual/provider/original/old-suite/ref execution");
req(typeof I.disclosure==="string"&&I.disclosure.includes("authorship independence"),"Inherited infrastructure authorship disclosed");
return {schema:"p196-oldest-audit-only-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_AUDIT_ONLY_COMPONENT",check_count:checks.length,checks,selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.record])),counts:s.counts,input_files:156,success_raw_members:names.sort(),limits:s.limits,cumulative_caps:s.native_group_caps,prior_debit:s.prior_native_costs,initial_remaining:{wall_seconds:200,cpu_seconds:306},future_execution_bound:false,parent_authority_bound:false,operations:I.operations,disclosure:I.disclosure};
}

function reviewOldestAuditOnlyPacket(I,U) {
"use strict";
const runtime=reviewOldestAuditOnlySource(I,U),checks=[...runtime.checks],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const norm=r=>({bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob}),id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
function pin(a,b,m){U.assertIdentity(norm(a),norm(b),m);}
function auth(x,m){req(x&&typeof x.body==="string",m+" complete body");pin(id(x.body),x.record,m);return x.body;}
const P=I.author_packet;
const A=JSON.parse(auth(P.input,"Complete author source input")),V=JSON.parse(auth(P.inverse,"Complete selected eight-pair inverse"));
const {pool:inversePool,...inverseStructure}=V;
same(A.inverse,inverseStructure,"Author input retains the complete inverse structure with its separately pooled bodies");
req(V.pair_count===8&&V.stage_count===13&&V.position_count===13&&V.pairs.length===8,"Exact8 pairs/13 stages/13 positions");
req(V.offset_unit==="JavaScript UTF-16 code units","Explicit source offset unit");
for(const [key,item]of Object.entries(A.pool)){req(item.encoding==="utf-8"&&typeof item.body==="string","Whole author pooled body "+key);pin(id(item.body),item.record,"Author pooled body");req(norm(item.record).computed_git_blob===key,"Author pool key identity "+key);}
for(const [key,item]of Object.entries(V.pool)){pin(id(item.body),item.record,"Inverse pooled body "+key);req(norm(item.record).computed_git_blob===key&&A.pool[key]?.body===item.body,"Inverse pool joins complete author pool "+key);}
const byPath={};
for(const row of A.selected){req(!Object.prototype.hasOwnProperty.call(byPath,row.path),"Unique selected runtime path "+row.path);const item=A.pool[row.body_ref];req(item&&item.body!==undefined,"Complete selected body "+row.path);pin(item.record,row.record,"Selected runtime record");byPath[row.path]=item;}
req(A.selected.length===8&&Object.keys(byPath).length===8,"Exactly eight selected runtime bodies");
const current=[["original18_oldest_audit_resume.py",I.selected.controller],["scope.json",I.selected.scope],["run-binding.inactive.json",I.selected.inactive],["sources/P196/Actual196NongrowthAdjacency/ZeroGapOriginal88OldestIncomingProfile.lean",I.selected.source],["audits/ZeroGapOriginal88OldestIncomingProfile.full.lean",I.selected.audit],...I.helpers.map(x=>[x.path,x])];
for(const [path,item]of current){req(byPath[path].body===item.body,"Previously fully read selected body stays literal "+path);pin(byPath[path].record,item.record,"Complete selected path pin");}
let stages=0,positions=0,creation=0,copies=0;
for(const pair of V.pairs){
 const first=V.pool[pair.before.body_ref],last=V.pool[pair.after.body_ref];req(first&&last,"Full pair endpoint bodies "+pair.role);
 pin(first.record,pair.before.record,"Pair full before");pin(last.record,pair.after.record,"Pair full after");
 const relative=pair.after_path.slice(A.directory.length+1);
 req(pair.after_path===A.directory+"/"+relative&&byPath[relative]?.body===last.body,"Exact selected publication pair "+pair.role);
 let cur=first.body;const states=[cur];
 for(const stage of pair.stages){
  stages++;req((stage.offset_unit??V.offset_unit)==="JavaScript UTF-16 code units"&&stage.positions.length===1,"One exact positioned stage "+stage.label);pin(id(cur),stage.before_record,"Stage complete before");
  const p=stage.positions[0];positions++;req(Number.isSafeInteger(p.offset)&&p.offset>=0&&cur.slice(p.offset,p.offset+p.before.length)===p.before,"Exact stage span "+stage.label);
  cur=cur.slice(0,p.offset)+p.after+cur.slice(p.offset+p.before.length);pin(id(cur),stage.after_record,"Stage complete after");states.push(cur);
 }
 req(cur===last.body,"Whole forward pair reconstructed "+pair.role);
 for(let j=pair.stages.length-1;j>=0;j--){
  const stage=pair.stages[j],p=stage.positions[0];pin(id(cur),stage.after_record,"Inverse complete after");
  req(cur.slice(p.offset,p.offset+p.after.length)===p.after,"Exact inverse positioned span "+stage.label);
  cur=cur.slice(0,p.offset)+p.before+cur.slice(p.offset+p.after.length);pin(id(cur),stage.before_record,"Inverse complete before");req(cur===states[j],"Inverse prior whole state "+stage.label);
 }
 req(cur===first.body,"Whole inverse pair reconstructed "+pair.role);
 if(first.body===""){creation++;req(pair.before_path===null&&pair.stages.length>0,"Explicit new empty-source creation");}
 if(pair.stages.length===0){copies++;req(first.body===last.body,"Literal unchanged source/helper copy");}
}
req(stages===13&&positions===13&&creation===3&&copies===4,"Exact complete derivation classifications and totals");
const correction=A.metadata_correction,oldScope=A.pool["a6458fb5c476e89d416a5daf4374922fa74210cb"].body,oldController=A.pool["0419e5f4a20849637a45d0931e99e80ad541e546"].body;
for(const [body,p,after,label]of [[oldScope,correction.scope_position,I.selected.scope.body,"provenance locator"],[oldController,correction.controller_position,I.selected.controller.body,"scope pin propagation"]]){
 req(body.slice(p.offset,p.offset+p.before.length)===p.before,"Exact prior metadata span "+label);
 req(body.slice(0,p.offset)+p.after+body.slice(p.offset+p.before.length)===after,"Only declared metadata span changed "+label);
}
req(correction.runtime_logic_changed===false&&correction.scope_position.before.length===41&&correction.scope_position.after.length===40,"Malformed locator correction is provenance-only");
const oldBinding=JSON.parse(A.pool["9c1efc4373fc0965999fd8013251215d0308cb5f"].body),newBinding=JSON.parse(I.selected.inactive.body);
for(const key of ["controller_record","scope_record"]){delete oldBinding[key];delete newBinding[key];}
same(oldBinding,newBinding,"Inactive binding changes only dependent pins");
for(const [label,r]of Object.entries(A.provenance)){const item=A.pool[r.body_ref];req(item!==undefined,"Complete provenance body "+label);pin(item.record,r.record,"Pinned provenance "+label);}
const root=JSON.parse(A.pool[A.provenance.final_root_prefix_admission.body_ref].body);
req(root.status==="ACCEPTED_ORIGINAL356_TWO_MODULE_FOUR_ENDPOINT_PREFIX"&&root.accepted_module_count===2&&root.accepted_full_endpoint_count===4&&root.accepted_explicit_arguments===42,"Genuine final Root prefix authority retained");
req(A.provenance.final_root_prefix_admission.record.git_blob==="86b414d686f7201720f2277c8a6e2da1998b8ef0","Exact final Root admission locator");
pin(A.provenance.final_independent_prefix_review.record,I.completed_original_review.record,"Exact prior independent692 review retained without rerun");
req(A.pool[A.provenance.final_independent_prefix_review.body_ref].body===I.completed_original_review.body,"Complete prior review body stays literal");
same(root.next_conservative_debit,runtime.prior_debit,"New component uses admitted actual conservative debit");
const parentExecution=JSON.parse(I.selected.scope.body).original356.execution;
for(const [field,value]of Object.entries(parentExecution))same(root.execution[field],value,"Final authority original356 execution "+field);
if(root.execution.terminal_outcome!==undefined)req(root.execution.terminal_outcome==="FAILURE","Final Root authority preserves failed original batch");
for(const key of ["current_audit_output","current_run","current_admission","future_outer_host"])req(A[key]===null,"Author future output/host remains NULL "+key);
req(Object.values(A.actions).every(v=>v===0),"Author source package claims no native/provider/old-suite action");
const result={...runtime,schema:"p196-oldest-audit-only-independent-complete-source-checks-v1",status:"PASS_COMPLETE_SOURCE_ONLY_AUDIT_ONLY_COMPONENT",check_count:checks.length,checks,inverse:{pairs:8,stages:13,positions:13,creations:3,literal_copies:4,record:P.inverse.record},author_input:P.input.record,root_prefix_authority:A.provenance.final_root_prefix_admission.record};
return result;
}


function reviewOldestAuditOnlyFinalMetadata(I,U,runtime) {
"use strict";
const checks=[...runtime.checks],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const norm=r=>({bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob});
const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
function pin(a,b,m){U.assertIdentity(norm(a),norm(b),m);}
function auth(x,m){req(x&&typeof x.body==="string",m+" whole body");pin(id(x.body),x.record,m);return x.body;}
const P=I.author_packet, idx=JSON.parse(auth(P.index,"Final sole author index")),A=JSON.parse(P.input.body),s=JSON.parse(I.selected.scope.body),row=s.targets[0];
const meta={};for(const name of ["api","full_types","input_contract","output_contract","author_review"])meta[name]=JSON.parse(auth(P[name],"Final "+name));
auth(P.notes,"Final author notes");auth(P.checker,"Author379 executable");const originalChecks=JSON.parse(auth(P.checks,"Author379 original result"));
const M=JSON.parse(auth(P.manifest,"Complete author input manifest"));auth(P.loader,"Complete author input loader");
req(norm(P.index.record).computed_git_blob==="7ec0e538f6b0008611cecec0b62bffd89a4f7223","Sole author consolidation is selected");
req(idx.runtime_file_count===8&&idx.publication_file_count===26&&idx.publication.length===26,"Exact8 runtime and26 explicit publication rows");
req(idx.directory===A.directory,"Author publication directory joins source input");
same(idx.counts,s.counts,"Author final index preserves complete audit-only counts");
for(const key of ["controller","scope","inactive"])pin(idx.selected[key],I.selected[key].record,"Final selected runtime pin "+key);
pin(idx.inverse.record,P.inverse.record,"Final full inverse record");
req(idx.inverse.pairs===8&&idx.inverse.stages===13&&idx.inverse.positions===13,"Final full inverse totals");
for(const [a,b]of [["checker","checker"],["checks","checks"],["complete_input_manifest","manifest"],["loader","loader"]])pin(idx.author[a],P[b].record,"Author gate final record "+a);
pin(idx.author.complete_input_assembled_identity,P.input.record,"Complete author assembled identity");
req(idx.author.assembled_identity_is_not_git_provider===true,"Assembly identity is not advertised as a standalone Git body");
req(idx.author.check_count===379&&originalChecks.check_count===379&&originalChecks.status==="PASS_SOURCE_ONLY","Author379 source-only original outcome");
req(idx.author.entry==="verifyOriginal356OldestAuditResumeSource(input,U)","Exact author executable entry");
for(const name of ["api","full_types","input_contract","output_contract","author_review"])pin(idx[name],P[name].record,"Final metadata index record "+name);
for(const key of ["current_execution","current_audit_result","current_admission","independent_source_review"])req(idx[key]===null,"Original author unresolved slot stays literal "+key);
req(idx.source_change_after_last_handoff===false&&Object.values(idx.actions).every(x=>x===0),"Author final index claims no runtime or source mutation");
pin(M.assembled_record,P.input.record,"Manifest complete assembled input");
pin(M.loader_record,P.loader.record,"Manifest exact loader");
pin(M.utility,I.byte_utility.record,"Manifest exact byte utility");
req(M.parts.length===7,"Seven complete author input parts");
const raw=U.utf8Encode(P.input.body,33554432),parts=[],files=new Map();let at=0;
function put(path,record){req(typeof path==="string"&&path.startsWith(idx.directory+"/")&&!files.has(path),"Unique declared publication path "+path);files.set(path,record);}
for(const selection of A.selected)put(idx.directory+"/"+selection.path,selection.record);
for(let j=0;j<M.parts.length;j++){
 const p=M.parts[j];req(p.index===j&&p.record.bytes>0,"Author input exact part position "+j);
 const bytes=raw.slice(at,at+p.record.bytes);at+=p.record.bytes;
 pin(U.rawIdentity(bytes),p.record,"Complete original author part "+j);
 const body=U.utf8Decode(bytes);req(U.equalBytes(bytes,U.utf8Encode(body,33554432)),"Author part exact UTF8 roundtrip "+j);parts.push(body);put(p.path,p.record);
}
req(at===raw.length&&parts.join("")===P.input.body,"All seven parts cover the entire exact author input");
const loaded=Function(P.loader.body+";return loadOldestAuditResumeSourceInput;")()(M,parts,U);
same(loaded,A,"Literal source input loader reconstructs the complete authenticated author package");
for(const [file,name]of [["LoadSourceInput.js","loader"],["CompleteSourceInputManifest.json","manifest"],["FullInverse.json","inverse"],["VerifySource.js","checker"],["SourceChecks.json","checks"],["API.json","api"],["FullTypes.json","full_types"],["InputContract.json","input_contract"],["OutputContract.json","output_contract"],["AuthorReview.json","author_review"],["Notes.md","notes"]])put(idx.directory+"/"+file,P[name].record);
req(files.size===26,"Exact26 full-body author publication files");
const observed=new Set();
for(const p of idx.publication){req(!observed.has(p.path)&&files.has(p.path)&&p.readback==="EXACT","Final author publication membership "+p.path);observed.add(p.path);pin(p.record,files.get(p.path),"Author whole publication record");}
req(observed.size===files.size&&idx.publication.filter(x=>x.kind==="runtime").length===8,"Complete author publication and runtime bijection");
for(const [name,m]of Object.entries(meta)){
 for(const key of ["controller","scope"])pin(m[key],I.selected[key].record,"Common metadata "+name+" "+key);
 pin(m.inactive_binding,I.selected.inactive.record,"Common inactive pin "+name);
 same(m.original356,s.original356.execution,"Literal original356 identity in "+name);
 pin(m.final_historical_root_admission,runtime.root_prefix_authority,"Final historical Root authority in "+name);
 pin(m.final_historical_independent_review,I.completed_original_review.record,"Retained completed independent review in "+name);
 req(m.current_execution===null&&m.current_audit_output===null,"Current output stays unobserved in "+name);
}
const api=meta.api,t=meta.full_types,inc=meta.input_contract,out=meta.output_contract,ar=meta.author_review;
same(api.proof_endpoints,row.endpoints,"API complete endpoint");
req(api.proof_module===row.module&&api.explicit_arguments===18&&api.new_source_compiles===0&&api.new_same_object_replays===0&&api.new_imported_full_audits===1&&api.new_object_files===0,"API exact one audit and zero source/replay work");
same(api.runtime_files,A.selected.map(({path,role,record})=>({path,role,record})),"API exact eight runtime file order and identity");
req(api.native_entry.class==="Original18OldestAuditResume"&&api.native_entry.run==="run()"&&api.native_entry.compact_input_argument===false,"Direct audit-only entry has no compact intake");
for(const [a,b]of [["source","checker"],["input_manifest","manifest"],["loader","loader"],["checks","checks"]])pin(api.author_gate[a],P[b].record,"API author source gate "+a);
same(t.full_statements,row.full_statements,"Literal complete full18 type and caller retention");
req(t.module===row.module&&t.arguments===18&&t.full_statement_changed===false,"Full type module/count qualification");
pin(t.compiled_source,I.selected.source.record,"FullTypes unchanged compiled source");
pin(t.original_audit,I.original_failed_audit.record,"FullTypes genuine failed audit");
pin(t.corrected_execution_audit,I.selected.audit.record,"FullTypes selected two-open repair");
same(inc.direct_input,s.input_contract,"Direct156 input contract is literal");
same(inc.paths,s.paths,"All direct input paths remain literal");
same(inc.runtime,s.runtime,"Exact R95 runtime contract");
same(inc.host_parent_validation_contract,s.host_parent_validation_contract,"External current356 host validation contract");
same(inc.binding_template,JSON.parse(I.selected.inactive.body),"Complete NULL binding is literal");
const expectedInputs=[];
for(const [path,record]of Object.entries(s.original_context_projection))expectedInputs.push({path:"context/"+path,record});
for(const f of s.original_files)expectedInputs.push(f);
for(const path of [s.paths.root_admission,s.paths.independent_review,s.paths.host_validation])expectedInputs.push({path,record:null,authority:"Authentic pinned outer binding only"});
same(inc.input_files,expectedInputs,"89 context plus64 originals plus3 external authorities exactly");
req(inc.input_files.length===156&&new Set(inc.input_files.map(x=>x.path)).size===156,"Complete direct156 path bijection");
req(inc.fully_accepted_context_objects===33&&inc.compiled_replayed_audit_pending_context_objects===1&&inc.failed_stage09_olean_admission===false&&inc.older_archive_extractions===0&&inc.no_duplicate_carrier_protected_map===true,"Input qualification excludes provisional audit acceptance and archive duplication");
same([...out.success_raw_members].sort(),runtime.success_raw_members,"Exact19 success native raw originals");
req(out.success_raw_file_count===19&&out.actual_outputs===null,"Output contract makes no current success observation");
same(out.full_type,row.full_statements[0],"Output full18 statement remains literal");
same(out.allowed_axioms,s.allowed_axioms,"Exact allowed axiom set");
same(out.original07_axioms,s.original356.compile_observed_axioms,"Genuine original compile axiom observation retained");
same(out.compiler_observations,["before-native","after-native"],"Both compiler observation bundles retained");
same(out.prior_native_costs,s.prior_native_costs,"Exact1000/894 conservative prior charge");
same(out.original_observed_cost_decimal_literals,s.original356.observed_cost_decimal_literals,"Original measured decimal lexemes preserved separately");
same(out.cumulative_group_caps,s.native_group_caps,"Cumulative1200 wall and CPU caps");
same(out.nominal_caps,{wall_seconds:s.limits.overall_wall_seconds,cpu_seconds:s.limits.overall_cpu_seconds},"Original nominal1800 cap metadata retained");
same(out.raw_export_limits,s.exporter_limits,"Unchanged bounded raw exporter");
pin(out.raw_exporter,I.helpers.find(x=>x.path==="helpers/export_stage_bytes.py").record,"Literal raw exporter pin");
pin(out.original_compile,s.original356.original_compile,"Original completed compile receipt");
pin(out.original_replay,s.original356.original_replay,"Original same-object replay receipt");
req(out.current_stage.name==="01-audit"&&out.current_stage.kind==="audit"&&out.current_stage.classification==="CURRENT356_AUDIT_ONLY_COMPLETION"&&I.selected.controller.body.includes('self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")')&&out.current_stage.full_interfaces===1&&out.current_stage.full_arguments===18,"Sole stage is exact audit-only full18 completion");
same(out.context,{original_objects:34,original_files:89,revised_objects:34,revised_files:89,new_objects:0,audit_replacements:1,final_epoch_equals_revised_epoch:true},"Whole restored context retained with one audit replacement");
req(out.outer_binding_originals.native19_members===false&&out.outer_binding_originals.export_prefix===null&&out.outer_binding_originals.required.length===2,"Two outer binding originals remain separate and unguessed");
for(const [a,b]of [["checker","checker"],["checks","checks"],["input_manifest","manifest"],["inverse","inverse"]])pin(ar[a],P[b].record,"Author review whole record "+a);
req(ar.check_count===379&&ar.source_corrections_after_selected_freeze===0&&Object.values(ar.actions).every(x=>x===0),"Final source-only author review qualification");
req(I.reviewer_check_history.selected_runtime_changed===false,"Reviewer checker-only shape corrections preserve runtime bytes");
return {...runtime,schema:"p196-oldest-audit-only-independent-final-source-checks-v1",status:"PASS_FINAL_SOURCE_ONLY_AUDIT_ONLY_COMPONENT",check_count:checks.length,checks,author_index:P.index.record,author_publication_files:26,author_runtime_files:8,source_corrections_requested:0,metadata_consistency:"PASS"};
}

function reviewOldestAuditOnlyFinal(I,U) {
"use strict";
const result=reviewOldestAuditOnlyFinalMetadata(I,U,reviewOldestAuditOnlyPacket(I,U));
const P=I.author_packet,A=JSON.parse(P.input.body);
const generated=Function(P.checker.body+";return verifyOriginal356OldestAuditResumeSource;")()(A,U);
const body=JSON.stringify(generated,null,2)+"\n";
if(body!==P.checks.body)throw Error("Author379 result differs from the complete original saved bytes");
result.checks.push("Exact author379 source checker reproduced once from the authenticated complete input");
result.check_count=result.checks.length;
result.author_reproduction={status:"EXACT_COMPLETE_RESULT_BYTES",check_count:379,invocations:1,checker:P.checker.record,input:P.input.record,checks:P.checks.record};
return result;
}
