function verifyA0Core14Independent(I,U){
const checks=[];function ok(name,x){if(!x)throw new Error(name);checks.push({name,pass:true});}
function canon(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return "["+x.map(canon).join(",")+"]";return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
const eq=(a,b)=>canon(a)===canon(b),record=x=>U.rawIdentity(U.utf8Encode(x,U.LIMITS.logical_record_bytes));
const norm=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob}),same=(a,b)=>eq(norm(a),norm(b));
function fn(s,n,ind="    "){let st=s.indexOf(ind+"def "+n+"(");if(st<0)throw new Error("Missing function "+n);let a=s.slice(st).split("\n"),e=a.length;for(let j=1;j<a.length;j++)if(a[j].trim()&&!a[j].startsWith(" ".repeat(ind.length+1))){e=j;break;}return a.slice(0,e).join("\n");}
function has(n,b,terms){ok(n,terms.every(x=>b.includes(x)));}
function order(n,b,terms){let p=-1;for(const t of terms){p=b.indexOf(t,p+1);if(p<0)throw new Error(n+" order");}ok(n,true);}
ok("Focused A0 delta schema",I.schema==="p196-a0-core14-independent-input-v1");
for(const k of ["author_input","author_verifier","author_checks","author_index","contract","author_review"])ok("Complete saved "+k,same(record(I[k].body),I[k].record));
const A=JSON.parse(I.author_input.body),idx=JSON.parse(I.author_index.body),author=JSON.parse(I.author_checks.body),C=JSON.parse(I.contract.body);
const F=Object.fromEntries(A.files.map(x=>[x.path,x])),code=F["a0_core14.py"].body,s=JSON.parse(F["scope.json"].body),b=JSON.parse(F["run-binding.inactive.json"].body),api=JSON.parse(F["API.json"].body),types=JSON.parse(F["FullTypes.json"].body),closure=JSON.parse(F["ReadClosure.json"].body);
const old=A.baseline.controller.body,os=JSON.parse(A.baseline.scope.body),ob=JSON.parse(A.baseline.binding.body),inv=JSON.parse(A.inverse.body);
for(const x of A.files)ok("Exact whole component "+x.path,same(record(x.body),x.record));
for(const [k,x]of Object.entries(A.baseline))ok("Whole retained baseline "+k,same(record(x.body),x.record));
for(const [k,x]of Object.entries(A.owner))ok("Whole reused owner source evidence "+k,same(record(x.body),x.record));
ok("Full Foundation, utility and inverse bodies",same(record(A.foundation.body),A.foundation.record)&&same(record(A.byte_utility.body),A.byte_utility.record)&&same(record(A.inverse.body),A.inverse.record));
ok("Author239 reproduced once with zero old suite execution",I.author_reproduction.count===239&&I.author_reproduction.exact===true&&I.author_reproduction.executed_once===true&&I.author_reproduction.old_suites_repeated===0&&author.checks===239&&author.passed===239&&author.failed===0&&author.results.every(x=>x.status==="PASS"));
ok("No provider/native/ref/Python action",eq(I.actions,{provider:0,archive:0,native:0,ref:0,python:0,ast:0}));
ok("Executed baseline authorship disclosed; current delta independent",I.authorship.baseline_author==="/root/zero_gap_review"&&I.authorship.component_author==="/root/strip_states_review"&&I.authorship.reviewer==="/root/zero_gap_review"&&I.authorship.old_proofs_repeated===0);
const fixed={controller:"75e29e5d682c5602c30a1350a1b6f6f58f2746bf",scope:"4cdd7d8206cc1c6694afe1f0a6f5851908c32c92",inactive_binding:"635d04cea23b0c8bd47294bd3f27db9e13aaff4f",source:"a0a22ca5f85f08e200d3601cc96a6758d24bb020",audit:"b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e"};
for(const[k,g]of Object.entries(fixed))ok("Frozen selected "+k,idx.selected[k].git_blob===g);
ok("Exactly12 full pairs and37 positioned stages/52 changes",eq(inv.counts,{pairs:12,derivations:3,literal_copies:5,creations:4,stages:37,positions:52})&&inv.pairs.length===12);
let stages=0,positions=0;
for(const p of inv.pairs){
let current=p.before;
if(!same(record(current),p.before_record))throw new Error("Before identity "+p.path);
for(const st of p.stages){
if(!same(record(current),st.before_record))throw new Error("Stage before "+st.label);
const ps=[...st.positions].sort((a,b)=>a.before_offset_utf16-b.before_offset_utf16);
let end=0,out="";
for(const z of ps){if(z.before_offset_utf16<end||current.slice(z.before_offset_utf16,z.before_offset_utf16+z.before.length)!==z.before||U.utf8Encode(current.slice(0,z.before_offset_utf16),U.LIMITS.logical_record_bytes).length!==z.before_offset_bytes)throw new Error("Forward span "+st.label);out+=current.slice(end,z.before_offset_utf16)+z.after;end=z.before_offset_utf16+z.before.length;}
out+=current.slice(end);
if(!same(record(out),st.after_record))throw new Error("Stage after "+st.label);
for(const z of ps)if(out.slice(z.after_offset_utf16,z.after_offset_utf16+z.after.length)!==z.after||U.utf8Encode(out.slice(0,z.after_offset_utf16),U.LIMITS.logical_record_bytes).length!==z.after_offset_bytes)throw new Error("After span "+st.label);
current=out;stages++;positions+=ps.length;}
ok("Full forward delta "+p.path,current===p.after&&current===F[p.path].body&&same(record(current),p.after_record));
for(const st of [...p.stages].reverse()){for(const z of [...st.positions].sort((a,b)=>b.after_offset_utf16-a.after_offset_utf16)){if(current.slice(z.after_offset_utf16,z.after_offset_utf16+z.after.length)!==z.after)throw new Error("Inverse span "+st.label);current=current.slice(0,z.after_offset_utf16)+z.before+current.slice(z.after_offset_utf16+z.after.length);}if(!same(record(current),st.before_record))throw new Error("Inverse record "+st.label);}
ok("Full inverse delta "+p.path,current===p.before);}
ok("Derived stages/positions exact",stages===37&&positions===52);
ok("Exactly five literal source/audit/helper copies",inv.pairs.filter(p=>p.stages.length===0&&p.before===p.after).length===5);
const beforeMap={"a0_core14.py":A.baseline.controller.body,"scope.json":A.baseline.scope.body,"run-binding.inactive.json":A.baseline.binding.body};
ok("Three changed originals are exact executed-baseline inputs",Object.entries(beforeMap).every(([p,v])=>inv.pairs.find(x=>x.path===p).before===v));
function cl(x){const st=x.indexOf("class CompactInput:");return x.slice(st,x.indexOf("\n\nclass ",st));}
ok("Entire CompactInput class unchanged",cl(code)===cl(old));
for(const n of ["local_module","pin","valid_pin","sha_record","exact_paths"])ok("Unchanged global helper "+n,fn(code,n,"")===fn(old,n,""));
for(const n of ["validate_parent_receipt","observed_compiler","export"])ok("Unchanged runtime method "+n,fn(code,n)===fn(old,n));
ok("Original checked_pin compatibility alias retained",code.includes("checked_pin = valid_pin")&&old.includes("checked_pin = valid_pin"));
const stable=["repository","branch","infrastructure","runtime","limits","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context","compact_producer","preparation_limits","future_compact_authority","future_current_execution","no_new_object_from_interoperability_required","whole_genuine_ledger_preserved","provider_requests_by_component","accepted_prefix_native_runs","helpers"];
ok("All nineteen unchanged scope fields literal in value",stable.length===19&&stable.every(k=>eq(s[k],os[k])));
ok("Only nine required scope fields differ",eq(Object.keys(s).filter(k=>!eq(s[k],os[k])).sort(),["schema","status","counts","targets","dependency_closure","paths","fixed_input_files","qualification","source_review_provenance"].sort()));
ok("Only five necessary inactive binding fields differ",eq(Object.keys(b).filter(k=>!eq(b[k],ob[k])).sort(),["schema","state","supplier_mode","controller_record","scope_record"].sort()));
const target=s.targets[0],source=F[target.source.path].body,audit=F[target.audit.path].body,owner=JSON.parse(A.owner.control358.body);
ok("One Foundation-only target without infrastructure",s.targets.length===1&&s.infrastructure.length===0&&eq(target.imports,["P196.Foundations.LychrelDigitSums"])&&s.dependency_closure.length===1);
ok("Source/audit remain exact owner-selected bytes",same(target.source,owner.selected.core)&&same(target.audit,owner.selected.core_audit)&&same(record(source),target.source)&&same(record(audit),target.audit));
ok("Module/path namespace separation exact",target.module==="P196.Direct196Overflow.AZeroMinimumWidthResidueCore"&&api.endpoint_namespace==="Direct196Overflow.AZeroMinimumWidthResidueCore"&&source.includes("\nnamespace "+api.endpoint_namespace+"\n")&&target.context_source===target.module.replaceAll(".","/")+".lean"&&target.context_object===target.module.replaceAll(".","/")+".olean");
ok("Source import and audit import exact",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports)&&eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[target.module]));
ok("Same two endpoints across source/audit/type/API",target.endpoints.length===2&&eq(target.source_axiom_endpoints,target.endpoints)&&eq(target.full_statements,api.full_statements)&&eq(types.headers,target.full_statements)&&eq(idx.full_endpoints,target.endpoints));
for(const st of target.full_statements){
ok("Literal public and full imported header "+st.endpoint,source.split(st.public_header+" := by").length===2&&audit.split(st.full_header+st.header_delimiter).length===2);
ok("Full seven explicit caller arguments "+st.endpoint,st.explicit_arguments===7&&st.argument_names.length===7&&st.full_call===st.endpoint+" "+st.argument_names.join(" ")&&audit.split(st.full_call).length===2);
ok("Exact source print and full audit print "+st.endpoint,source.split("#print axioms "+st.endpoint.split(".").pop()+"\n").length===2&&audit.split("#print axioms "+st.endpoint+"\n").length===2&&st.endpoint.startsWith(api.endpoint_namespace+".")&&!st.endpoint.startsWith("P196."));}
ok("No extra source or audit axiom print",[...source.matchAll(/^#print axioms /gm)].length===2&&[...audit.matchAll(/^#print axioms /gm)].length===2);
ok("No A0 prior native attempt or selected downstream caller",s.source_review_provenance.prior_A0_native_attempts===0&&target.source_native_acceptance===null&&!s.targets.some(x=>x.module==="P196.Direct196Overflow.AZeroMinimumWidthResidue"));
const expectedCounts={fresh_modules:1,new_full_endpoints:2,explicit_arguments:14,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:2,initial_context_files:62,final_context_objects:26,final_context_files:63,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0};
ok("Exact1/2/14/3 and25/60 to26/63 counts",eq(s.counts,expectedCounts)&&eq(api.counts,expectedCounts)&&eq(idx.scope,expectedCounts));
ok("Future target does not replace parent object or text",s.parent_contract.modules.length===25&&!s.parent_contract.modules.includes(target.module)&&Object.keys(s.parent_context).length===60&&!Object.hasOwn(s.parent_context,target.context_source)&&!Object.hasOwn(s.parent_context,target.context_object)&&!Object.hasOwn(s.parent_context,target.context_audit));
const dep=s.dependency_closure[0],dp=dep.module.replaceAll(".","/");
ok("Exact R95 Foundation source/object retained in parent60",same(dep.source,s.parent_context[dp+".lean"])&&same(dep.object,s.parent_context[dp+".olean"])&&dep.object.bytes===13922984&&dep.object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&same(dep.source,A.foundation.record));
ok("Strict4672-file R95 and allowed tools unchanged",s.runtime.regular_file_count===4672&&s.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&s.runtime.provider_requests===0&&s.runtime.tool_builds===0&&s.runtime.elan_installations===0);
const engine=F["helpers/standalone_gate.py"].body,exporter=F["helpers/export_stage_bytes.py"].body,runtime=F["helpers/exact_r95.py"].body;
for(const h of s.helpers)ok("Exact unchanged invoked helper "+h.path,same(record(F[h.path].body),h.record)&&inv.pairs.find(x=>x.path===h.path).before===F[h.path].body);
ok("Unchanged finite wall/CPU/audit/memory/threads",s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.per_audit_wall_seconds===60&&s.limits.cleanup_wall_seconds===3&&s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.default_stack_unchanged===true);
has("Strict compiler flags literal",engine,['FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]']);
has("Actual stdout version remains strict",fn(engine,"compiler_observation"),['stdout.decode("utf-8", errors="strict").strip() == self.scope["runtime"]["expected_version"]','"stderr_used_for_version": False']);
has("Inherited resource guard remains measured wall/childCPU",fn(engine,"remaining"),['self.limits["overall_wall_seconds"]','resource.getrusage(resource.RUSAGE_CHILDREN)','self.limits["overall_cpu_seconds"]','cpu_left >= 1']);
has("Inactive binding rejects unobserved authority",fn(code,"check_binding",""),['ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_A0_CORE14','RESTORE_ACCEPTED25_BUILD_A0_CORE14','binding["parent"] == spec["admitted_parent"]','ROOT_AUTHENTICATED_COMPACT25_CUSTODY','c["artifact_id"] != binding["parent"]["artifact_id"]']);
ok("Scope pin and loader counts agree",code.includes(JSON.stringify(norm(record(F["scope.json"].body))))) ;
has("Exact one-row two-endpoint load gate",fn(code,"load_spec",""),['len(spec["targets"]) == 1','[7, 7]','len(spec["targets"][0]["endpoints"]) == 2','"native_stages":3','"final_context_objects":26','"final_context_files":63']);
order("Prepare restores full parent before adding only fixed source/audit",fn(code,"prepare"),['self.validate_parent_receipt(receipt)','s["parent_context"]','for relative, expected in s["parent_context"].items():','len(self.objects) == 25 and len(self.context_fixed) == 35','len(self.parent_snapshot) == 60','for row in s["targets"]:','self.install(row["context_source"], source)','self.install(row["context_audit"], audit)','len(self.context_snapshot()) == 62','self.remaining()']);
has("New imports and full caller text checked before compiler",fn(code,"prepare"),['re.findall(r"(?m)^import (\\S+)$", source_text) == row["imports"]','source_text.count(statement["public_header"] + " := by") == 1','audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1','audit_text.count(statement["full_call"]) == 1','row["module"] not in self.objects','object_parent.is_dir() and not object_parent.is_symlink()']);
order("Only compile/replay/audit then final guards and acceptance",fn(code,"run"),['self.prepare()','self.observed_compiler("before-native")','for row in self.scope["targets"]:','for kind in ("compile", "replay", "audit"):','self.stage(number, kind, row, "NEW_SOURCE")','observations["compile"] == observations["audit"]','self.accepted[row["module"]]','self.observed_compiler("after-native")','self.protected_unchanged(full=True)','len(self.accepted) == 1','len(self.stage_records) == 3','self.remaining()','A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED']);
has("Fresh acceptance counts one object/two endpoints/full14",fn(code,"run"),['"fresh_module_count": 1, "fresh_full_endpoint_count": 2','"fresh_explicit_arguments": 14, "fresh_source_compilations": 1','"fresh_same_object_replays": 1','"fresh_full_imported_audits": 1','"final_context_objects": 26, "final_context_files": 63','"canonical_replay_key": None','"canonical_ledger_entries_added": 0']);
has("All parent object and context epochs preserved",fn(code,"run"),['all(self.objects[m] == old for m, old in self.parent_objects.items())','all(final[p] == old for p, old in self.parent_snapshot.items())']);
has("Same object replay/audit enforced by inherited stage",fn(engine,"stage"),['module not in self.objects','[str(self.checker), "-v", module]','expected_prints = row["source_axiom_endpoints"]','expected_prints = [s["endpoint"] for s in row["full_statements"]]','after == before, "Imported audit changed objects or source bytes"','after == before, "Official replay changed its object or imports"']);
has("Axiom parser follows exact endpoints without imposing module namespace",fn(engine,"observed_axioms",""),['set(values) == set(expected)','set(x) <= set(allowed)']);
has("Failure evidence cannot claim present partial object acceptance",fn(code,"close_receipt"),['FAILED_NO_FULL_A0_CORE14_ACCEPTANCE','"partial_object_presence_is_not_acceptance": True','"accepted_fresh_modules": self.accepted','"present_fresh_objects": partial','self.raw_exporter.collect_existing()']);
has("Preparation uses local exact compact carrier only",fn(code,"main",""),['prepared = CompactInput(spec, binding)','prepared.authenticate().materialize_runtime()','whole_current_carrier_custody=str(prepared.archive)','gate = AZeroCore','"native_processes": 0, "provider_requests_by_component": 0']);
ok("No N4 sidecar or cost override introduced",!code.includes("auxiliary-products")&&!code.includes("prior_native_cost")&&!Object.hasOwn(s,"prior_native_costs")&&s.infrastructure.length===0);
ok("No provider imports introduced",!/^import (?:urllib|requests|httpx)/m.test(code)&&s.provider_requests_by_component===0&&s.accepted_prefix_native_runs===0);
const nulls=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"];
ok("All current identities and paths still unbound",nulls.every(k=>b[k]===null)&&b.state==="INACTIVE_SOURCE_ONLY_A0_CORE14_FUTURE_COMPACT25_UNBOUND"&&s.future_compact_authority===null&&s.future_current_execution===null);
ok("No host or workflow supplied or activated",api.execution.host_included===false&&api.execution.workflow_included===false&&Object.values(idx.future).every(x=>x===null));
ok("Exact8 component input paths exist",closure.required_component_files===8&&closure.required_component_paths.length===8&&closure.required_component_paths.every(p=>Object.hasOwn(F,p))&&new Set(closure.required_component_paths).size===8);
ok("Closure contains only Foundation and new core",closure.project_source_nodes===2&&closure.project_import_edges===1&&eq(closure.source_graph.map(x=>x.module),[dep.module,target.module])&&closure.initial_context_files===62&&closure.final_context_files===63&&closure.final_objects===26);
const bodyMap={};for(const x of A.files)bodyMap[record(x.body).computed_git_blob]=x.body;for(const x of [A.inverse,I.author_input,I.author_verifier,I.author_checks,I.contract,I.author_review])bodyMap[record(x.body).computed_git_blob]=x.body;
ok("All18 publication leaves resolve to complete held originals",idx.publication.length===18&&idx.total_publication_files_including_index===19&&idx.publication.every(x=>typeof bodyMap[x.git_blob]==="string"&&same(record(bodyMap[x.git_blob]),x))&&new Set(idx.publication.map(x=>x.path)).size===18);
ok("No prior A0 attempt or accepted result fabricated",idx.prior_A0_native_attempts===0&&idx.native_processes===0&&idx.provider_requests===0&&idx.ref_actions===0&&idx.source_owner_reviews.status==="SOURCE_REVIEW_ONLY_UNCOMPILED");
return {schema:"p196-a0-core14-independent-checks-v1",status:"PASS_FOCUSED_COMPONENT_DELTA_NATIVE_PENDING",check_count:checks.length,checks,selected:idx.selected,counts:s.counts,inverse_counts:inv.counts,source_correction_required:false,author239_exact_once:true,unchanged_proof_suites_repeated:0,actions:I.actions,future_execution:null,actual_native_acceptance:null};
}
