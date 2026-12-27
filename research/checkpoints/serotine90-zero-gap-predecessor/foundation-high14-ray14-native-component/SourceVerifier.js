function verifyFoundationHighRay28ComponentSource(I,U) {
"use strict";
const checks=[];
function check(name,condition,detail){checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});}
function eq(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function pin(r){return {bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob};}
function ident(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
function recordOK(body,r){return eq(pin(ident(body)),pin(r));}
function count(s,t){return t? s.split(t).length-1:0;}
function section(text,name,indent=""){const pat=indent+"def "+name+"(",a=text.indexOf(pat);if(a<0)throw Error("Missing source section "+name);const c=[text.indexOf("\n"+indent+"def ",a+pat.length),text.indexOf("\nclass ",a+pat.length),text.indexOf("\ndef ",a+pat.length),text.indexOf("\nif __name__",a+pat.length)].filter(x=>x>=0);return text.slice(a,c.length?Math.min(...c):text.length);}
const pool=I.inverse.pool;
function file(r){const id=r.computed_git_blob||r.git_blob||r.body_ref||r;const f=pool[id];if(!f)throw Error("Missing whole pool body "+id);return f;}
function json(r){return JSON.parse(file(r).body);}
check("source-only input schema",I.schema==="p196-foundation-high-ray28-complete-source-check-input-v1"&&I.source_only===true);
check("all operation counts zero",Object.values(I.invocations).every(x=>x===0));
check("all current observations remain NULL",Object.values(I.current_observations).every(x=>x===null));
check("historical high103 and ray72 reused without rerun",eq(I.mathematical_source_authorities.independent_counts,{high14:103,ray14:72})&&I.mathematical_source_authorities.source_review_reruns===0);
check("consumer-author43 distinct from independent ray72",I.mathematical_source_authorities.other_ray_report_consumer_author_checks===43);
for(const [id,f] of Object.entries(pool)){const actual=ident(f.body);check("whole pool body "+id,recordOK(f.body,f.record)&&actual.computed_git_blob===id);}
check("complete inverse full identity",recordOK(JSON.stringify(I.inverse,null,2)+"\n",I.inverse_record));
let positionCount=0,stageCount=0;
for(const pair of I.inverse.pairs){
 let current=pair.before_ref?file(pair.before_ref).body:"";
 for(const [i,s] of pair.stages.entries()){
  stageCount++;
  check("inverse stage before "+pair.path+"/"+i,current===(s.before_ref?file(s.before_ref).body:""));
  const original=current;
  let lastBefore=-1,lastAfter=-1;
  for(const [j,p] of s.positions.entries()){
   positionCount++;
   check("inverse ordered exact removed span "+pair.path+"/"+i+"/"+j,Number.isSafeInteger(p.before_offset)&&Number.isSafeInteger(p.after_offset)&&p.before_offset>=0&&p.after_offset>=0&&p.before_offset>=lastBefore&&p.after_offset>=lastAfter&&original.slice(p.before_offset,p.before_offset+p.removed.length)===p.removed);
   lastBefore=p.before_offset+p.removed.length;lastAfter=p.after_offset+p.inserted.length;
  }
  for(const p of [...s.positions].reverse())current=current.slice(0,p.before_offset)+p.inserted+current.slice(p.before_offset+p.removed.length);
  const expected=s.after_ref?file(s.after_ref).body:"";
  check("inverse forward whole result "+pair.path+"/"+i,current===expected);
  let reverse=expected;
  for(const [j,p] of [...s.positions].reverse().entries()){
   check("inverse exact inserted span "+pair.path+"/"+i+"/"+j,reverse.slice(p.after_offset,p.after_offset+p.inserted.length)===p.inserted);
   reverse=reverse.slice(0,p.after_offset)+p.removed+reverse.slice(p.after_offset+p.inserted.length);
  }
  check("inverse reverse whole result "+pair.path+"/"+i,reverse===original);
 }
 check("inverse pair final "+pair.path,current===(pair.after_ref?file(pair.after_ref).body:""));
}
check("full inverse23 pairs33 stages98 positions",I.inverse.pairs.length===23&&stageCount===33&&positionCount===98&&eq(I.inverse.counts,{pairs:23,stages:33,positions:98,body_pool:39}));
check("inverse explicit offset units",I.inverse.offset_units==="ECMASCRIPT_UTF16_CODE_UNITS"&&I.inverse.complete_before_after_bodies===true&&I.inverse.selection_is_not_theorem_rewriting===true);
const C=file(I.selected.controller).body,S=json(I.selected.scope),A=json(I.selected.inactive),API=json(I.api.record);
const DC=file(I.donor.controller).body,DS=json(I.donor.scope),DA=json(I.donor.inactive);
const M=json(I.mathematical_source_authorities.target_metadata),H=json(I.mathematical_source_authorities.owner_packet);
const HP=json(I.mathematical_source_authorities.high14_peer),RP=json(I.mathematical_source_authorities.ray14_peer),FA=json(I.foundation_authority);
const named=Object.fromEntries(I.runtime_files.map(r=>[r.path,file(r.body_ref)]));
check("sixteen unique complete runtime rows",I.runtime_files.length===16&&Object.keys(named).length===16);
for(const r of I.runtime_files){check("runtime exact whole body "+r.path,recordOK(file(r.body_ref).body,r.record)&&r.body_ref===r.record.computed_git_blob);const p=I.inverse.pairs.find(p=>p.path===r.path);check("runtime selected by full inverse "+r.path,!!p&&p.after_ref===r.body_ref);}
check("no retired donor math sources selected",DS.fixed_input_files.every(r=>!named[r.path])&&!named["authority/ancestry3-handoff.original.json"]);
check("new component/controller exact",named["foundation_high_ray28.py"].record.computed_git_blob===I.selected.controller.computed_git_blob&&C.includes("class FoundationHighRay28(g.StandaloneGate):"));
check("selected scope constant",eq(pin(JSON.parse(C.match(/^SPEC = (.+)$/m)[1])),pin(I.selected.scope)));
check("literal counts constant",eq(JSON.parse(C.match(/^COUNTS = (.+)$/m)[1]),S.counts));
check("fixed inactive selected pins",eq(pin(A.controller_record),pin(I.selected.controller))&&eq(pin(A.scope_record),pin(I.selected.scope)));
check("current inactive schema and state",A.schema==="p196-foundation-high-ray28-run-binding-v1"&&A.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&A.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_HIGH_RAY28");
const nullFields=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"];
check("all14 current binding fields NULL",nullFields.every(k=>A[k]===null)&&Object.entries(A).filter(([k,v])=>v===null).length===14);
check("binding accepted/provider/prior zeros",A.provider_requests_by_component===0&&A.accepted_dependency_native_runs===0&&A.current_native_prior_attempts===0);
check("fixed scope future authority/copy/execution NULL",S.future_current_execution===null&&S.future_carrier_authority===null&&S.future_foundation_copy===null);
check("native class constructor complete",C.includes("def __init__(self, spec, spec_raw, binding, binding_raw):")&&C.includes("check_binding(binding, spec)")&&C.includes("super().__init__(spec, spec_raw, binding, binding_raw)"));
const loadSpec=section(C,"load_spec"),binding=section(C,"check_binding"),prep=section(C,"prepare","    "),run=section(C,"run","    "),close=section(C,"close_receipt","    "),handoff=section(C,"validate_source_handoff");
check("load_spec exact selected state applicability",loadSpec.includes('spec["status"] == "'+S.status+'"')&&loadSpec.includes('spec["schema"] == "'+S.schema+'"'));
check("active binding state distinct from inactive before any gate",binding.includes('binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_HIGH_RAY28"')&&binding.includes('binding["schema"] == "'+A.schema+'"')&&binding.includes('binding["supplier_mode"] == "'+A.supplier_mode+'"')&&A.state!=="ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_HIGH_RAY28");
for(const k of ["GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_JOB"])check("current binding environment guard "+k,binding.includes('os.environ.get("'+k+'")'));
check("three absolute materialization paths required",binding.includes('("input_root", "runtime_root", "whole_current_carrier_custody")')&&binding.includes('Path(binding[key]).is_absolute()'));
check("current carrier and genuine copy pins required",binding.includes('valid_pin(binding.get("current_carrier_record")')&&binding.includes('valid_pin(binding.get("foundation_copy_receipt_record")'));
check("historical Foundation authority binding exact",eq(A.foundation_authority,S.foundation_authority.record)&&eq(pin(A.foundation_authority),pin(I.foundation_authority)));
const expectedCounts={fresh_modules:2,new_full_endpoints:2,explicit_arguments:28,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:4,initial_context_objects:1,initial_context_files:6,final_context_objects:3,final_context_files:8,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:28,supplemental_explicit_arguments:0,full_audit_examples:2};
check("exact2/2/28/6 and strict1/2→1/6→3/8",eq(S.counts,expectedCounts));
check("no infrastructure and only two source targets",S.infrastructure.length===0&&S.targets.length===2);
check("parent Foundation source/object fixed",S.foundation.module==="P196.Foundations.LychrelDigitSums"&&pin(S.foundation.source).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(S.foundation.object).git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
check("exact two Foundation context paths",eq(S.foundation_context,{[S.foundation.context_source]:S.foundation.source,[S.foundation.context_object]:S.foundation.object}));
check("historical Foundation authority/source/runtime literal",eq(S.foundation,DS.foundation)&&eq(S.foundation_authority,DS.foundation_authority)&&eq(S.runtime,DS.runtime)&&eq(FA.runtime,S.runtime));
check("actual binary bodies not inserted into source input",!pool[pin(S.foundation.object).git_blob]&&!pool[S.exact_runtime_zip_record.git_blob]);
check("direct3 input contract",eq(API.direct_input_files,[...Object.keys(S.foundation_context).map(p=>"foundation-context/"+p),"foundation-copy.original.json"])&&prep.includes("exact_paths(self.inputs) == expected_inputs"));
check("strict context whitelist before and after target text install",prep.includes('set(self.parent_snapshot) == set(s["foundation_context"])')&&prep.includes("len(self.objects) == 1 and len(self.context_fixed) == 1")&&prep.includes('set(initial) == set(s["dependency_closure"]["initial_context_paths"])')&&prep.includes("len(initial) == 6 and len(self.objects) == 1"));
check("final strict context and six PASS stages",run.includes("len(self.accepted) == 2 and len(self.objects) == 3 and len(final) == 8")&&run.includes('len(self.stage_records) == 6 and all(r["status"] == "PASS"'));

check("owner handoff exact two modules/counts",H.schema==="p196-root370-two-foundation-high14-ray14-source-handoff-v1"&&H.status==="SOURCE_ONLY_UNCOMPILED"&&eq(H.scope,{fresh_modules:2,public_endpoints:2,explicit_arguments:28,strict_stages:6,order:S.targets.map(r=>r.module),accepted_dependencies_recompile:0}));
check("one-entry Foundation list matches actual handoff",eq(H.context,[{module:S.foundation.module,selected_source:pin(S.foundation.source).git_blob,accepted_object:pin(S.foundation.object).git_blob,copy_authority:pin(S.foundation_authority.record).git_blob}])&&handoff.includes('require(handoff["context"] == [{'));
check("owner current execution slots unbound",Object.values(H.native_bindings).every(x=>x===null));
check("original dabc target metadata preserved",pin(I.mathematical_source_authorities.target_metadata).git_blob==="dabc0c7392e310f913f9a3683edac1338ed3ef87"&&M.schema==="p196-root179-foundation-high-ray28-exact-target-selection-v1"&&M.status==="SOURCE_ONLY_NATIVE_UNRUN"&&eq(pin(M.source_packet),pin(I.mathematical_source_authorities.owner_packet)));
check("metadata exact total/full28 source-only",eq(M.counts,{fresh_modules:2,full_endpoints:2,explicit_arguments:28,source_compiles:2,same_object_replays:2,full_audits:2,native_stages:6})&&M.current_execution===null&&M.accepted_source_recompilations===0);
check("qualified raw-query distinction is operative",prep.includes('== row["source_query_tokens"]')&&!prep.includes('== row["source_print_names"]')&&handoff.includes('[row["module"] + "." + token for token in row["source_query_tokens"]]'));
function binderGroups(header){
 let start=header.startsWith("example")?"example".length:header.match(/^(?:theorem|lemma)\s+\S+/)[0].length;
 const out=[];
 while(start<header.length){
  while(/\s/.test(header[start]||"")&&start<header.length)start++;
  if(header[start]!=="(")break;
  const begin=++start;let depth=1;
  for(;start<header.length&&depth;start++){if(header[start]==="(")depth++;else if(header[start]===")")depth--;}
  if(depth)throw Error("Unbalanced binder");
  const inner=header.slice(begin,start-1),colon=inner.indexOf(":");
  if(colon<1)throw Error("Untyped binder");
  const names=inner.slice(0,colon).trim().split(/\s+/),type=inner.slice(colon+1).trim().replace(/\s+/g," ");
  out.push(...names.map(name=>({name,type})));
 }
 return out;
}
for(const [i,r] of S.targets.entries()){
 const original=H.modules[i],selected=M.targets[i],source=named[r.source.path].body,audit=named[r.audit.path].body;
 check("target literal metadata keys "+i,Object.keys(selected).every(k=>eq(r[k],selected[k])));
 check("top-level engine source pin "+i,eq(pin(r),pin(r.source)));
 check("literal whole source from handoff "+i,source===original.source.raw&&recordOK(source,r.source)&&eq(pin(original.source),pin(r.source)));
 check("literal whole audit from handoff "+i,audit===original.audit.raw&&recordOK(audit,r.audit)&&eq(pin(original.audit),pin(r.audit)));
 check("target source-only prior0 "+i,r.classification==="NEW_SOURCE"&&r.prior_native_attempts===0&&r.source_native_acceptance===null&&r.source_status==="SOURCE_ONLY_UNCOMPILED");
 check("Foundation-only imports "+i,eq([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),r.imports)&&eq(r.imports,["P196.Foundations.LychrelDigitSums"]));
 check("one complete imported module "+i,eq([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[r.module]));
 check("one source namespace "+i,eq([...source.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[r.module])&&eq([...source.matchAll(/^end (\S+)$/gm)].map(m=>m[1]),[r.module]));
 check("literal short source query tokens "+i,eq([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),r.source_query_tokens));
 check("qualified expected source/output names "+i,eq(r.source_query_tokens.map(t=>r.module+"."+t),r.source_print_names)&&eq(r.source_print_names,r.endpoints)&&eq(r.source_axiom_endpoints,r.endpoints));
 check("literal audit print names "+i,eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),r.audit_axiom_endpoints)&&eq(r.audit_axiom_endpoints,r.endpoints));
 check("no proof escapes in selected fixed bodies "+i,!/\b(?:sorry|admit)\b/.test(source)&&!/\b(?:sorry|admit)\b/.test(audit)&&!/^\s*(?:axiom|unsafe)\b/m.test(source)&&!/^\s*(?:axiom|unsafe)\b/m.test(audit));
 check("one source query/full audit with no supplemental "+i,r.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&r.full_statements.length===1&&r.endpoints.length===1&&r.supplemental_statements.length===0&&r.audit_examples===1&&eq(r.audit_example_arities,[14])&&r.primary_explicit_arguments===14&&r.supplemental_explicit_arguments===0&&r.audit_explicit_arguments===14);
 check("exact one audit example "+i,[...audit.matchAll(/^example(?:\s|$)/gm)].length===1);
 for(const [j,st] of r.full_statements.entries()){
  check("literal complete public header "+i+"/"+j,count(source,st.public_header+" := by")===1);
  check("literal complete imported audit block "+i+"/"+j,count(audit,st.full_block)===1&&count(audit,st.full_header+st.header_delimiter)===1&&st.header_delimiter===" := by\n");
  check("literal complete full14 call "+i+"/"+j,count(audit,st.full_call)===1&&eq(st.full_call.split(/\s+/),[st.endpoint,...st.argument_names])&&st.argument_names.length===14&&st.explicit_arguments===14);
  const publicBinders=binderGroups(st.public_header),auditBinders=binderGroups(st.full_header);
  check("full source fourteen binder metadata "+i+"/"+j,eq(publicBinders,st.arguments));
  check("full audit fourteen binder metadata "+i+"/"+j,eq(auditBinders,st.arguments));
  for(const [n,arg] of st.arguments.entries()){
   check("typed source and audit argument "+i+"/"+j+"/"+n,publicBinders[n].name===arg.name&&publicBinders[n].type===arg.type&&eq(publicBinders[n],auditBinders[n])&&st.argument_names[n]===arg.name);
  }
  check("owner interface complete header/name/arity "+i+"/"+j,original.interfaces[j].arity===14&&eq(original.interfaces[j].arguments,st.argument_names)&&original.interfaces[j].header.trimEnd()===st.public_header);
 }
 check("source authority exact owner packet "+i,eq(pin(r.source_handoff),pin(I.mathematical_source_authorities.owner_packet)));
 check("independent source role explicit "+i,r.source_independent_review.candidate_source===pin(r.source).git_blob&&r.source_independent_review.candidate_audit===pin(r.audit).git_blob);
}
check("high independent103 whole source/audit join",HP.schema==="p196-independent-high-older-following-review-v1"&&HP.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&HP.summary.checks===103&&HP.summary.native===0&&eq(pin(HP.candidate.source),pin(S.targets[0].source))&&eq(pin(HP.candidate.audit),pin(S.targets[0].audit)));
check("ray independent72 distinguished from author43",RP.schema==="p196-high-matched-ray-closure-review-v1"&&RP.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&eq(RP.counts,{consumer_author:43,ray_independent_source:72})&&eq(pin(RP.ray_source),pin(S.targets[1].source))&&eq(pin(RP.ray_audit),pin(S.targets[1].audit)));
check("runtime source gate authenticates both source peers",handoff.includes('high_peer["summary"]["checks"] == 103')&&handoff.includes('ray_peer["counts"] == {"consumer_author": 43, "ray_independent_source": 72}')&&prep.includes("validate_source_handoff(s, handoff, metadata, high_peer, ray_peer)"));
check("each supplied authority read and protected",prep.includes('for row in s["authority_files"]:')&&prep.includes('self.protected_inputs)')&&S.authority_files.length===7);
for(const row of S.authority_files)check("authority identity "+row.path,!!named[row.path]&&eq(pin(named[row.path].record),pin(row.record)));
const root=JSON.parse(named["authority/admitted25-root.original.json"].body),peer=JSON.parse(named["authority/admitted25-peer.original.json"].body);
check("historical Foundation root/peer schemas unchanged",root.schema==="p196-root179-original317-scoped-native-admission-v1"&&root.status==="ROOT_SCOPED_NATIVE_ACCEPTANCE"&&peer.schema==="p196-original317-independent-native-review-v1"&&peer.status==="PASS_SCOPED_NATIVE4_FULL5_69");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])check("historical Foundation authority execution "+k,root[k]===FA.admitted_parent[k]&&peer.original_execution[k]===FA.admitted_parent[k]);
for(const [p,r] of Object.entries(S.foundation_context))check("historical Foundation exact accepted pair "+p,eq(pin(root.retained_context[p]),pin(r))&&eq(pin(peer.final60_context[p]),pin(r)));
check("historical complete60/table25 verified but never copied wholesale",Object.keys(root.retained_context).length===60&&Object.keys(peer.final25_objects).length===25&&eq(pin(peer.final25_objects[S.foundation.module]),pin(S.foundation.object))&&root.canonical_ledger_written===false&&S.source_control.no_whole25_or31_context_restoration===true);
check("Foundation old authority schema retained literally",FA.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&prep.includes('authority["schema"] == "'+FA.schema+'"'));
check("source cohort does not require ancestry/prefix9/uniform",eq(S.dependency_closure.nodes,[S.foundation.module,...S.targets.map(r=>r.module)])&&eq(S.dependency_closure.edges,S.targets.map(r=>({from:r.module,to:S.foundation.module})))&&S.dependency_closure.old_native_stages===0);
check("initial and final strict closure path sets",eq(S.dependency_closure.initial_context_paths,[...Object.keys(S.foundation_context),...S.targets.flatMap(r=>[r.context_source,r.context_audit])])&&eq(S.dependency_closure.final_object_paths,[S.foundation.context_object,...S.targets.map(r=>r.context_object)]));
for(const r of S.fixed_input_files)check("all four exact fixed texts selected "+r.path,!!named[r.path]&&eq(pin(named[r.path].record),pin(r)));
check("fixed input texts exactly four",S.fixed_input_files.length===4);

const copyKeys=["schema","status","source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","current_carrier_record","historical_compact_record","foundation_authority","copied_files","current_runtime_archive_record","runtime_manifest_sha256","runtime_regular_file_count","current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated","project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","historical_archive_extractions","current_native_prior_attempts","native_acceptance_claimed"];
check("exact30 current copy keys",eq(S.foundation_copy_contract.required_fields,copyKeys)&&new Set(copyKeys).size===30&&prep.includes('set(copy) == set(s["foundation_copy_contract"]["required_fields"])'));
check("copy schema/status actually selected",prep.includes('copy["schema"] == "'+S.foundation_copy_contract.schema+'"')&&prep.includes('copy["status"] == "'+S.foundation_copy_contract.status+'"'));
check("current copy joins all five execution fields and two source reviews",prep.includes('("source_commit", "base_commit", "run_id", "job_id", "attempt",\n                    "root_input_review", "current_host_source_review")')&&prep.includes('require(copy[key] == b[key]'));
for(const k of ["current_carrier_record","historical_compact_record","foundation_authority","copied_files","current_runtime_archive_record","runtime_manifest_sha256","runtime_regular_file_count"])check("current copy operative identity "+k,prep.includes('copy["'+k+'"]'));
for(const k of ["current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated"])check("current direct authentication true "+k,prep.includes('copy["'+k+'"] is True'));
for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","historical_archive_extractions","current_native_prior_attempts"])check("copy-only zero "+k,prep.includes('copy["'+k+'"] == 0'));
check("current pair1/2 and no new acceptance claimed",prep.includes('copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2')&&prep.includes('copy["native_acceptance_claimed"] is False'));
check("compact remains only historical identity, no missing-byte claim",prep.includes('copy["historical_compact_record"]')&&!prep.includes('copy["compact_fully_authenticated"]')&&!prep.includes('copy["compact_record"]')&&S.source_control.historical_compact_reference_only===true);
check("exact runtime ZIP current record",eq(S.exact_runtime_zip_record,{bytes:563141676,sha256:"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",git_blob:"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"}));
check("same4672 R95 exact manifest and two compiler identities",S.runtime.regular_file_count===4672&&S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&eq(S.runtime,DS.runtime));
check("runtime and actual physical whole carrier registered",prep.includes('self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)), carrier.name)')&&prep.includes('self.carrier_record = g.file_record(self.carrier_path, s["limits"]["carrier_max_bytes"])')&&prep.includes('g.runtime_inventory(s, self.runtime)'));
check("current copies read as exact protected bytes",prep.includes('g.read_pinned(self.inputs, s["paths"]["foundation_copy_receipt"]')&&prep.includes('g.read_pinned(self.inputs, s["paths"]["foundation_context"] + "/" + relative')&&prep.includes('self.protected_unchanged(full=True)'));
check("both prior/cumulative budgets fixed",eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}));
check("finite nominal resource envelope literal",eq(S.limits,DS.limits)&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.default_stack_unchanged===true);
check("one1200 cumulative group limits every file",eq(section(C,"remaining","    ").replaceAll("HighRay28","Ancestry3"),section(DC,"remaining","    ")));
check("exact measured-cost method unchanged prior0",section(C,"measured_costs","    ")===section(DC,"measured_costs","    "));
check("compiler observations wrapper unchanged",section(C,"observed_compiler","    ")===section(DC,"observed_compiler","    "));
check("strict serial compile/replay/audit and no accepted Foundation run",run.includes('for row in self.scope["targets"]:')&&run.includes('for kind in ("compile", "replay", "audit"):')&&run.includes('self.stage(number, kind, row, "NEW_SOURCE")')&&S.targets.every(r=>r.module!==S.foundation.module));
check("both compiler phases order preserved",run.indexOf('self.observed_compiler("before-native")')<run.indexOf('for row in self.scope["targets"]')&&run.indexOf('self.observed_compiler("after-native")')>run.indexOf('self.accepted[row["module"]] ='));
check("same source versus full-audit axiom sets",run.includes('require(observations["compile"] == observations["audit"]')&&eq(S.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
check("all public types and full14 counts in accepted records",run.includes('"full_statements": row["full_statements"]')&&run.includes('"source_observed_axioms": observations["compile"]')&&run.includes('"observed_axioms": observations["audit"]'));
check("Foundation full epoch and object unchanged after both triples",run.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&run.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
check("success exact full28 receipt",run.includes('"fresh_module_count": 2, "fresh_full_endpoint_count": 2')&&run.includes('"fresh_explicit_arguments": 28, "fresh_primary_explicit_arguments": 28')&&run.includes('"fresh_full_imported_audits": 2')&&run.includes('"final_context_objects": 3, "final_context_files": 8'));
check("no partial batch success",close.includes('"partial_object_presence_is_not_acceptance": True')&&close.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None')&&close.includes('"FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE"')&&S.output_contract.partial_batch_success===false);
check("failure exact originals are always attempted in finally",run.includes('finally:\n                    self.export("stage", name)')&&close.includes('self.export("required", "attempt-result.json")')&&C.includes('finally:\n        if gate is not None:\n            gate.close_receipt(failure)'));
check("no ledger or universal proof credit",run.includes('"canonical_ledger_written": False')&&run.includes('"canonical_ledger_entries_added": 0')&&run.includes('"Only these two exact full14 endpoints; no universal P196 conclusion."'));
const g=named["helpers/standalone_gate.py"].body,x=named["helpers/export_stage_bytes.py"].body;
check("literal inherited engine c7b3",pin(named["helpers/standalone_gate.py"].record).git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
check("literal inherited exporter690777",pin(named["helpers/export_stage_bytes.py"].record).git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
check("helper local identity loader unchanged",section(C,"local_module").split("\ng = local_module")[0]===section(DC,"local_module").split("\ng = local_module")[0]);
check("byte projection helpers unchanged",section(C,"pin")===section(DC,"pin")&&section(C,"valid_pin")===section(DC,"valid_pin"));
check("source engine pin parser has required top-level fields",section(g,"source_pin").includes('row["bytes"]')&&section(g,"source_pin").includes('row["git_blob"]'));
check("engine refuses an existing object compile",section(g,"stage","    ").includes('require(module not in self.objects, "Refusing to compile an existing object")'));
check("engine validates official replay object epoch",section(g,"stage","    ").includes('command = [str(self.checker), "-v", module]')&&section(g,"stage","    ").includes('require(after == before, "Official replay changed its object or imports")'));
check("engine full audit object epoch unchanged",section(g,"stage","    ").includes('require(after == before, "Imported audit changed objects or source bytes")'));
check("engine parses both source streams with permitted axioms",section(g,"stage","    ").includes('observed_axioms(stdout + b"\\n" + stderr, expected_prints')&&section(g,"stage","    ").includes('self.scope["allowed_axioms"]'));
check("whole physical carrier protection uses independent inherited branch",section(g,"protected_unchanged","    ").includes('if self.carrier_path is not None:')&&section(g,"protected_unchanged","    ").includes('"Whole carrier changed"'));
check("native exact no-network local imports",!/\b(?:requests|urllib|httpx|subprocess\.run)\b/.test(C)&&C.includes('g = local_module')&&C.includes('x = local_module'));
const compiler=["before-native","after-native"].flatMap(phase=>[...["started.json","process-result.json","stdout.bin","stderr.bin"].map(t=>"stages/compiler-"+phase+"/"+t),"compiler-"+phase+".json"]);
const prefixes=["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"];
const stages=prefixes.flatMap(name=>[...["started.json","process-result.json","stdout.bin","stderr.bin"].map(t=>"stages/"+name+"/"+t),"stage-inputs/"+name+".json","stage-results/"+name+".json"]);
const extras=["foundation-high-ray28-foundation-validation.json","foundation-high-ray28-acceptance.json","attempt-result.json"],expectedMembers=[...compiler,...stages,...extras];
check("success raw membership exactly49 unique",expectedMembers.length===49&&new Set(expectedMembers).size===49&&eq(API.output.native_raw_members,expectedMembers));
check("source scope raw49/member stages exactly selected",S.output_contract.success_raw_members===49&&eq(S.output_contract.native_stage_prefixes,prefixes)&&eq(S.output_contract.extra_native_members,extras));
for(const n of extras)check("required extra native original emitted "+n,C.includes('self.export("required", "'+n+'")'));
check("fixed raw exporter file/chunk/time bounds",S.exporter_limits.raw_export_max_files===49&&S.exporter_limits.raw_export_chunk_bytes===32768&&S.exporter_limits.raw_export_wall_seconds===60&&S.exporter_limits.raw_export_stream_max_bytes===16777216);
check("same generic native protocol no new implementation",x.includes("ORIGINAL18_NATIVE_RAW_BEGIN")&&x.includes("ORIGINAL18_NATIVE_RAW_CHUNK")&&x.includes("ORIGINAL18_NATIVE_RAW_COMPLETE")&&API.output.raw_protocol==="ORIGINAL18_NATIVE_RAW");
check("success close requires complete49 and no missing files",close.includes("len(self.raw_exporter.completed) == 49")&&close.includes("not self.export_errors and not self.raw_exporter.missing_members"));
for(const [k,v] of Object.entries({validation_schema:"p196-foundation-high-ray28-foundation-validation-v1",acceptance_schema:"p196-foundation-high-ray28-scoped-acceptance-v1",attempt_schema:"p196-foundation-high-ray28-attempt-v1",acceptance_status:"HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED",failure_status:"FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE",attempt_marker:"FOUNDATION_HIGH_RAY28_ATTEMPT",failure_marker:"FOUNDATION_HIGH_RAY28_FAILURE"}))check("output contract literal "+k,API.output[k]===v&&C.includes(v));
check("two external binding/copy originals stay outside native49",API.output.separate_host_originals.length===2&&API.output.separate_host_originals.every(n=>!expectedMembers.includes(n))&&S.output_contract.separate_host_originals_added_to_native===false&&API.output.separate_host_prefix===null&&API.output.separate_host_transfer_ids===null);
check("API selected pins exact",eq(API.selected,I.selected)&&eq(API.copy_contract,S.foundation_copy_contract)&&eq(API.binding.keys,Object.keys(A))&&eq(API.binding.current_null_fields,nullFields));
check("API current evidence all NULL",API.current_carrier===null&&API.current_runtime_materialization===null&&API.current_foundation_copy===null&&API.current_execution===null&&API.current_output===null);
const correction=json(I.preflight_correction.record);
check("two authored preflight shape corrections retained",correction.items.length===2&&correction.findings.length===2&&correction.native_invocations===0&&correction.source_gate_invocations_before_correction===0&&correction.mathematical_source_changes===0&&correction.audit_source_changes===0);
for(const item of correction.items){check("whole corrected before "+item.role,recordOK(item.before.body,item.before.record));check("whole corrected after "+item.role,recordOK(item.after.body,item.after.record));}
check("corrected context-list source is selected",C.includes('require(handoff["context"] == [{')&&!C.includes('handoff["context"]["module"]'));
check("comment axiom word no longer rejected as declaration",C.includes('r"(?m)^\\s*(?:axiom|unsafe)\\b"')&&!C.includes('r"\\b(?:sorry|admit|axiom|unsafe)\\b"'));
function lexicalBalance(code){
 const stack=[],pairs={")":"(","]":"[","}":"{"};let i=0,quote=null,triple=false;
 for(;i<code.length;i++){
  const c=code[i];
  if(quote){if(c==="\\"){i++;continue;}if(triple){if(code.slice(i,i+3)===quote.repeat(3)){quote=null;triple=false;i+=2;}}else if(c===quote)quote=null;continue;}
  if(c==="#"){while(i<code.length&&code[i]!=="\n")i++;continue;}
  if(c==="'"||c==='"'){quote=c;triple=code.slice(i,i+3)===c.repeat(3);if(triple)i+=2;continue;}
  if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(stack.pop()!==pairs[c])return false;}
 }
 return !quote&&stack.length===0;
}
check("selected Python lexical bracket/string balance source-only",lexicalBalance(C));
check("selected Python indentation has no tabs",!C.split("\n").some(l=>/^\s*\t/.test(l)));
check("component main path fully bound before construction",C.includes('require(len(sys.argv) == 2, "Usage: foundation_high_ray28.py /absolute/root-bound-run-binding.json")')&&C.includes('gate = FoundationHighRay28(spec, spec_raw, binding, binding_raw)'));
const failures=checks.filter(c=>!c.pass);
return {
 schema:"p196-foundation-high-ray28-author-source-checks-v1",
 status:failures.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_DATA_INVERSE_NATIVE_UNRUN",
 checks_count:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,
 selected:I.selected,counts:S.counts,inverse_counts:I.inverse.counts,
 prior_native_costs:S.prior_native_costs,native_group_caps:S.native_group_caps,
 source_query_semantics:"Short literal source directives and qualified observed endpoint names are separate exact contracts.",
 source_review_reexecutions:0,mathematical_source_changes:0,audit_source_changes:0,
 invocations:{python:0,lean:0,native:0,actual_reader:0,decoder:0,fixture:0,provider:0,refs:0,historical_gates:0},
 proof_acceptance:false,current_execution:null,
 qualification:"Only the new complete source/data/inverse is checked. Lexical balance is not Python execution or compilation. Existing mathematical and native reviews are authenticated, not rerun."
};
}

