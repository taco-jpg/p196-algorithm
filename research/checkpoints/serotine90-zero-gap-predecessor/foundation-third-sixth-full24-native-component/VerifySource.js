function verifyFoundationThirdSixthFull24Component(input,U) {
  "use strict";
  const checks=[];
  function check(name,value,detail){if(!value)throw new Error("Full24 source check failed: "+name);checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
  const norm=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function identity(raw){const r=U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));return norm(r);}
  function authenticate(row,label){check(label+" complete body",row&&typeof row.raw==="string");check(label+" exact whole identity",same(identity(row.raw),norm(row.record)));return row.raw;}
  const count=(text,part)=>text.split(part).length-1;
  const endpoint="P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction.third_sixth_history_impossible";
  const module="P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction";
  check("Source-only complete input schema",input.schema==="p196-foundation-third-sixth-full24-source-review-input-v1");
  check("No actual execution/output fixture",input.current_carrier===null&&input.current_execution===null&&input.current_native_outputs===null&&input.current_admission===null);
  check("No original/provider/native/ref/source-suite actions",Object.values(input.actions).every(x=>x===0));
  authenticate(input.utility,"Shared byte utility");
  check("Established utility identity",input.utility.record.git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const baselineIndex=JSON.parse(authenticate(input.baseline.index,"K1 baseline index"));
  const baselinePeer=JSON.parse(authenticate(input.baseline.peer,"K1 baseline peer"));
  check("Exact baseline index and peer",input.baseline.index.record.git_blob==="f69953e7f186eef2fc28cb6b211e19e6927b6b09"&&input.baseline.peer.record.git_blob==="31a25acada1081f89f2cddfdc1fcc957848cc3c9");
  check("Established136 peer reused without execution",baselinePeer.independent_checks===136||baselinePeer.independent_checks?.passed===136||baselinePeer.independent_checks?.count===136);
  for(const[p,f]of Object.entries(input.baseline.files))authenticate(f,"Baseline "+p);
  authenticate(input.baseline.foundation,"Complete Foundation source");
  check("Exactly ten baseline runtime bodies",Object.keys(input.baseline.files).length===10);
  const old=JSON.parse(input.baseline.files["scope.json"].raw),oldBinding=JSON.parse(input.baseline.files["run-binding.inactive.json"].raw),oldController=input.baseline.files["k1_foundation_pair.py"].raw;
  check("Selected exact K1 implementation baseline",input.baseline.files["k1_foundation_pair.py"].record.git_blob==="12952f07e3a5a2541d7d2dfe8bbd9d6462f132e0"&&input.baseline.files["scope.json"].record.git_blob==="930966e67d3444a5660594e38f250dda55babda5"&&input.baseline.files["run-binding.inactive.json"].record.git_blob==="b1de7acf3656769b60cdbe06328c5c428cd47fb2");
  for(const[k,f]of Object.entries(input.authority))authenticate(f,"Source authority "+k);
  const handoff=JSON.parse(input.authority.handoff.raw),review=JSON.parse(input.authority.review.raw),reproduction=JSON.parse(input.authority.reproduction.raw),availability=JSON.parse(input.authority.availability.raw);
  check("Pinned generic handoff",input.authority.handoff.record.git_blob==="b0a5948110fa4495ae30667c25ec6119b87a953a");
  check("Prior full source review is289 with14 findings",review.passed===289&&review.findings.length===14&&review.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
  check("Prior source review and reproduction exact identities",input.authority.review.record.git_blob==="2519e0d7eb74d2e9028596f25c424a9fba3cce37"&&input.authority.reproduction.record.git_blob==="8c44d1edd414efcffa13af36ef39fa6985e399da");
  check("No prior source suite or reproduction repeated",input.prior_suites_reexecuted===0&&input.prior_review_reproductions_reexecuted===0);
  const files=input.files;
  check("Exactly eight selected runtime files",Object.keys(files).length===8);
  for(const[p,f]of Object.entries(files))authenticate(f,"Selected "+p);
  const s=JSON.parse(files["scope.json"].raw),b=JSON.parse(files["run-binding.inactive.json"].raw),c=files["third_sixth_full24.py"].raw;
  for(const[p,f]of Object.entries(input.metadata))authenticate(f,"Metadata "+p);
  const api=JSON.parse(input.metadata["API.json"].raw),types=JSON.parse(input.metadata["FullTypes.json"].raw),closure=JSON.parse(input.metadata["ReadClosure.json"].raw),contract=JSON.parse(input.metadata["Contract.json"].raw);
  const expectedCounts={fresh_modules:1,new_full_endpoints:1,explicit_arguments:24,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:2,initial_context_files:62,final_context_objects:26,final_context_files:63,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:24,supplemental_explicit_arguments:0,full_audit_examples:1};
  check("Exact1/1/24/3 and25/60 to26/63 counts",same(s.counts,expectedCounts)&&same(api.counts,expectedCounts)&&same(contract.counts,expectedCounts));
  check("One selected target and no infrastructure",s.targets.length===1&&s.infrastructure.length===0);
  const t=s.targets[0],st=t.full_statements[0],source=files[t.source.path].raw,audit=files[t.audit.path].raw;
  check("Exact module and P196-qualified endpoint",t.module===module&&same(t.endpoints,[endpoint])&&api.endpoint===endpoint&&types.endpoint===endpoint);
  check("Generic source byte pin unchanged",files[t.source.path].record.git_blob==="e8ce32de39cc2be83fc6b2aee7b1b8cb44fce645"&&same(norm(t.source),norm(files[t.source.path].record)));
  check("Imported audit byte pin unchanged",files[t.audit.path].record.git_blob==="a5e3ce7fd060a1c1b2ef0d94e728ec7b52899591"&&same(norm(t.audit),norm(files[t.audit.path].record)));
  check("Source review binds these exact generic bytes",same(norm(review.source_pins.generic_source),norm(t.source))&&same(norm(review.source_pins.generic_audit),norm(t.audit)));
  check("No actual24 adapter target",handoff.native_scope.actual24_adapter_excluded===true&&t.module===handoff.module&&s.source_control.actual24_adapter_included===false&&!Object.keys(files).some(p=>p.includes("Actual24")));
  check("Source imports exactly Foundation",same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&same(t.imports,["P196.Foundations.LychrelDigitSums"]));
  check("Audit imports exact selected generic",same([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[module]));
  check("Exact single local source print",same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),["third_sixth_history_impossible"])&&same(t.source_print_names,["third_sixth_history_impossible"]));
  check("Exact single fully qualified audit print",same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),[endpoint])&&same(t.audit_axiom_endpoints,[endpoint]));
  check("Source print namespace is literal",count(source,"\nnamespace "+module+"\n")===1&&count(source,"\nend "+module)===1&&t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&same(t.source_axiom_endpoints,[endpoint]));
  check("One full24 statement and empty supplemental list",t.full_statements.length===1&&same(t.supplemental_statements,[])&&t.audit_examples===1&&same(t.audit_example_arities,[24])&&st.explicit_arguments===24);
  const names=["x","w","v","s","P","Q","hx","hw","hv","hs","hroom","hwidth","hxg","hwng","hvng","hsng","hxw","hwv","hvs","hsm5","hwp","hvp","hsp","hxlast"];
  check("All24 caller names retained",same(st.argument_names,names)&&same(handoff.public_argument_names,names)&&same(types.public_argument_names,names));
  check("Exact whole public source header",count(source,st.public_header+" := by")===1&&st.public_header.startsWith("theorem third_sixth_history_impossible\n"));
  check("Exact whole imported full header",count(audit,st.full_header+st.header_delimiter)===1&&st.header_delimiter===" := by\n"&&st.full_header===st.public_header.replace("theorem third_sixth_history_impossible","example"));
  check("Exact full24 multiline call",count(audit,st.full_call)===1&&st.full_call.replace(/\s+/g," ")==="exact "+endpoint+" "+names.join(" "));
  check("Whole unchanged full audit block",count(audit,st.full_block)===1&&st.full_block===st.full_header+" := by\n  "+st.full_call+"\n"&&([...audit.matchAll(/^example(?:\s|$)/gm)]).length===1);
  const header=st.public_header.slice(st.public_header.indexOf("\n"));let depth=0,start=-1;const binders=[];
  for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth===0)start=i;depth++;}else if(header[i]===")"){depth--;check("Caller parentheses depth at"+i,depth>=0);if(depth===0)binders.push(header.slice(start,i+1));}}
  check("Complete caller binder balance",depth===0);
  const binderNames=binders.flatMap(x=>x.slice(1,-1).split(":")[0].trim().split(/\s+/));
  check("Parsed24 explicit arguments",same(binderNames,names)&&binderNames.length===24);
  check("All binder types match original handoff",same(binders.map(x=>x.replace(/\s+/g," ")),handoff.complete_public_binders.map(x=>x.replace(/\s+/g," ")))&&same(st.complete_public_binders,handoff.complete_public_binders));
  check("Literal False conclusion",st.public_header.endsWith(": False")&&st.complete_public_result==="False"&&types.complete_public_result==="False");
  check("No type or API weakening",types.public_header===st.public_header&&types.full_imported_header===st.full_header&&types.full_imported_call===st.full_call&&same(api.full_statements,t.full_statements));
  check("Both actual original24 lists and final alternative present",st.public_header.includes("[1,6,8,5,6,13]")&&st.public_header.includes("[2,12,16,10,13,6]")&&st.public_header.includes("[5,5,14,2,7,13]")&&st.public_header.includes("(hxlast : x 5 = 18 ∨ (x 4 = 4 ∧ x 5 = 9))"));
  for(const key of["repository","branch","infrastructure","runtime","limits","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context","dependency_closure","compact_producer","preparation_limits","future_compact_authority","future_current_execution","no_new_object_from_interoperability_required","whole_genuine_ledger_preserved","provider_requests_by_component","accepted_prefix_native_runs","helpers"])check("Inherited scope unchanged "+key,same(s[key],old[key]));
  for(const p of["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"])check("Literal helper "+p,files[p].raw===input.baseline.files[p].raw);
  check("Exact helper pins",same(s.helpers.map(x=>x.record.git_blob),["c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","690777b2d99c3ea6284581dbe5f4f1c423d58e91","9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"]));
  check("Source-level heartbeats/depth remain frozen",source.includes("set_option maxRecDepth 100000\n")&&source.includes("set_option maxHeartbeats 4000000\n")&&source.includes("set_option autoImplicit false\n"));
  check("Only two fixed source/audit inputs",same(s.fixed_input_files,[{path:t.source.path,record:norm(t.source)},{path:t.audit.path,record:norm(t.audit)}]));
  check("Foundation exact source/object no interchangeability claim",s.dependency_closure[0].source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&s.dependency_closure[0].object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&same(norm(availability.original_final_context_records["P196/Foundations/LychrelDigitSums.olean"]),norm(s.dependency_closure[0].object)));
  check("Whole Foundation body matches pinned source",same(identity(input.baseline.foundation.raw),norm(s.dependency_closure[0].source)));
  check("Exact complete two-node one-edge project closure",closure.project_source_nodes===2&&closure.project_import_edges===1&&same(closure.topological_project_order,["P196.Foundations.LychrelDigitSums",module])&&same(closure.compile_modules,[module]));
  check("Complete runtime read closure",same(closure.required_component_paths,Object.keys(files))&&closure.component_files===8&&closure.future_host===null&&closure.future_current_carrier===null);
  check("No inherited K1 proof approval in current provenance",s.source_control.independent_review.git_blob===input.authority.review.record.git_blob&&s.source_control.independent_reproduction.git_blob===input.authority.reproduction.record.git_blob&&!Object.hasOwn(s.source_control,"combined_audit_receipt")&&!c.includes("1b779ad29abf67e028ef493e558e068e2ae7811e"));
  check("Prior costs exactly zero and group caps1200",same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
  check("Unchanged1800 aggregate/8GiB/oneCPU and60audit",s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.per_audit_wall_seconds===60);
  const cap=`    def remaining(self):
        wall, cpu = super().remaining()
        caps = self.scope["native_group_caps"]
        wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))
        cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))
        require(wall > 0, "Full24 cumulative wall budget exhausted")
        require(cpu >= 1, "Full24 cumulative CPU budget exhausted")
        return wall, cpu
`;
  check("Native cap uses inherited measured allowances",count(c,cap)===1&&c.indexOf(cap)>c.indexOf("class ThirdSixthFull24"));
  check("No provider acquisition path added",!/\burllib\b|\brequests\.|download_workflow_artifact|api\.github\.com/.test(c));
  check("Entire compact input/runtime restoration class unchanged",c.slice(c.indexOf("class CompactInput:"),c.indexOf("class ThirdSixthFull24("))===oldController.slice(oldController.indexOf("class CompactInput:"),oldController.indexOf("class KOneFoundationPair(")));
  const fromTo=(s,a,z)=>s.slice(s.indexOf(a),s.indexOf(z,s.indexOf(a)));
  check("Complete accepted-parent validator unchanged",fromTo(c,"    def validate_parent_receipt(","    def prepare(")===fromTo(oldController,"    def validate_parent_receipt(","    def prepare("));
  check("Compiler observation/export method unchanged",fromTo(c,"    def observed_compiler(","    def run(")===fromTo(oldController,"    def observed_compiler(","    def run("));
  check("Literal full-interface checks remain strict",c.includes('source_text.count(statement["public_header"] + " := by") == 1')&&c.includes('audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1')&&c.includes('audit_text.count(statement["full_call"]) == 1'));
  check("Supplemental loop retained but selected list empty",c.includes('for statement in row["supplemental_statements"]:')&&t.supplemental_statements.length===0);
  check("Exactly one fresh target native loop",count(c,'for kind in ("compile", "replay", "audit"):')===1&&count(c,'self.stage(number, kind, row, "NEW_SOURCE")')===1);
  check("Compile/audit axiom equality gates acceptance",c.indexOf('require(observations["compile"] == observations["audit"]')<c.indexOf('self.accepted[row["module"]] =')&&c.includes('self.observed_compiler("before-native")')&&c.includes('self.observed_compiler("after-native")'));
  check("Full24 final acceptance exact counts",c.includes('len(self.accepted) == 1 and len(self.objects) == 26 and len(final) == 63')&&c.includes('len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records)'));
  check("Final protection/export/budget before success",c.indexOf('self.protected_unchanged(full=True)',c.indexOf("    def run("))<c.indexOf('self.status = "THIRD_SIXTH_ONE_MODULE_ONE_FULL_ENDPOINT24_ACCEPTED"')&&c.includes('require(not self.export_errors and not self.raw_exporter.missing_members,')&&c.includes('self.remaining()\n        self.status = "THIRD_SIXTH_ONE_MODULE_ONE_FULL_ENDPOINT24_ACCEPTED"'));
  check("Unchanged old context epoch protection",c.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&c.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
  check("Partial objects explicitly not acceptance",c.includes('"partial_object_presence_is_not_acceptance": True')&&c.includes('"FAILED_NO_FULL_THIRD_SIXTH_FULL24_ACCEPTANCE"')&&c.includes('"canonical_ledger_written": False'));
  check("No unrelated K1 target labels in current controller",!/\bK1\b|KOne|k1_foundation_pair|k1-foundation-pair/.test(c));
  const specLine=c.match(/^SPEC = (.+)$/m);
  check("Controller binds exact selected whole scope",!!specLine&&same(JSON.parse(specLine[1]),norm(files["scope.json"].record)));
  check("Inactive binds exact controller and scope",same(b.controller_record,norm(files["third_sixth_full24.py"].record))&&same(b.scope_record,norm(files["scope.json"].record)));
  check("Inactive schema/mode do not claim activation",b.schema==="p196-compact25-third-sixth-full24-run-binding-v1"&&b.state==="INACTIVE_SOURCE_ONLY_THIRD_SIXTH_FULL24_FUTURE_COMPACT25_UNBOUND"&&b.supplier_mode==="RESTORE_ACCEPTED25_BUILD_THIRD_SIXTH_FULL24");
  for(const key of["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])check("Unobserved binding remainsNULL "+key,b[key]===null);
  check("Historical parent and future compact descriptor unchanged",same(b.parent,oldBinding.parent)&&same(b.compact_parent,oldBinding.compact_parent));
  check("Preflight binding gate precedes any local carrier intake",c.indexOf("check_binding(binding, spec)")<c.indexOf("prepared = CompactInput(spec, binding)")&&c.includes('"ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_THIRD_SIXTH_FULL24"'));
  const members=[];
  for(const n of["compiler-before-native","compiler-after-native"]){for(const tail of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+tail);members.push(n+".json");}
  for(const n of["01-compile","02-replay","03-audit"]){for(const tail of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+tail);members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
  members.push("third-sixth-full24-parent-validation.json","third-sixth-full24-acceptance.json","attempt-result.json");
  check("Exact31 native success export members",members.length===31&&new Set(members).size===31&&same(contract.output.raw_success_members,members)&&contract.output.raw_success_files===31);
  check("Three component originals explicitly required",members.slice(-3).every(m=>c.includes('self.export("required", "'+m+'")')));
  check("Host binding export correctly deferred",contract.output.host_binding_originals_required_for_later_actual_review===2&&contract.output.host_binding_export_not_implemented_here===true&&contract.current_carrier===null&&contract.current_execution===null);
  const inverse=JSON.parse(authenticate(input.inverse,"Complete positioned inverse"));
  check("Exact inverse counts",same(inverse.counts,{pairs:13,stages:43,positions:59,pool_bodies:47,positioned_successors:3,literal_copies:5,complete_creations:5}));
  for(let i=0;i<inverse.pool.length;i++)check("Inverse whole pool body "+i,same(identity(inverse.pool[i].body),norm(inverse.pool[i].record)));
  function apply(raw,edits,label){let pos=0,out="";for(const e of edits){check(label+" span at"+e.offset,Number.isSafeInteger(e.offset)&&e.offset>=pos&&raw.slice(e.offset,e.offset+e.old_text.length)===e.old_text);out+=raw.slice(pos,e.offset)+e.new_text;pos=e.offset+e.old_text.length;}return out+raw.slice(pos);}
  let stages=0,positions=0;
  for(const p of inverse.pairs){let cur=inverse.pool[p.before_ref].body;check("Inverse before identity "+p.path,same(identity(cur),norm(p.before_record)));for(const s of p.stages){stages++;positions+=s.edits.length;check("Inverse stage chain "+p.path+"/"+s.label,cur===inverse.pool[s.before_ref].body);const after=apply(cur,s.edits,p.path+"/"+s.label);check("Inverse forward "+p.path+"/"+s.label,after===inverse.pool[s.after_ref].body);let delta=0;const rev=s.edits.map(e=>{const x={offset:e.offset+delta,old_text:e.new_text,new_text:e.old_text};delta+=e.new_text.length-e.old_text.length;return x;});check("Inverse reverse "+p.path+"/"+s.label,apply(after,rev,p.path+"/reverse")===cur);cur=after;}check("Inverse pair final "+p.path,cur===inverse.pool[p.after_ref].body&&same(identity(cur),norm(p.after_record)));const selected=files[p.path]||input.metadata[p.path];check("Inverse selects complete final body "+p.path,!!selected&&selected.raw===cur);}
  check("Complete inverse aggregate counts",stages===43&&positions===59&&inverse.pool.length===47&&inverse.pairs.length===13);
  check("Metadata and runtime paths exactly inverted",same([...inverse.pairs.map(p=>p.path)].sort(),[...Object.keys(files),...Object.keys(input.metadata)].sort()));
  check("Proof/audit literal copy pairs only",inverse.pairs.filter(p=>p.path===t.source.path||p.path===t.audit.path).every(p=>p.origin.kind==="LITERAL_COPY"&&p.before_ref===p.after_ref));
  check("No proof mutation or runtime assertion in source result",inverse.proof_source_changes===0&&inverse.proof_audit_changes===0&&contract.current_native_outputs===null&&contract.current_admission===null);
  return {schema:"p196-foundation-third-sixth-full24-source-checks-v1",status:"PASS_COMPLETE_SOURCE_ONLY_NO_NATIVE_OR_CURRENT_FIXTURE",passed:checks.length,checks,selected:{controller:files["third_sixth_full24.py"].record,scope:files["scope.json"].record,binding:files["run-binding.inactive.json"].record},counts:expectedCounts,inverse_counts:inverse.counts,prior_suites_reexecuted:0,prior_review_reproductions_reexecuted:0,native:0,python_or_ast_execution:0,provider_original:0,ref:0,current_execution:null,current_admission:null};
}
