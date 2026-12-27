"use strict";
// Pure source gate for the separately inactive Foundation full24 -> full69 cohort.
// This file never invokes Python, Lean, a provider, an actual-output verifier, or a native fixture.
function parseBinders(header,prefix){
 let at=prefix.length;const binders=[],names=[],types=[];
 while(at<header.length){
  while(at<header.length&&/\s/.test(header[at]))at++;
  if(header[at]!=="(")break;
  const begin=at;let depth=0;
  do {if(header[at]==="(")depth++;if(header[at]===")")depth--;at++;}while(depth>0&&at<header.length);
  if(depth!==0)throw Error("unclosed binder");
  const whole=header.slice(begin,at),inner=whole.slice(1,-1),colon=inner.indexOf(":");
  if(colon<0)throw Error("missing binder type");
  const ns=inner.slice(0,colon).trim().split(/\s+/),type=inner.slice(colon+1).trim();
  if(!ns.every(n=>/^[A-Za-z][A-Za-z0-9_]*$/.test(n)))throw Error("invalid name");
  binders.push(whole);names.push(...ns);types.push(...ns.map(name=>({name,type})));
 }
 if(header[at]!==":")throw Error("missing result separator");
 return{binders,names,types,result:header.slice(at+1).trim()};
}
function verifyFoundationFull93Source(input,U){
 const checks=[];
 function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("Full93 source gate failed: "+id);}
 function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object"){const y={};for(const k of Object.keys(x).sort())y[k]=canonical(x[k]);return y;}return x;}
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const norm=s=>s.replace(/\s+/g," ").trim();
 const identity=body=>{const r=U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));return{bytes:r.bytes,sha256:r.sha256,git_blob:r.computed_git_blob};};
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
 const count=(s,x)=>s.split(x).length-1;
 function from(ref){const x=input.pool[ref];if(!x||typeof x.body!=="string")throw Error("Missing whole input body "+ref);return x.body;}
 function item(role){const xs=input.selected.filter(x=>x.role===role);if(xs.length!==1)throw Error("Nonunique selected role "+role);return xs[0];}
 function selectedText(path){const x=input.selected.find(r=>r.path===path);if(!x)throw Error("Missing selected path "+path);return from(x.body_ref);}
 const c=from(item("controller").body_ref),s=JSON.parse(from(item("scope").body_ref)),a=JSON.parse(from(item("inactive_binding").body_ref));
 const p=input.provenance;
 const old=from(p.full69_controller.body_ref),oldScope=JSON.parse(from(p.full69_scope.body_ref)),oldInactive=JSON.parse(from(p.full69_inactive.body_ref));
 const scope24=JSON.parse(from(p.full24_scope.body_ref)),scope69=oldScope;
 function method(source,name){const marker="    def "+name+"(";const start=source.lastIndexOf(marker);if(start<0)throw Error("Missing method "+name);const tail=source.slice(start+marker.length);const m=tail.match(/\n(?:    def |class |def |if __name__)/);return source.slice(start,m?start+marker.length+m.index:source.length).trimEnd();}
 check("schema",input.schema==="p196-foundation-full93-complete-source-input-v1"&&input.status==="SOURCE_ONLY_NO_NATIVE_OR_CURRENT_FIXTURE");
 check("complete-runtime-ten",input.selected.length===10&&new Set(input.selected.map(x=>x.path)).size===10);
 check("all-paths-relative-safe",input.selected.every(x=>!x.path.startsWith("/")&&!x.path.split("/").some(p=>p==="."||p===".."||!p)&&!x.path.includes("\\")));
 check("actions-zero",Object.values(input.actions).every(x=>x===0));
 check("no-future-actual-or-host",input.future_actual_input===null&&input.future_outer_host===null);
 check("byte-utility",eq(identity(input.utility.body),pin(input.utility.record)));
 for(const [key,row] of Object.entries(input.pool)){
  check("pool-"+key, row.encoding==="utf-8"&&eq(identity(row.body),pin(row.record))&&key===row.record.git_blob);
 }
 for(const x of [...input.selected,...input.baseline]){
  check("whole-file-"+x.record.git_blob+"-"+x.path,eq(identity(from(x.body_ref)),pin(x.record)));
 }
 for(const [key,v] of Object.entries(p))check("provenance-"+key,eq(identity(from(v.body_ref)),pin(v.record)));
 check("literal-component-authority-24",p.full24_author_index.record.git_blob==="1a467fbab45568699b9cb5a891053d7c162a3df0"&&p.full24_independent_index.record.git_blob==="baadbfac20d5fee4c01146e9d04d55817c8eeb06");
 check("literal-component-authority-69",p.full69_author_index.record.git_blob==="65ef5fa90ce6db4449bdab82ef315c162f54c80f"&&p.full69_independent_index.record.git_blob==="ae61d92adac0868c2947ff7d9c25f72212b9ee19");
 check("selected-scope-pin",c.includes("SPEC = "+JSON.stringify(item("scope").record)));
 check("selected-binding-pins",eq(a.controller_record,item("controller").record)&&eq(a.scope_record,item("scope").record));
 check("new-schema",s.schema==="p196-compact25-foundation-full93-spec-v1"&&a.schema==="p196-compact25-foundation-full93-run-binding-v1");
 check("inactive-status",a.state==="INACTIVE_SOURCE_ONLY_FOUNDATION_FULL93_FUTURE_COMPACT25_UNBOUND"&&a.supplier_mode==="RESTORE_ACCEPTED25_BUILD_FOUNDATION_FULL93");
 check("exact-target-order",eq(s.targets,[scope24.targets[0],scope69.targets[0]]));
 check("no-infrastructure",eq(s.infrastructure,[])&&eq(s.dependency_closure,oldScope.dependency_closure)&&s.dependency_closure.length===1);
 check("foundation-source-object",s.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums"&&s.dependency_closure[0].source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&s.dependency_closure[0].object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
 const expectedCounts={fresh_modules:2,new_full_endpoints:3,explicit_arguments:93,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:4,initial_context_files:64,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:93,supplemental_explicit_arguments:0,full_audit_examples:3};
 check("exact-counts",eq(s.counts,expectedCounts));
 const allowedScopeChanges=new Set(["schema","status","counts","targets","paths","fixed_input_files","source_control","qualification"]);
 check("scope-key-set",eq(Object.keys(s).sort(),Object.keys(oldScope).sort()));
 for(const k of Object.keys(oldScope))if(!allowedScopeChanges.has(k))check("literal-parent-control-"+k,eq(s[k],oldScope[k]));
 const projectedPaths={...s.paths,input_directory:oldScope.paths.input_directory,runtime_directory:oldScope.paths.runtime_directory};
 check("only-two-input-path-renames",eq(projectedPaths,oldScope.paths)&&s.paths.input_directory==="p196-foundation-full93-compact25-input"&&s.paths.runtime_directory==="p196-foundation-full93-exact-r95-runtime");
 check("fixed-four-rows",eq(s.fixed_input_files,[...scope24.fixed_input_files,...scope69.fixed_input_files]));
 check("group1200-prior0",eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
 check("aggregate1800-memory8cpu1",s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1);
 check("ordinary-axioms",eq(s.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
 check("full93-load-guards",c.includes('== [[24], [25, 44]]')&&c.includes('== [1, 2]')&&c.includes('spec["targets"]] == [[], []]')&&c.includes('len(spec["targets"]) == 2'));
 check("prior-cost-group-guards",c.includes('spec["native_group_caps"] == {"wall_seconds": 1200, "cpu_seconds": 1200}')&&c.includes('spec["prior_native_costs"] == {"attempts": 0, "wall_seconds": 0, "cpu_seconds": 0}'));
 check("exact-cumulative-remaining",method(c,"remaining").replaceAll("Full93","Full69")===method(old,"remaining"));
 check("remaining-allowances-not-reset",method(c,"remaining").includes('self.limits["overall_wall_seconds"] - wall')&&method(c,"remaining").includes('self.limits["overall_cpu_seconds"] - cpu'));
 const requiredNull=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"];
 for(const k of requiredNull)check("unbound-current-"+k,a[k]===null);
 const compactNull=["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"];
 for(const k of compactNull)check("unbound-carrier-"+k,a.compact_parent[k]===null);
 check("literal-parent-binding",eq(a.parent,oldInactive.parent)&&eq(a.compact_parent,oldInactive.compact_parent)&&a.provider_requests_by_component===0);
 check("future-scope-null",s.future_compact_authority===null&&s.future_current_execution===null);
 check("binding-precedes-local-intake",c.indexOf("    check_binding(binding, spec)")<c.indexOf("        prepared = CompactInput(spec, binding)")&&c.includes('binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_FOUNDATION_FULL93"'));
 check("current-env-guards",['os.environ.get("GITHUB_REPOSITORY")','os.environ.get("GITHUB_SHA")','os.environ.get("GITHUB_RUN_ID")','os.environ.get("GITHUB_RUN_ATTEMPT")','os.environ.get("GITHUB_WORKFLOW")','os.environ.get("GITHUB_JOB")'].every(x=>c.includes(x)));
 const oldCompact=old.slice(old.indexOf("class CompactInput"),old.indexOf("class OlderThirdSecondFull69"));
 const newCompact=c.slice(c.indexOf("class CompactInput"),c.indexOf("class FoundationFull93"));
 check("whole-authenticated-compact-reader-literal",oldCompact===newCompact);
 check("whole-parent-receipt-validator-literal",method(c,"validate_parent_receipt")===method(old,"validate_parent_receipt"));
 check("compiler-method-literal",method(c,"observed_compiler")===method(old,"observed_compiler"));
 check("export-method-literal",method(c,"export")===method(old,"export"));
 check("class-and-main-correct",c.includes("class FoundationFull93(g.StandaloneGate):")&&c.includes("gate = FoundationFull93(")&&c.includes('HERE / "foundation_full93.py"')&&c.includes('g.read_pinned(HERE, "foundation_full93.py"'));
 const sourceControl=s.source_control;
 check("source-control-order",eq(sourceControl.selected_order,s.targets.map(x=>x.module))&&eq(sourceControl.selected_source_components.map(x=>x.order),[1,2]));
 check("source-control-review-reuse",sourceControl.previous_source_and_component_suites_rerun===0&&sourceControl.source_bytes_changed===false&&sourceControl.audit_bytes_changed===false&&sourceControl.actual24_adapter_included===false);
 check("source-control-print-counts",eq(sourceControl.source_axiom_query_counts,[1,2])&&eq(sourceControl.audit_unique_axiom_query_counts,[1,2])&&sourceControl.empty_source_query_subsets===0);
 for(let i=0;i<2;i++){
  const t=s.targets[i],base=[scope24,scope69][i].targets[0],source=selectedText(t.source.path),audit=selectedText(t.audit.path),control=sourceControl.selected_source_components[i];
  check("literal-whole-selected-source-"+i,eq(identity(source),pin(base.source))&&eq(identity(source),pin(t.source)));
  check("literal-whole-selected-audit-"+i,eq(identity(audit),pin(base.audit))&&eq(identity(audit),pin(t.audit)));
  check("source-provenance-literal-"+i,eq(control.source_provenance,[scope24,scope69][i].source_control)&&eq(pin(control.source),pin(t.source))&&eq(pin(control.audit),pin(t.audit)));
  check("only-foundation-import-"+i,eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
  check("audit-target-import-"+i,eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[t.module]));
  check("source-prints-"+i,eq([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.source_print_names)&&eq(t.source_print_names.map(x=>t.module+"."+x),t.endpoints));
  check("audit-prints-"+i,eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.endpoints)&&eq(t.audit_axiom_endpoints,t.endpoints));
  check("no-empty-print-or-supplement-"+i,t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&t.source_axiom_endpoints.length===[1,2][i]&&eq(t.supplemental_statements,[]));
  check("literal-native-pending-"+i,t.source_native_acceptance===null&&t.prior_native_attempts===0&&t.classification==="NEW_SOURCE");
  check("audit-example-count-"+i,[...audit.matchAll(/^example(?:\s|$)/gm)].length===[1,2][i]&&t.audit_examples===[1,2][i]);
  check("exact-source-options-"+i,source.includes("set_option autoImplicit false")&&source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 100000"));
  check("literal-ordinary-no-hole-"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source.replace(/\/\*[\s\S]*?\*\//g,""))&&!/^axiom /m.test(source));
  for(const st of t.full_statements){
   const short=st.endpoint.split(".").pop(),p1=parseBinders(st.public_header,"theorem "+short),p2=parseBinders(st.full_header,"example");
   check("full-header-source-"+short,count(source,st.public_header+" := by")===1);
   check("full-header-audit-"+short,count(audit,st.full_header+st.header_delimiter)===1&&st.header_delimiter===" := by\n");
   check("full-call-audit-"+short,count(audit,st.full_call)===1&&audit.includes(st.full_block));
   check("all-argument-names-"+short,eq(p1.names,st.argument_names)&&eq(p2.names,st.argument_names)&&p1.names.length===st.explicit_arguments);
   check("all-argument-types-"+short,eq(p1.types,p2.types)&&(!st.argument_types||eq(p1.types,st.argument_types)));
   check("all-public-binder-groups-"+short,eq(p1.binders,st.complete_public_binders));
   check("all-result-types-"+short,norm(p1.result)===norm(p2.result)&&norm(p1.result)===norm(st.complete_public_result));
   check("complete-call-order-"+short,norm(st.full_call)==="exact "+st.endpoint+" "+st.argument_names.join(" "));
   check("audit-origin-"+short,st.audit_git_blob===t.audit.git_blob);
  }
 }
 check("93-complete-arguments",s.targets.flatMap(x=>x.full_statements).reduce((n,x)=>n+x.explicit_arguments,0)===93);
 check("three-unique-endpoints",new Set(s.targets.flatMap(x=>x.endpoints)).size===3&&eq(s.targets.map(x=>x.audit_example_arities),[[24],[25,44]]));
 for(const h of s.helpers){
  check("literal-helper-"+h.path,eq(identity(selectedText(h.path)),pin(h.record))&&eq(h,oldScope.helpers.find(x=>x.path===h.path)));
 }
 const engine=selectedText("helpers/standalone_gate.py"),exporter=selectedText("helpers/export_stage_bytes.py");
 check("stage-no-existing-object-compile",engine.includes('require(module not in self.objects, "Refusing to compile an existing object")'));
 check("official-replay-unchanged",engine.includes('command = [str(self.checker), "-v", module]')&&engine.includes('require(after == before, "Official replay changed its object or imports")'));
 check("strict-audit-unchanged",engine.includes('expected_prints = [s["endpoint"] for s in row["full_statements"]]')&&engine.includes('require(after == before, "Imported audit changed objects or source bytes")'));
 check("stage-writes-before-rejection",engine.indexOf('self.stage_records.append({"name": name')<engine.indexOf('require(integrity_error is None, "Native stage rejected: "'));
 check("whole-context-restoration",c.includes('require(len(self.objects) == 25 and len(self.context_fixed) == 35')&&c.includes('require(len(self.parent_snapshot) == 60'));
 check("four-source-audit-initial64",c.includes('require(len(self.context_snapshot()) == 64')&&c.includes('"new_source_audit_files": 4'));
 check("all-source-and-full-audit-bindings-enforced",c.includes('source_text.count(statement["public_header"] + " := by") == 1')&&c.includes('audit_text.count(statement["full_header"] + statement["header_delimiter"]) == 1')&&c.includes('audit_text.count(statement["full_call"]) == 1'));
 check("serial-two-triples",count(method(c,"run"),'for row in self.scope["targets"]:')===1&&method(c,"run").includes('for kind in ("compile", "replay", "audit"):')&&method(c,"run").includes('self.stage(number, kind, row, "NEW_SOURCE")'));
 check("axioms-before-module-credit",method(c,"run").indexOf('require(observations["compile"] == observations["audit"]')<method(c,"run").indexOf('self.accepted[row["module"]] ='));
 check("both-compiler-observations",method(c,"run").includes('self.observed_compiler("before-native")')&&method(c,"run").includes('self.observed_compiler("after-native")'));
 check("six-stage-full-batch-guard",c.includes('require(len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 66\n                and len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records)'));
 check("retained-epochs-unchanged",c.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&c.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
 check("final-budget-before-success",method(c,"run").indexOf('        self.remaining()')<method(c,"run").indexOf('self.status = "FOUNDATION_TWO_MODULES_THREE_FULL_ENDPOINTS93_ACCEPTED"'));
 check("no-early-batch-acceptance",count(c,'g.write_json(self.evidence / "foundation-full93-acceptance.json"')===1&&method(c,"run").indexOf('len(self.accepted) == 2')<method(c,"run").indexOf('g.write_json(self.evidence / "foundation-full93-acceptance.json"'));
 check("receipt-counts-exact",['"fresh_module_count": 2','"fresh_full_endpoint_count": 3','"fresh_explicit_arguments": 93','"fresh_primary_explicit_arguments": 93','"fresh_full_audit_examples": 3','"fresh_source_compilations": 2','"fresh_same_object_replays": 2','"fresh_full_imported_audits": 2','"final_context_objects": 27','"final_context_files": 66'].every(x=>c.includes(x)));
 check("prefix-failure-explicit",method(c,"close_receipt").includes('"FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE"')&&method(c,"close_receipt").includes('"completed_stage_records": self.stage_records, "accepted_fresh_modules": self.accepted')&&method(c,"close_receipt").includes('"partial_object_presence_is_not_acceptance": True'));
 check("failure-preserves-raw-stage",method(c,"run").includes('finally:\n                    self.export("stage", name)')&&c.includes('finally:\n        if gate is not None:\n            gate.close_receipt(failure)'));
 check("no-failed-after-compiler-fabrication",method(c,"run").indexOf('self.observed_compiler("after-native")')>method(c,"run").indexOf('self.accepted[row["module"]] =')&&!method(c,"close_receipt").includes('observed_compiler'));
 check("ledger-and-credit-zero",['"canonical_ledger_entries_added": 0','"canonical_ledger_written": False','"retained_prefix_recompilations": 0','"retained_prefix_replays": 0','"retained_prefix_audit_reruns": 0','"provider_requests_by_component": 0'].every(x=>c.includes(x)));
 check("no-new-provider-code",!/(?:urllib|requests\.|https:\/\/api\.|api\.github\.com|subprocess\.)/.test(c)&&!c.includes("os.system("));
 const stages=s.targets.flatMap((t,i)=>["compile","replay","audit"].map((kind,j)=>({name:String(i*3+j+1).padStart(2,"0")+"-"+kind,module:t.module,kind,full_arguments:t.full_statements.map(x=>x.explicit_arguments)})));
 check("ordered-six-stages",eq(stages.map(x=>x.name),["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
 check("exporter-six-file-native-bundles",exporter.includes('for tail in ("started.json", "process-result.json", "stdout.bin", "stderr.bin")')&&exporter.includes('self.required("stage-inputs/" + name + ".json")')&&exporter.includes('self.required("stage-results/" + name + ".json")'));
 check("49-success-raw-files",6*6+2*5+3===49&&s.exporter_limits.raw_export_max_files>=49&&s.exporter_limits.raw_export_chunk_bytes===32768);
 check("component-three-extra-members",['foundation-full93-parent-validation.json','foundation-full93-acceptance.json','attempt-result.json'].every(x=>c.includes('self.export("required", "'+x+'")')));
 const inv=input.inverse;
 check("inverse10-21-43",inv.pair_count===10&&inv.stage_count===21&&inv.position_count===43&&inv.pairs.length===10);
 check("inverse-selected-bijection",eq(inv.pairs.map(x=>x.after.record.git_blob).sort(),input.selected.map(x=>x.record.git_blob).sort()));
 let countedStages=0,countedPositions=0;
 for(let pi=0;pi<inv.pairs.length;pi++){
  const pair=inv.pairs[pi];let current=from(pair.before.body_ref);const original=current;
  check("inverse-before-"+pi,eq(identity(current),pin(pair.before.record)));
  for(let si=0;si<pair.stages.length;si++){
   const stage=pair.stages[si];countedStages++;countedPositions+=stage.positions.length;
   check("stage-before-"+pi+"-"+si,eq(identity(current),pin(stage.before_record)));
   let previousEnd=-1;
   for(const q of stage.positions){check("position-old-"+pi+"-"+si+"-"+q.offset,q.offset>=previousEnd&&current.slice(q.offset,q.offset+q.before.length)===q.before);previousEnd=q.offset+q.before.length;}
   for(const q of [...stage.positions].reverse())current=current.slice(0,q.offset)+q.after+current.slice(q.offset+q.before.length);
   check("stage-after-"+pi+"-"+si,eq(identity(current),pin(stage.after_record)));
  }
  check("inverse-forward-"+pi,current===from(pair.after.body_ref)&&eq(identity(current),pin(pair.after.record)));
  for(const stage of [...pair.stages].reverse()){
   let shift=0;const actualPositions=stage.positions.map(q=>{const r={...q,offset:q.offset+shift};shift+=q.after.length-q.before.length;return r;});
   for(const q of [...actualPositions].reverse()){check("position-new-"+pi+"-"+q.offset,current.slice(q.offset,q.offset+q.after.length)===q.after);current=current.slice(0,q.offset)+q.before+current.slice(q.offset+q.after.length);}
   check("inverse-stage-restored-"+pi+"-"+stage.label,eq(identity(current),pin(stage.before_record)));
  }
  check("inverse-reverse-"+pi,current===original);
  if(pair.kind==="LITERAL_REVIEWED_BODY_COPY")check("literal-copy-zero-edits-"+pi,pair.stages.length===0&&pair.before.body_ref===pair.after.body_ref);
 }
 check("inverse-total-counts",countedStages===21&&countedPositions===43);
 return{schema:"p196-foundation-full93-author-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_NATIVE_OR_ACTUAL_FIXTURE",checks_passed:checks.length,checks_failed:0,
 selected:{controller:item("controller").record,scope:item("scope").record,inactive_binding:item("inactive_binding").record},
 selected_order:s.targets.map(x=>x.module),full_arguments:[24,25,44],explicit_arguments:93,
 counts:s.counts,stages,success_raw_file_count:49,inverse:{pairs:10,stages:21,positions:43,whole_pool_bodies:Object.keys(input.pool).length},
 native_group_caps:s.native_group_caps,prior_native_costs:s.prior_native_costs,future_execution:null,future_carrier:null,current_native_outputs:null,
 reused_component_indices:[p.full24_author_index.record,p.full24_independent_index.record,p.full69_author_index.record,p.full69_independent_index.record],
 previous_source_or_component_suites_invoked:0,actual_or_synthetic_fixture_invocations:0,native_invocations:0,checks};
}
