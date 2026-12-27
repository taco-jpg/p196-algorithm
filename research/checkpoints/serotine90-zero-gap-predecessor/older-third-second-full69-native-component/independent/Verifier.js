function verifyFull69IndependentComponent(input,U){
 const checks=[],need=(v,m)=>{if(!v)throw Error(m);},ok=(v,m)=>{need(v,m);checks.push(m);};
 const same=(a,b,m)=>ok(U.equalLosslessValues(a,b),m);
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.git_blob||r.computed_git_blob});
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const auth=(r,n)=>{need(r&&typeof r.body==="string","Missing full body "+n);U.assertIdentity(id(r.body),pin(r.record),n);checks.push("Whole bytes "+n);return r.body;};
 need(input.schema==="p196-full69-independent-component-source-input-v1","Peer input schema");
 const a=JSON.parse(auth(input.author_input,"complete author input")),idx=JSON.parse(auth(input.author_index,"sole author index"));
 auth(input.author_verifier,"author455 source checker");const expected=JSON.parse(auth(input.author_expected,"author455 exact result"));
 const inverse=JSON.parse(auth(input.full_inverse,"complete external inverse"));
 auth(input.byte_utility,"literal raw-byte utility");
 same(input.author_reproduction.status,"BYTE_EXACT_ONCE","Author455 reproduced once");same(input.author_reproduction.invocations,1,"One author invocation only");
 U.assertIdentity(pin(input.author_reproduction.result_record),pin(input.author_expected.record),"Exact reproduced result");
 same(expected.check_count,455,"Exact author455 count");same(expected.failed_checks,0,"Author zero failed checks");
 for(const[k,v]of Object.entries(input.operations))same(v,0,"No independent source action "+k);
 const pool=a.pool,body=k=>{need(pool[k],"Missing source "+k);return pool[k].body;};
 for(const[k,v]of Object.entries(pool)){U.assertIdentity(id(v.body),pin(v.record),"Full source pool "+k);same(pin(v.record).computed_git_blob,k,"Source-pool address "+k);}
 for(const r of [...a.baseline,...a.selected]){U.assertIdentity(id(body(r.body_ref)),pin(r.record),"Selected/baseline file");same(r.body_ref,pin(r.record).computed_git_blob,"Exact file reference "+r.path);}
 const selected=role=>a.selected.find(x=>x.role===role),baseline=role=>a.baseline.find(x=>x.role===role);
 const c=body(selected("controller").body_ref),s=JSON.parse(body(selected("scope").body_ref)),b=JSON.parse(body(selected("inactive_binding").body_ref));
 const bc=body(baseline("controller").body_ref),bs=JSON.parse(body(baseline("scope").body_ref)),bb=JSON.parse(body(baseline("inactive_binding").body_ref));
 const source=body(selected("selected_source").body_ref),audit=body(selected("selected_audit").body_ref),t=s.targets[0];
 for(const k of Object.keys(a.inverse))if(k!=="body_storage")same(inverse[k],a.inverse[k],"External complete inverse field "+k);
 same(a.inverse.body_storage,"Every before/after body is embedded in complete-input pool; body_ref is its authentic Git blob identity.","Input inverse storage descriptor");
 same(inverse.body_storage,"Every complete before/after runtime body is embedded below; the full source-check input also includes these bodies and all provenance.","Standalone inverse storage descriptor");
 for(const[k,v]of Object.entries(inverse.pool)){U.assertIdentity(id(v.body),pin(v.record),"Inverse body pool "+k);same(v.body,body(k),"Inverse/full input exact body "+k);}
 let nStages=0,nSpans=0;
 for(const[pairIndex,pair]of inverse.pairs.entries()){
  same(pair.before_path,a.baseline[pairIndex].path,"Inverse old path "+pairIndex);same(pair.after_path,a.selected[pairIndex].path,"Inverse current path "+pairIndex);
  let text=body(pair.before.body_ref);
  for(const st of pair.stages){
   U.assertIdentity(id(text),pin(st.before_record),"Independent stage before");let end=-1;
   for(const pos of st.positions){need(Number.isSafeInteger(pos.offset)&&pos.offset>=end&&text.slice(pos.offset,pos.offset+pos.before.length)===pos.before,"Exact positioned original");end=pos.offset+pos.before.length;}
   let after=text;for(const pos of [...st.positions].reverse())after=after.slice(0,pos.offset)+pos.after+after.slice(pos.offset+pos.before.length);
   U.assertIdentity(id(after),pin(st.after_record),"Independent stage after");
   let drift=0;const offsets=st.positions.map(x=>{const y={...x,offset:x.offset+drift};drift+=x.after.length-x.before.length;return y;});
   let back=after;for(const pos of offsets.reverse()){need(back.slice(pos.offset,pos.offset+pos.after.length)===pos.after,"Exact positioned inverse");back=back.slice(0,pos.offset)+pos.before+back.slice(pos.offset+pos.after.length);}
   need(back===text,"Exact whole round trip");text=after;nStages++;nSpans+=st.positions.length;checks.push("Whole forward/reverse "+pair.after_path+" "+nStages);
  }
  same(text,body(pair.after.body_ref),"Complete final file "+pair.after_path);
  if(pair.kind==="BYTE_EXACT_COPY")same(pair.before.body_ref,pair.after.body_ref,"Unchanged full helper "+pair.after_path);
 }
 same([inverse.pairs.length,nStages,nSpans],[8,24,53],"All8 complete pairs24 stages53 spans");
 const meta={};for(const[k,v]of Object.entries(input.metadata)){auth(v,"metadata "+k);U.assertIdentity(pin(v.record),pin(idx[k]),"Index metadata pin "+k);if(k!=="notes")meta[k]=JSON.parse(v.body);}
 const normalized=v=>v.replace(/\s+/g,"");
 same(s.targets.length,1,"One new module only");same(s.infrastructure,[],"No infrastructure rebuild");
 same(t.imports,["P196.Foundations.LychrelDigitSums"],"Foundation-only dependency");
 same(Array.from(source.matchAll(/^import (\S+)$/gm),m=>m[1]),t.imports,"Exact source imports");
 same(Array.from(audit.matchAll(/^import (\S+)$/gm),m=>m[1]),[t.module],"Exact imported-audit module");
 same(t.full_statements.map(f=>f.explicit_arguments),[25,44],"Two full25/full44 interfaces");
 const examples=Array.from(audit.matchAll(/^example\b/gm),m=>m.index);same(examples.length,2,"Only two imported examples");
 for(const[i,f]of t.full_statements.entries()){
  const publicAt=source.indexOf(f.public_header),auditAt=audit.indexOf(f.full_header);
  ok(publicAt>=0&&source.indexOf(f.public_header,publicAt+1)<0&&source.slice(publicAt+f.public_header.length).startsWith(" := by"),"Literal unique public header "+i);
  ok(auditAt>=0&&audit.indexOf(f.full_header,auditAt+1)<0&&audit.slice(auditAt+f.full_header.length).startsWith(f.header_delimiter),"Literal complete imported header "+i);
  ok(audit.includes(f.full_block)&&audit.includes(f.full_call),"Whole complete audit and argument call "+i);
  const call=f.full_call.trim().split(/\s+/);same(call.slice(0,2),["exact",f.endpoint],"Actual endpoint call "+i);same(call.slice(2),f.argument_names,"All ordered explicit caller arguments "+i);
  same(f.argument_types.map(x=>x.name),f.argument_names,"Complete type/name correspondence "+i);same(f.argument_names.length,[25,44][i],"Exact arity "+i);
  same(meta.full_types.statements[i],f,"Full type publication exact "+i);
  const api=meta.API.endpoints[i];
  for(const k of ["endpoint","explicit_arguments","argument_names","argument_types","complete_public_binders","complete_public_result","public_header"])same(api[k],f[k],"API exact "+i+" "+k);
  same(api.full_imported_header,f.full_header,"API whole audit header "+i);same(api.full_imported_call,f.full_call,"API whole audit call "+i);same(api.full_imported_block,f.full_block,"API whole audit block "+i);
 }
 same(meta.full_types.total_arguments,69,"Full type total69");
 same(t.source_axiom_endpoints,t.endpoints,"Source query complete set");same(t.audit_axiom_endpoints,t.endpoints,"Audit query complete set");
 const sourcePrint=Array.from(source.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]);
 same(sourcePrint.map(x=>t.module+"."+x),t.endpoints,"Source namespace resolution");
 same(Array.from(audit.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),t.endpoints,"Fully qualified audit prints");
 ok(source.includes("namespace "+t.module+"\n")&&source.includes("\nend "+t.module),"Exact public namespace");
 same(s.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Only standard permitted axioms");

 const literal=["repository","branch","infrastructure","runtime","limits","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context","dependency_closure","compact_producer","preparation_limits","helpers","native_group_caps","prior_native_costs","no_new_object_from_interoperability_required","whole_genuine_ledger_preserved","provider_requests_by_component","accepted_prefix_native_runs"];
 for(const k of literal)same(s[k],bs[k],"Literal baseline boundary "+k);
 const block=(text,start,end)=>{const i=text.indexOf(start),j=text.indexOf(end,i+start.length);need(i>=0&&j>i,"Complete source block");return text.slice(i,j);};
 for(const[n,start,end]of [
 ["local helper authentication","def local_module(","g = local_module("],
 ["complete compact/runtime input","class CompactInput:","\n\nclass "],
 ["whole parent receipt validation","    def validate_parent_receipt(","    def prepare("],
 ["compiler observation","    def observed_compiler(","    def run("],
 ["raw exporter","    def export(","    def validate_parent_receipt("]
 ])same(block(c,start,end),block(bc,start,end),"Literal inherited "+n);
 same(Object.keys(s.parent_context).length,60,"All60 parent files");same(Object.keys(s.parent_context).filter(p=>p.endsWith(".olean")).length,25,"All25 parent objects");
 same(s.dependency_closure.length,1,"One direct Foundation supplier");
 same(s.dependency_closure[0].source.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2","Exact Foundation source");
 same(s.dependency_closure[0].object.git_blob,"63f80c5d3211e3835241337b7622593246519fb3","Exact R95 Foundation object");
 ok(!Object.prototype.hasOwnProperty.call(s.parent_context,t.context_object)&&!s.parent_contract.modules.includes(t.module),"New target cannot replace parent object");
 same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Whole group1200 wall/CPU");
 same(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"No prior attempt or debit");
 same([s.limits.overall_wall_seconds,s.limits.overall_cpu_seconds,s.limits.virtual_memory_bytes,s.limits.per_audit_wall_seconds,s.limits.cleanup_wall_seconds,s.limits.threads],[1800,1800,8589934592,60,3,1],"Recorded1800/native8GiB/audit60/cleanup3/thread1 preserved");
 const required=[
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
 '"partial_object_presence_is_not_acceptance": True',
 '"retained_prefix_native_runs": 0, "provider_requests_by_component": 0',
 'g.write_new(gate.evidence / "binding.root.original.json", original_binding_raw, True)'
 ];
 for(const str of required)ok(c.includes(str),"Concrete current source boundary "+str);
 const run=block(c,"    def run(","    def close_receipt(");
 ok(run.indexOf('self.observed_compiler("after-native")')<run.indexOf("self.protected_unchanged(full=True)")&&run.indexOf("self.remaining()")<run.indexOf('self.status = "OLDER_THIRD_SECOND_ONE_MODULE_TWO_FULL_ENDPOINTS69_ACCEPTED"'),"After-compiler/full preservation/final budget precede acceptance");
 ok(c.indexOf("    check_binding(binding, spec)")<c.indexOf("        prepared = CompactInput(spec, binding)"),"Inactive guard precedes local materialization");
 same(b.controller_record,selected("controller").record,"Exact current controller binding pin");same(b.scope_record,selected("scope").record,"Exact current scope binding pin");
 same(b.parent,bb.parent,"Literal admitted317 provenance");
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])same(b[key],null,"Current unbound "+key);
 for(const key of ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"])same(b.compact_parent[key],null,"Future compact unbound "+key);
 const aliases={spec:s,"self.scope":s,binding:b,"self.binding":b,paths:s.paths,parent:b.parent};
 let keyPaths=0;
 for(const [alias,root]of Object.entries(aliases)){
  const expr=new RegExp("(?<![\\w.])"+alias.replaceAll(".","\\.")+"((?:\\[\"[^\"]+\"\\])+)", "g");
  const paths=Array.from(new Set(Array.from(c.matchAll(expr),m=>m[1])));
  for(const chain of paths){const ks=Array.from(chain.matchAll(/\["([^"]+)"\]/g),m=>m[1]);let value=root,unknown=false;
   for(let i=0;i<ks.length;i++){if(value===null){unknown=true;break;}need(typeof value==="object"&&Object.prototype.hasOwnProperty.call(value,ks[i]),"Missing actual dictionary path "+alias+chain);value=value[ks[i]];}
   need(!unknown||alias.includes("binding"),"Unknown fixed source path");
   keyPaths++;checks.push("Literal dictionary path "+alias+chain+(unknown?" / separately bound future object":""));
  }
 }
 const engine=body("c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
 for(const str of ['"-j1"','"-DautoImplicit=false"','"-DElab.async=false"','"-DwarningAsError=true"','require(set(values) == set(expected), "Incomplete or unexpected printed axioms")','require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")'])ok(engine.includes(str),"Strict inherited engine "+str);
 const sourcePeer=JSON.parse(body(a.provenance.source_review)),basePeer=JSON.parse(body(a.provenance.base_independent_index));
 same(sourcePeer.checks_passed,52,"Existing source52 retained without rerun");same(basePeer.check_count,180,"Existing Root full24 review180 retained without rerun");
 same(s.source_control.source_bytes_changed,false,"Mathematical source unchanged");same(s.source_control.audit_bytes_changed,false,"Full audit unchanged");same(s.source_control.actual24_adapter_included,false,"Separate actual24 outside this component");
 same(meta.read_closure.graph.node_count,2,"Two-node dependency graph");same(meta.read_closure.graph.edge_count,1,"One Foundation import edge");
 same(meta.read_closure.graph.edges,[{from:t.module,to:"P196.Foundations.LychrelDigitSums"}],"Exact graph order");
 same(meta.read_closure.runtime_files,a.selected,"Complete eight runtime repository inputs");
 same(meta.contract.counts,s.counts,"Contract exact native scope");same(meta.contract.unchanged_controls.exact_parent_context,s.parent_context,"Contract complete preserved context");
 same(meta.contract.unchanged_controls.native_group_caps,s.native_group_caps,"Contract finite cap");same(meta.contract.unchanged_controls.helpers,s.helpers,"Contract literal three helpers");
 const out=meta.output_contract,expectedMembers=[];
 for(const n of ["compiler-before-native","compiler-after-native"]){for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedMembers.push("stages/"+n+"/"+f);expectedMembers.push(n+".json");}
 for(const n of ["01-compile","02-replay","03-audit"]){for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedMembers.push("stages/"+n+"/"+f);expectedMembers.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
 expectedMembers.push("older-third-second-full69-parent-validation.json","older-third-second-full69-acceptance.json","attempt-result.json");
 same(out.success.original_members,expectedMembers,"Literal31 success originals and both compiler bundles");
 same(out.success.original_file_count,31,"Exact native31 count");
 same(out.success.counts,s.counts,"Output counts match scope");same(out.success.source_and_audit_exact_axiom_endpoints,t.endpoints,"Output qualified endpoints");
 ok(c.includes('"schema": "'+out.success.acceptance_schema+'"')&&c.includes('self.status = "'+out.success.acceptance_status+'"'),"Output acceptance schema/status emitted");
 ok(c.includes('"FAILED_NO_FULL_OLDER_THIRD_SECOND_FULL69_ACCEPTANCE"')&&out.failure.partial_object_presence_is_not_acceptance===true,"Honest failed-stage/partial-object boundary");
 for(const[k,v]of Object.entries(out.future))same(v,null,"No observed future output "+k);
 const allRecords=new Map(Object.entries(pool).map(([k,v])=>[k,pin(v.record)]));
 for(const v of [input.author_input,input.author_verifier,input.author_expected,input.full_inverse,...Object.values(input.metadata)])allRecords.set(pin(v.record).computed_git_blob,pin(v.record));
 same(idx.publication.length,19,"Nineteen publication payloads plus self");same(idx.publication_file_count,20,"Twenty author publication paths total");
 for(const r of idx.publication){const expected=allRecords.get(r.git_blob);need(expected,"Unheld publication payload "+r.path);same(pin(r),expected,"Exact author publication mapping "+r.path);}
 return {schema:"p196-full69-independent-component-review-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_NO_CURRENT_NATIVE",check_count:checks.length,checks,
 selected:idx.selected,author_index:input.author_index.record,author455_reproduced_byte_exactly_once:true,
 source_inverse:{pairs:8,stages:nStages,positions:nSpans},literal_dictionary_paths:keyPaths,
 scope:{modules:1,endpoints:2,explicit_arguments:69,full_arguments:[25,44],native_stages:3,parent_objects:25,parent_files:60,initial_files:62,final_objects:26,final_files:63,prior_costs:0,group_wall:1200,group_cpu:1200},
 current_carrier:null,current_execution:null,current_native_admission:null,authorship:input.authorship,operations:input.operations,
 qualification:"Independent source/interface/runtime-delta review. Prior mathematical and baseline runtime reviews are reused, not reexecuted. No Python/AST/controller/Lean/native or actual-fixture execution; binding and future carrier remain inactive."};
}
