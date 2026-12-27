function verifyCriticalAncestry3OuterSource(input,U) {
  const checks=[];
  function ck(label,condition,detail=null){checks.push({label,pass:condition===true,...(detail===null?{}:{detail})});}
  function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
  function eq(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
  function rec(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
  function pin(r){return{bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
  const inv=input.inverse,pool=inv.pool;
  function raw(r){const row=pool[r.body_ref];if(!row)throw Error("Missing complete source body "+r.body_ref);return row.body;}
  function obj(r){return JSON.parse(raw(r));}
  function count(s,needle){return s.split(needle).length-1;}
  function block(s,start,end){const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Missing source interface "+start);return s.slice(a,b);}
  function has(label,s,parts){for(const p of parts)ck(label+": "+p,s.includes(p));}
  ck("exact source-only input schema",input.schema==="p196-critical-ancestry3-runtime-companion-complete-source-input-v1");
  for(const [key,row]of Object.entries(pool)){
    ck("complete pool byte identity "+key,eq(rec(row.body),row.record)&&row.record.computed_git_blob===key);
  }
  ck("whole22 paired inputs",inv.pairs.length===22&&inv.summary.whole_pairs===22);
  let phaseCount=0;
  for(const pair of inv.pairs){
    const before=raw(pair.before),after=raw(pair.after);
    ck("pair before identity "+pair.before.path,eq(rec(before),pair.before.record));
    ck("pair after identity "+pair.after.path,eq(rec(after),pair.after.record));
    let forward=before;
    for(let i=0;i<pair.stages.length;i++){
      const p=pair.stages[i];phaseCount++;
      ck("forward phase input "+pair.role+"/"+i,eq(rec(forward),p.before_record)&&forward.slice(p.offset,p.offset+p.before.length)===p.before);
      forward=forward.slice(0,p.offset)+p.after+forward.slice(p.offset+p.before.length);
      ck("forward phase output "+pair.role+"/"+i,eq(rec(forward),p.after_record));
    }
    ck("complete forward result "+pair.after.path,forward===after);
    let backward=after;
    for(let i=pair.stages.length-1;i>=0;i--){
      const p=pair.stages[i];
      ck("inverse span "+pair.role+"/"+i,backward.slice(p.offset,p.offset+p.after.length)===p.after);
      backward=backward.slice(0,p.offset)+p.before+backward.slice(p.offset+p.after.length);
    }
    ck("complete inverse result "+pair.before.path,backward===before);
    if(pair.role==="literal_repository_input")ck("literal input preserved "+pair.after.path,before===after&&pair.stages.length===0);
  }
  ck("complete25 stage accounting",phaseCount===25&&inv.summary.stages===25&&inv.summary.positions===25);
  ck("complete source pool count",Object.keys(pool).length===inv.summary.complete_pool_bodies);
  const H=raw(input.selected.controller),S=obj(input.selected.spec),W=raw(input.selected.workflow),A=obj(input.selected.inactive);
  const N=raw(input.native.controller),NS=obj(input.native.scope),NI=obj(input.native.inactive),R=obj(input.native.root_source_review);
  const P=raw(input.producer.host),PS=obj(input.producer.spec),PW=raw(input.producer.workflow),SEL=raw(input.producer.selector);
  const D=raw(input.donor.controller),DS=obj(input.donor.spec);
  ck("literal native controller",input.native.controller.record.computed_git_blob==="b9b2bc84d84000076dd5ae0182e6e7ce0e767464");
  ck("literal native scope",input.native.scope.record.computed_git_blob==="e0a1225ace0de40d1951a16058f9a1fc9fba61eb");
  ck("literal native inactive",input.native.inactive.record.computed_git_blob==="d21657b1df0faacb9db44839eab82a5d9d1cbaa3");
  ck("existing Root199 source-only evidence reused",R.status==="PASS_FOCUSED_SOURCE_CONTRACT_REVIEW_NATIVE_UNRUN"&&R.check_count===199&&R.failures===0&&input.native.root_source_review.record.computed_git_blob==="7574541ee122498d70b12998d6aa011f3fb95c9c");
  ck("same six complete callers",eq(NS.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[6,6],[5,5,0],[5]]));
  ck("same new source argument total",NS.targets.flatMap(t=>t.full_statements).reduce((a,s)=>a+s.explicit_arguments,0)===27);
  ck("correct3/6/27/9 native count",NS.counts.fresh_modules===3&&NS.counts.new_full_endpoints===6&&NS.counts.explicit_arguments===27&&NS.counts.native_stages===9);
  ck("native scope remains strict1/2 to1/8 to4/11",NS.counts.retained_parent_objects===1&&NS.counts.retained_parent_context_files===2&&NS.counts.initial_context_objects===1&&NS.counts.initial_context_files===8&&NS.counts.final_context_objects===4&&NS.counts.final_context_files===11);
  ck("same fixed Foundation source/object",pin(NS.foundation.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(NS.foundation.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
  ck("outer Foundation interface exactly native",eq(S.foundation.context,NS.foundation_context)&&eq(S.foundation.authority_record,NS.foundation_authority.record));
  ck("two exact compact Foundation member mappings",Object.keys(S.compact320.foundation_members).length===2&&Object.entries(S.compact320.foundation_members).every(([path,row])=>path==="parent-context/"+row.context_path&&row.input_path===NS.paths.foundation_context+"/"+row.context_path&&eq(row.record,pin(NS.foundation_context[row.context_path]))));
  const fMap=Object.fromEntries(input.files.map(f=>[f.path,f]));
  ck("exact18 fixed repository files",input.files.length===18&&Object.keys(fMap).length===18&&S.source_files.length===18);
  for(const row of S.source_files){
    ck("supplied current source map "+row.path,!!fMap[row.path]&&eq(pin(row),fMap[row.path].record));
  }
  const sourceInput=S.component.source_input_map;
  ck("six new source/audit files stay HERE inputs, not direct input copies",sourceInput.length===6&&eq(Object.fromEntries(sourceInput.map(r=>[r.input_path,pin(r.record)])),Object.fromEntries(NS.fixed_input_files.map(r=>[r.path,pin(r)]))));
  for(const row of NS.fixed_input_files){
    const found=fMap[S.component.directory+"/"+row.path];
    ck("literal mathematical input "+row.path,!!found&&eq(found.record,pin(row)));
  }
  for(const row of [...NS.helpers,...NS.authority_files]){
    const found=fMap[S.component.directory+"/"+row.path];
    ck("literal helper/historical authority "+row.path,!!found&&eq(found.record,pin(row.record)));
  }
  ck("strict native directory vs work directory distinguished",S.component.directory==="research/checkpoints/serotine90-zero-gap-predecessor/critical-ancestry3-native-component"&&S.paths.child_work_directory==="p196-critical-ancestry3-strict-foundation");
  ck("outer native full controls literal",eq(S.native_limits,NS.limits)&&eq(S.native_group_caps,NS.native_group_caps)&&eq(S.native_prior_debits,NS.prior_native_costs)&&eq(S.component.native_counts,NS.counts));
  ck("no prior native debit or widened cap",eq(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&S.native_limits.virtual_memory_bytes===8589934592);
  ck("exact producer source pins",["host","spec","workflow","selector"].every(k=>eq(S.producer[k],input.producer[k].record)));
  ck("final recovery372 producer selected",input.producer.host.record.computed_git_blob==="87c136d33c3abeecda996620f6e0ad76cbe92203"&&input.producer.spec.record.computed_git_blob==="2274947371eea72022898e8610eee7705e14880f"&&input.producer.selector.record.computed_git_blob==="8c742785f74958b282a58c90c81f0ad21bd3f3fe");
  ck("exact21 complete producer source rows",input.producer.source_files.length===21&&S.producer.selected_source_files===21&&eq(S.producer.source_records,Object.fromEntries(input.producer.source_files.map(f=>[f.path,f.record]))));
  for(const row of input.producer.source_files)ck("complete producer snapshot identity "+row.path,eq(rec(raw(row)),row.record));
  ck("producer workflow identity literal",eq(S.producer.workflow_identity,PS.workflow));
  ck("producer current372 descriptor literal",eq(S.producer.current_parent_descriptor,PS.current372.artifact));
  ck("producer complete custody scope literal",eq(S.producer.scope,PS.counts)&&S.producer.primary_inventory_max_bytes===PS.limits.collection_total_bytes);
  ck("same exact compact descriptor across all roles",eq(S.producer.compact_record,S.compact320.whole_record)&&eq(pin(S.compact320.whole_record),pin(NS.foundation_authority.compact_record)));
  ck("historical compact still212 whole members",S.compact320.archive_files===212&&S.compact320.selected_files===211);
  has("known producer writer",P,['self.out/"source"/safe_relative(relative)','"schema":"p196-foundation-full93-recovery372-complete-custody-v1"','"current372_parent_artifact":art','"whole_current372_verified":verified','"retained_compact320_record":compact','"optional_companion_selected":False']);
  const auth=block(H,"    def authenticate_companion(","    def extract_runtime_and_foundation_only");
  has("exact source path correction",auth,['member = "source/"+relative','{"source/"+relative for relative in producer["source_records"]}','producer["primary_inventory_max_bytes"]','b["current372_parent_artifact"]','b["whole_current372_verified"]','b["whole_current372_member"]']);
  ck("old flattened producer reader removed only here",!auth.includes('relative.replace("/","__")')&&D.includes('member = "source/"+relative.replace("/","__")'));
  ck("distinct current writer remains literal",H.includes('new_bytes(self.out/"source"/relative.replace("/","__"), original, self.out, readonly=True)'));
  ck("known blocked donor is preserved, not promoted",input.donor.controller.record.computed_git_blob==="29556893c8889b87039e0b8e56a9d110bd80329a"&&input.donor.known_blocker.record.computed_git_blob==="3026a8b15e0c7830f565000030d0c777a2f16d5a");
  has("companion bijection and original-byte authentication",auth,['set(members) == wanted and len(members) == 3','self.read_member(archive,members[producer["selection_member"]],p["manifest_record"])','self.read_member(archive,members[producer["binding_member"]],p["primary_binding_record"])','self.stream_member(archive,compact_info,producer["compact_record"])','h.TimedSeekReader(compact_stream','self.extract_runtime_and_foundation_only(compact_archive)','whole companion after virtual runtime selection']);
  has("complete producer marker/source joins",auth,['m["selector_record"] == producer["selector"]','m["complete_artifact_regular_files"] == 3','m["native_admission"] is False','b["files"]','b["copied_files"]','b["custody_errors"] == []','b["unverified_diagnostic_files"] == {}','b["fallback_upload_paths"] == []','b["optional_companion_selected"] is False']);
  has("selector known three-file protocol",SEL,['p196-foundation93-runtime-only-companion-v1','COMPLETE_RUNTIME_CUSTODY_ONLY_NO_NATIVE_ADMISSION','selection.json','primary-artifact-bindings.original.json','FOUNDATION93_RUNTIME_COMPACT']);
  const requireParent=block(H,"def require_parent","def validate_root_authority");
  has("future authority blocks before all requests",requireParent,['ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3','p["observed_selection"] is True','p["project_objects_to_install"] == 1','p["native_admission_required"] is False','p["artifact"]["id"] != p["primary_artifact"]["id"]','17977269883','complete_record(p[key], key)']);
  const authority=block(H,"def validate_root_authority","def source_preflight");
  has("whole future observation authority",authority,['ROOT_ADMITTED_COMPLETE_RUNTIME_CUSTODY_ONLY','{"terminal_jobs","artifacts","primary_custody_marker","selector_marker"}','expected_record(identity(body), row["record"], name)','job["conclusion"] == p["terminal_conclusion"]','row["expired"] is False','selection["native_acceptance"] is False','custody["whole_current372_verified"] is True']);
  for(const title of ["Upload whole primary with exact compact25 and current full93 custody","Select exact runtime companion after complete primary custody","Upload complete runtime-only companion"])ck("actual producer successful packaging step contract "+title,PW.includes("name: "+title)&&authority.includes('"'+title+'"'));
  const pre=block(H,"def source_preflight","class AncestryRuntimeHost");
  has("pre-intake complete source/activation boundary",pre,['require_parent(spec)','len(records) == 22','len(delta) == 5','"root_host_review","fresh_carrier_clearance"','h.git(workspace,["show",activation["base_commit"]+":"+path])','component.load_spec()','scope["prior_native_costs"] == spec["native_prior_debits"]','scope["paths"]["work_directory"] == spec["paths"]["child_work_directory"]','scope["foundation_context"] == spec["foundation"]["context"]','review["check_count"] == 199']);
  ck("native check_binding argument order used correctly",H.includes('self.component.check_binding(binding,self.scope)')&&N.includes("def check_binding(binding, spec):")&&!H.includes("self.component.check_binding(self.scope,binding)"));
  const ex=block(H,"    def extract_runtime_and_foundation_only","    def materialize_runtime");
  has("whole compact authentication and fixed selection closure",ex,['len(members) == p["archive_files"] == 212','len(rows) == p["selected_files"] == selection["file_count"] == 211','set(members) == set(rows)|{p["selection_member"]}','set(relative_rows) == selected_names','expected_record(projected(binding["files"][relative]),projected(expected)','self.stream_member(archive,members[prefix+relative],projected(expected),destination)','self.compact_authenticated = True']);
  has("only exact Foundation pair materialized alongside runtime",ex,['selected_foundation = p["foundation_members"]','set(selected_foundation) <= set(relative_rows)','expected_record(projected(relative_rows[relative]),row["record"]','destination = None','elif relative in selected_foundation:','self.out/"foundation-stage"/safe_relative(selected_foundation[relative]["context_path"])','self.foundation_stage_records == {row["context_path"]:row["record"]']);
  ck("Foundation pair inside transport's guarded output root",!ex.includes("destination = self.inputs")&&ex.includes('self.out/"foundation-stage"'));
  const rt=block(H,"    def materialize_runtime","    def prepare_component_binding");
  has("local-only exact R95 reuse",rt,['adapter = object.__new__(r95.RuntimeBootstrap)','adapter.counts = {"runtime_archive_endpoint_request_attempts":0}','adapter.extract_runtime(runtime_path)','adapter.runtime, adapter.scope, adapter.g = self.runtime,self.scope,self.g']);
  ck("no runtime acquisition path invoked",!H.includes("adapter.run(")&&!H.includes("adapter.acquire("));
  const prep=block(H,"    def prepare_component_binding","    def execute_component");
  has("current three-file copy input",prep,['self.parent_authenticated and self.compact_authenticated','self.component.exact_paths(staged) == set(expected_files)','os.rename(staged,target)','"current_carrier_fully_authenticated":True,"compact_fully_authenticated":True','"copied_files":self.scope["foundation_context"]','"project_objects_installed":1,"project_files_installed":2','"other_parent_project_objects_installed":0','"native_processes_by_reader":0','new_bytes(self.inputs/safe_relative(self.scope["paths"]["foundation_copy_receipt"])','new_bytes(self.out/"receipts/foundation-copy.original.json"','self.component.exact_paths(self.inputs)','"Current native input must contain exactly three files"']);
  ck("new sources remain repository inputs, not copied into three-file input",!prep.includes('for row in self.spec["component"]["source_input_map"]'));
  has("complete R95 regular/symlink distinction",prep,['self.g.runtime_inventory(self.scope,self.runtime,True)','sum(row.get("type") != "symlink" for row in runtime_records.values()) == 4672']);
  has("full native binding joins",prep,['whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])','current_carrier_record=native_pin(self.archive_record)','foundation_copy_receipt_record=native_pin(self.foundation_copy_record)','current_host_source_review=self.source["root_host_review"]','binding["foundation_authority"] == self.scope["foundation_authority"]["record"]']);
  const run=block(H,"    def execute_component","    def run(self):");
  has("literal native constructor and exporter API",run,['self.component.Actual196Ancestry3(self.scope,self.scope_raw,binding,raw)','gate.run()','gate.close_receipt(failure)','set(gate.raw_exporter.completed) == expected_raw','not gate.raw_exporter.missing_members and not gate.export_errors','range(1,10)','len(expected_raw) == 67','gate.protected_inputs[str(path)] = self.g.file_record(path,limit)']);
  ck("no accepted-dependency native method added",count(run,"gate.run()")===1&&count(run,"gate.close_receipt(failure)")===1&&!run.includes(".stage("));
  const rawSet=new Set(NS.output_contract.extra_native_members);
  for(const phase of ["before-native","after-native"]){const name="compiler-"+phase;rawSet.add(name+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawSet.add("stages/"+name+"/"+tail);}
  for(let number=1;number<=9;number++){const name=String(number).padStart(2,"0")+"-"+["compile","replay","audit"][(number-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawSet.add("stages/"+name+"/"+tail);for(const p of ["stage-inputs","stage-results"])rawSet.add(p+"/"+name+".json");}
  ck("exact67 protocol arithmetic, no observed fixture",rawSet.size===67&&NS.exporter_limits.raw_export_max_files===67&&S.output_raw_contract.native_members===67);
  const exp=block(H,"def export_original_component_binding","def collect");
  const E=S.host_binding_export;
  ck("separate binding/copy schema has no exporter seam",exp.includes('"'+E.schema+'"')&&exp.includes('"'+E.prefix+'"')&&eq(E.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]));
  ck("bounded67 plus2 host originals only",E.maximum_files===2&&E.first_transfer_id===9100000000&&E.total_original_bytes===2097152&&E.console_bytes===4194304&&E.chunk_raw_bytes===12288&&E.chunk_base64_bytes===16384&&E.wall_seconds===20&&E.native_raw_members_added===0);
  has("partial export never fabricates originals",exp,['missing.append(member)','continue','file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)','identity(raw) == record','BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED','PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE','"missing_originals_synthesized": 0']);
  const col=block(H,"def collect(spec):","def main():");
  has("whole current and partial custody always retained",col,['"Collection is single-use"','export_original_component_binding(spec,out)','os.rename(path,target)','UNVERIFIED_DIAGNOSTIC_BYTES','"PARTIAL_OUTPUT_INVENTORY"','"current_companion_artifact":art','"whole_current_companion_verified":verified','"fallback_upload_paths":fallback','"native_acceptance_claimed_by_collector":False']);
  has("collector verifies actual copy before reporting supplied Foundation",col,['foundation_supplied = False','if copy_member in files:','copy["copied_files"] == spec["foundation"]["context"]','expected_record(files[current_input_copy],copy_record','"foundation_input_objects_supplied":1 if foundation_supplied else 0','"observed_ancestry3_acceptance"','child/evidence/critical-ancestry3-acceptance.json']);
  ck("no blanket Foundation restoration in custody",!col.includes('"Foundation_restoration":1')&&!col.includes('"restored_project_objects":1'));
  ck("finite outer envelope unchanged from donor",eq(S.limits,DS.limits)&&S.limits.parent_max_archive_bytes===1073741824&&S.limits.collection_total_bytes===4294967296&&S.limits.minimum_free_bytes_before_intake===12884901888);
  has("one current intake and zero old endpoint",block(H,"    def run(self):","    def close(self"),['require_parent(self.spec)','self.current_job(token)','path = self.acquire(token)','self.authenticate_companion(path)','self.materialize_runtime()','self.execute_component()']);
  ck("no closed archive URL embedded in new host",!H.includes("/actions/artifacts/179")&&!H.includes("download_workflow_artifact"));
  ck("future parent remains completely unobserved",["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion","artifact_name","manifest_record","primary_binding_record","primary_payload_files","root_runtime_authority_record","observed_selection"].every(k=>S.parent[k]===null)&&Object.values(S.parent.artifact).every(v=>v===null)&&Object.values(S.parent.primary_artifact).every(v=>v===null));
  ck("future current execution/output stays null",Object.values(S.future).every(v=>v===null)&&["current_artifact","current_binding_record","current_native_originals"].every(k=>S.output_raw_contract[k]===null));
  ck("inactive activation pins selected complete sources",A.state==="INACTIVE_SOURCE_ONLY"&&A.controller_git_blob===input.selected.controller.record.computed_git_blob&&A.spec_git_blob===input.selected.spec.record.computed_git_blob&&A.workflow_git_blob===input.selected.workflow.record.computed_git_blob);
  ck("activation carries no future authority",["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>A[k]===null));
  has("workflow exact source/permission/finite gates",W,['contents: read','actions: read','cancel-in-progress: false','timeout-minutes: 90','timeout --signal=TERM --kill-after=3s 3300s','ulimit -v 8388608','include-hidden-files: true','compression-level: 0','if: always()','if-no-files-found: error',input.selected.controller.record.computed_git_blob,input.selected.spec.record.computed_git_blob,S.paths.output_directory,S.paths.inputs_directory,S.paths.child_work_directory]);
  ck("workflow does not broaden writes or auto-chain",!W.includes("contents: write")&&!W.includes("issues: write")&&!W.includes("actions: write")&&!W.includes("workflow_dispatch")&&!W.includes("repository_dispatch")&&!W.includes("std-only"));
  ck("selected source declarations contain no inherited Std9 scope",!/[Ss]td.only|local13|StdOnlyLocalThirteen/.test(H)&&!H.includes("scope, scope_raw = component.load_scope()"));
  ck("author provenance disclosed; no runtime/checker fixture",input.qualification.native_producer_authorship.includes("authored native")&&Object.values(input.qualification.operations).every(v=>v===0));
  return {schema:"p196-critical-ancestry3-runtime-companion-source-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_FUTURE_CARRIER_UNBOUND":"FAIL_SOURCE_GATE",check_count:checks.length,failures:checks.filter(c=>!c.pass),checks,selected:Object.fromEntries(Object.entries(input.selected).map(([k,v])=>[k,v.record])),inverse:inv.summary,native_scope:{modules:3,endpoints:6,arguments:27,stages:9,originals:67,host_originals:2,context:"1/2 ->1/8 ->4/11"},operations:{focused_source_gate:1,old_source_gate_reruns:0,native:0,actual_or_synthetic_verifier:0,decoder:0,provider_originals:0,ref_mutations:0},qualification:"Static source/data checks only. No Python import/AST, Lean compilation, replay, current copy, actual/synthetic output, or native acceptance is claimed. Existing Root199 is evidence, not rerun."};
}
