function checkFull34PostAuditHostControlSource(I,U){
 const checks=[];const req=(v,m)=>{if(!v)throw Error("Full34 host-control source: "+m);checks.push(m);};
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 function raw(p,label){req(p&&typeof p.body==="string",label+" complete body");const r=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(r,norm(p.record),label);checks.push(label+" whole byte identity");return p.body;}
 function json(p,label){return JSON.parse(raw(p,label));}
 function contains(s,t,m){req(s.includes(t),m);}
 function pyFunction(s,name){const lines=s.split("\n"),start=lines.findIndex(l=>new RegExp("^\\s*def "+name+"\\(").test(l));req(start>=0,"Actual producer function "+name);const indent=lines[start].match(/^ */)[0].length;let end=start+1;while(end<lines.length){if(lines[end].trim()&&!lines[end].startsWith(" ".repeat(indent+1))&&!lines[end].startsWith("#"))break;end++;}return lines.slice(start,end).join("\n");}
 req(I.schema==="p196-a0-full34-post-audit-host-control-source-input-v1","Exact source-input schema");
 raw(I.utility,"raw byte utility");
 const V=raw(I.selected.verifier,"new host actual verifier"),D=raw(I.selected.decoder,"new binding decoder");
 const T=json(I.selected.template,"new NULL host template"),DT=json(I.selected.decoder_template,"new NULL decoder template"),C=json(I.selected.contract,"new output contract");
 const B={};for(const[k,v]of Object.entries(I.baseline))B[k]=raw(v,"complete baseline "+k);
 const inv=json(I.inverse,"complete positioned inverse");
 req(inv.counts.pairs===7&&inv.counts.literal_pairs===2&&inv.counts.stages===63&&inv.counts.positions===63,"Exact7/63/63 inverse with two literal native sources");
 let stages=0;
 for(const p of inv.pairs){
  let current=raw(p.before,"inverse before "+p.name),after=raw(p.after,"inverse after "+p.name);
  for(const s of p.stages){
   U.assertIdentity(U.rawIdentity(U.utf8Encode(current,33554432)),norm(s.before),p.name+" stage before");
   req(current.slice(s.position,s.position+s.deleted.length)===s.deleted,p.name+" exact positioned deletion "+s.number);
   current=current.slice(0,s.position)+s.inserted+current.slice(s.position+s.deleted.length);
   U.assertIdentity(U.rawIdentity(U.utf8Encode(current,33554432)),norm(s.after),p.name+" stage after");stages++;
  }
  req(current===after,p.name+" complete forward reconstruction");
  for(const s of [...p.stages].reverse()){
   req(current.slice(s.position,s.position+s.inserted.length)===s.inserted,p.name+" reverse positioned fragment "+s.number);
   current=current.slice(0,s.position)+s.deleted+current.slice(s.position+s.inserted.length);
  }
  req(current===p.before.body,p.name+" complete reverse reconstruction");
 }
 req(stages===63,"Every positioned inverse stage inspected");
 const pairs=Object.fromEntries(inv.pairs.map(p=>[p.name,p]));
 const selectedMap={host_actual_verifier:"verifier",binding_decoder:"decoder",actual_input_template:"template",binding_decoder_template:"decoder_template",host_output_contract:"contract"};
 const baselineMap={host_actual_verifier:"verifier",binding_decoder:"decoder",actual_input_template:"template",binding_decoder_template:"decoder_template",host_output_contract:"contract"};
 for(const[name,key]of Object.entries(selectedMap)){
  req(pairs[name].after.body===I.selected[key].body,"Inverse binds selected "+key);
  req(pairs[name].before.body===I.baseline[baselineMap[name]].body,"Inverse preserves baseline "+key);
 }
 const expectedTransforms=[
  ["decodeOldestAuditHostBindingOriginals","decodeFull34PostAuditBindingOriginals"],
  ["Oldest audit binding originals: ","Full34 post-audit binding originals: "],
  ["OLDEST_AUDIT_HOST_BINDING","FULL34_HOST_BINDING"],
  ["8800000000","8600000000"],
  ["p196-oldest-audit-host-original-component-bindings-export-v1","p196-full34-host-original-component-bindings-export-v1"],
  ["p196-oldest-audit-host-binding-originals-decoded-v1","p196-full34-host-binding-originals-decoded-v1"]
 ];
 let transformed=B.decoder;
 for(const[from,to]of expectedTransforms){req(transformed.includes(from),"Held decoder transform "+from);transformed=transformed.split(from).join(to);}
 req(transformed===D,"Decoder is exactly the six bounded namespace/provenance transformations");
 new Function(V+";return verifyFull34PostAuditActualHostBoundary;");
 new Function(D+";return decodeFull34PostAuditBindingOriginals;");
 checks.push("Both executable sources syntax-constructed without invocation");
 const F=I.producer.runtime_files,HP="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-post-audit-host/",NP="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-native-component/";
 req(Object.keys(F).length===27&&I.producer.exact_complete27_runtime_bodies===true&&I.producer.all_original_producer_bytes_unchanged===true,"Complete27 literal producer/runtime bodies");
 for(const[p,v]of Object.entries(F))raw(v,"selected runtime "+p);
 const H=F[HP+"a0_full34_host.py"].body,S=JSON.parse(F[HP+"host-spec.json"].body),W=F[HP+"workflow.inactive.yml"].body,Q=F[HP+"compact_companion.py"].body,A=JSON.parse(F[HP+"run-activation.json"].body);
 const N=F[NP+"a0_full34.py"].body,scope=JSON.parse(F[NP+"scope.json"].body),BT=JSON.parse(F[NP+"run-binding.inactive.json"].body);
 const fixed={host:"e6ba04880bc55518bbc2355fae5b8d9a1977a492",spec:"d5ba308d58939c82181c8f953b77e2a52179533f",selector:"bcea0fbdf3240ea9eec8af1d7d44ac4aaf63e9dc",workflow:"9235667cdf321f797558b417beb310f14a71c6b2",inactive:"825afc94431b326644f0a36d407abdc0ad527e24"};
 for(const[k,file]of Object.entries({host:"a0_full34_host.py",spec:"host-spec.json",selector:"compact_companion.py",workflow:"workflow.inactive.yml",inactive:"run-activation.json"}))req(norm(F[HP+file].record).computed_git_blob===fixed[k],"Exact final producer "+k);
 req(T.host_source.body===H&&T.host_spec.body===F[HP+"host-spec.json"].body&&T.host_selector.body===Q&&T.host_workflow.body===W,"Template retains complete selected host/spec/selector/workflow");
 req(T.component_scope.body===F[NP+"scope.json"].body&&T.component_binding_template.body===F[NP+"run-binding.inactive.json"].body,"Template retains complete literal component inputs");
 req(T.parent_custody_review.body===F[HP+"accepted-audit/root-custody.original.json"].body,"Template binds exact original362 custody review");
 for(const x of Object.values(fixed))contains(V,x,"Actual gate pins selected source "+x);
 const count=new Set([S.workflow.controller_path,S.workflow.spec_path,S.workflow.inactive_path,S.workflow.companion_path,...S.source_files.map(r=>r.path),S.parent.root_custody_review_file]).size;
 req(S.source_files.length===21&&count===26,"Actual source_preflight constructor has exactly26 unique records");
 contains(V,"source.value.selected_files===26","Verifier requires actual26 record count");
 same(S.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6},"Literal2/2/34/6 producer scope");
 same(S.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Producer native group remains1200");
 req(S.component.native_prior_debits.wall_seconds===0&&S.component.native_prior_debits.cpu_seconds===0,"No previous full34 attempt charged");
 req(scope.counts.retained_parent_objects===27&&scope.counts.retained_parent_context_files===66&&scope.counts.initial_context_files===70&&scope.counts.final_context_objects===29&&scope.counts.final_context_files===72,"Exact27/66 to27/70 to29/72 producer counts");
 req(scope.targets.length===2&&scope.targets.every(r=>r.full_statements.length===1&&r.full_statements[0].explicit_arguments===17),"Exactly two frozen full17 interfaces; no proof rerun");
 const nativeV=raw(I.native_actual.verifier,"literal full34 native actual verifier"),nativeC=json(I.native_actual.output_contract,"literal full34 native output contract");
 req(norm(I.native_actual.verifier.record).computed_git_blob==="1e7866cc90777211e2b192cf1bb18a13e2f89d92"&&norm(I.native_actual.output_contract.record).computed_git_blob==="e2784ed546d969684e9a03f9df41c20d7f0bc8cc","Exact existing171-reviewed native verifier and contract");
 req(pairs.unchanged_native_full34_verifier.before.body===nativeV&&pairs.unchanged_native_full34_verifier.after.body===nativeV&&pairs.unchanged_native_full34_output_contract.before.body===I.native_actual.output_contract.body&&pairs.unchanged_native_full34_output_contract.after.body===I.native_actual.output_contract.body,"Whole unchanged native verifier/contract literal preservation");
 req(I.native_actual.unchanged===true&&I.native_actual.invocations===0,"Existing native actual verifier held without invocation");
 const declared=["full34-parent27-validation.json","full34-acceptance.json","attempt-result.json"];
 for(const phase of ["before-native","after-native"]){
  declared.push("compiler-"+phase+".json");
  for(const file of ["started.json","process-result.json","stdout.bin","stderr.bin"])declared.push("stages/compiler-"+phase+"/"+file);
 }
 let number=0;for(const target of scope.targets)for(const kind of ["compile","replay","audit"]){
  const name=String(++number).padStart(2,"0")+"-"+kind;
  declared.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  for(const file of ["started.json","process-result.json","stdout.bin","stderr.bin"])declared.push("stages/"+name+"/"+file);
 }
 req(declared.length===49&&new Set(declared).size===49,"Six real native-stage bundles plus compilers/parent/acceptance/attempt give49");
 const names=nativeC.native_success_originals.map(x=>typeof x==="string"?x:x.member||x.name||x.path);
 same(names.slice().sort(),declared.slice().sort(),"Existing complete native contract is exact49");
 const matched=/const expectedNativeMembers=(\[[\s\S]*?\]);/.exec(V);req(!!matched,"Actual gate explicit member array");
 same(JSON.parse(matched[1]).slice().sort(),declared.slice().sort(),"New host gate exact prospective49 names");
 contains(N,'self.export("required", "full34-parent27-validation.json")',"Native parent validation export exists");
 contains(N,'self.export("required", "full34-acceptance.json")',"Native acceptance export exists");
 contains(N,'self.export("required", "attempt-result.json")',"Native closing attempt export exists");
 contains(N,'self.export("stage", name)',"Native stage export exists");
 contains(N,'self.export("process", "compiler-" + phase)',"Both original compiler stream bundles exist");
 contains(V,'e.terminal_outcome!=="SUCCESS"||native.files.length===49',"Partial native count cannot satisfy full success");
 contains(V,'if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort(),expectedNativeMembers.slice().sort()',"Full success requires exact49 membership");
 contains(V,'native_admission:false,p196:"UNRESOLVED"',"Host check does not grant native admission");

 const bind=pyFunction(H,"actual_component_binding"),exec=pyFunction(H,"execute_component"),exporter=pyFunction(H,"export_original_component_bindings"),collect=pyFunction(H,"collect"),preflight=pyFunction(H,"source_preflight");
 contains(bind,'state="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"',"Producer exact current native state");
 contains(bind,'whole_compact_carrier_custody=str(self.out/self.spec["paths"]["compact_archive"])',"Producer exact compact input path");
 contains(bind,'accepted_next18_root=str(parent_root)',"Producer admitted349 input root");
 contains(bind,'whole_next18_carrier_custody=str(self.out/self.spec["paths"]["derived_next18_archive"])',"Producer single temporary349 path");
 contains(exec,'binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),',"Actual materialization update starts at input/runtime");
 contains(exec,'whole_current_carrier_custody=str(prepared.archive))',"Actual materialization update ends at whole compact path");
 contains(exec,'receipts/materialized-component-binding.json',"Producer retains the exact effective binding");
 contains(V,'["input_root","runtime_root","whole_current_carrier_custody"]',"Verifier allows only three materialization substitutions");
 contains(nativeV,'["input_root","runtime_root","whole_current_carrier_custody"]',"Existing native verifier uses same three substitutions");
 same(BT.accepted_next18,S.accepted_next18,"Native binding template and host use same admitted349 authority");
 same(BT.parent,scope.admitted_parent,"Base25 authority remains literal");
 same(BT.compact_parent,scope.accepted_next18_requirement.bound_compact_parent,"Local320 authority remains literal");
 req(S.parent.role==="CUSTODY_ONLY_NO_AUDIT_OR_REMAINING3_NATIVE_CREDIT"&&S.parent.root_native_admission===null&&S.parent.independent_native_review===null,"Audit362 is custody-only in the selected producer");
 req(S.accepted_next18.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&norm(S.accepted_next18.root_admission_record).computed_git_blob==="3d16ce659a013504553e4b594dd2531a136f3ecd"&&norm(S.accepted_next18.independent_review_record).computed_git_blob==="af055d51611849b9d1dc484f0ca585973eaf4b85","Exact accepted349 Root/peer remains mathematical authority");
 const cfg=S.host_binding_export;
 req(cfg.prefix==="FULL34_HOST_BINDING"&&cfg.first_transfer_id===8600000000&&cfg.schema==="p196-full34-host-original-component-bindings-export-v1","Exact producer namespace/schema/transfer base");
 same(cfg.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],"Exact two original binding names");
 req(cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.wall_seconds===20,"Exact finite binding-export limits");
 for(const s of ['"native_raw_members_added": 0','"original_bytes_rewritten": 0','"missing_originals_synthesized": 0','"provider_requests": 0','"native_processes": 0'])contains(exporter,s,"Producer unchanged binding-report field "+s);
 contains(D,'report.native_raw_members_added===0',"Decoder uses genuine native_raw_members_added");
 contains(V,'report.native_raw_members_added===0',"Host gate uses genuine native_raw_members_added");
 req(!D.includes("report.native31_members_added")&&!V.includes("report.native31_members_added"),"Incorrect legacy report lookup is absent");
 contains(D,'native31_files_added:0',"Inherited return zero-added field preserved explicitly");
 contains(D,'expected.require_both===true',"Strict complete-binding gate remains available");
 contains(D,'files.length===2&&incomplete.length===0&&reports.length===1',"Strict decoder requires both originals and report");
 contains(D,'U.assertIdentity(record,normalize(t.begin.record),t.begin.member)',"Decoder authenticates complete assembled original bytes");
 contains(D,'U.parseLosslessJSON(body)',"Decoder validates original JSON without rewriting");
 contains(D,'line=original.replace(/^\\uFEFF/,"")',"Only optional parsed timestamp BOM is removed");
 contains(D,'frameBytes<=4194304&&frameCount<=180',"Finite encoded frame count and bytes");
 contains(D,'r.bytes<=1048576',"Finite per-original raw bytes");
 contains(D,'total<=2097152',"Finite aggregate original bytes");
 contains(collect,'export_original_component_bindings(spec, out)',"Current collector calls separate original-binding exporter");
 req(collect.indexOf("export_original_component_bindings(spec, out)")<collect.indexOf("os.rename(path, target)"),"Original binding export precedes custody relocation");
 same(C.separate_binding_export.transfer_ids,[8600000000,8600000001],"Contract exact two transfer IDs");
 req(C.separate_binding_export.strict_report_field==="native_raw_members_added"&&C.separate_binding_export.inherited_zero_added_return_field==="native31_files_added","Contract distinguishes actual report from legacy zero-added return");

 contains(preflight,'and activation["state"] == "ROOT_BOUND_ONE_AUDIT_PRIMARY_FOR_FULL34"',"Exact producer active state");
 contains(preflight,'changed == {w["active_path"]: "A", w["activation_path"]: "M"}',"Only two activation paths");
 req(A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"Selected inactive execution stays NULL");
 req(T.required_null_fields.length===15&&T.required_null_fields.every(k=>T[k]===null),"All15 current input fields remain NULL");
 req(DT.log===null&&Object.values(DT.expected).every(v=>v===null),"All current decoder bindings remain NULL");
 same(C.current_host_input.unknown_fields,T.required_null_fields,"Contract exact unknown-current field list");
 req(I.current_execution===null&&I.current_original_log===null&&I.current_artifacts===null&&I.current_native_admission===null,"Source input contains no current synthetic observation");
 contains(V,'I.original_log_acquisition_requests===1',"Actual future LOG acquisition must be explicitly observed");
 contains(V,'I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false',"Host gate makes no current output ZIP acquisition claim");
 contains(V,'primary_binding_body:"ARTIFACT_ONLY"',"Primary binding body remains qualified");
 contains(V,'object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED"',"Binary object body remains qualified");

 contains(H,'print("FULL34_AUDIT_SOURCE "',"Source marker literal");
 contains(H,'print("FULL34_AUDIT_CUSTODY "',"Custody marker literal");
 contains(Q,'print("FULL34_AUDIT_COMPACT "',"Optional selection marker literal");
 for(const s of ['c.whole_audit_verified===true','c.retained_compact320_verified===true','current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1'])contains(V,s,"Actual custody field "+s);
 contains(collect,'"whole_audit_verified":verified',"Producer whole audit flag matches verifier");
 contains(collect,'"retained_compact320_verified":compact_verified',"Producer compact flag matches verifier");
 req(W.indexOf("id: primary")<W.indexOf("id: compact")&&W.indexOf("id: compact")<W.indexOf("name: Upload bounded nonrecursive compact companion"),"Workflow selects and uploads companion only after primary");
 contains(W,"if: \${{ always() && steps.primary.outcome == 'success' }}","Selection requires successful primary action");
 contains(W,"if: \${{ always() && steps.primary.outcome == 'success' && steps.compact.outputs.selected == 'true' }}","Companion upload requires complete successful selection");
 req((W.match(/continue-on-error: true/g)||[]).length===2,"Both optional stages are failure-isolated");
 contains(Q,'os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success"',"Selector checks primary outcome");
 contains(Q,'os.environ.get("PRIMARY_ARTIFACT_ID",""),os.environ.get("PRIMARY_ARTIFACT_DIGEST","")',"Selector uses actual primary action outputs");
 contains(Q,'matched == set(physical) and len(matched) == len(selected)+1',"Exact upload-root expansion equality");
 contains(Q,'Omit entire optional companion rather than truncate',"No optional truncation");
 contains(Q,'"whole349_is_in_this_companion":False',"Companion does not replace whole349 custody");
 contains(Q,'"status":"OMITTED_NO_PARTIAL_COMPANION_SELECTION"',"Explicit optional omission");
 contains(Q,'"native_acceptance_changed":False',"Optional omission cannot change native status");
 contains(V,'o.primary_artifact_id===primary.id',"Companion record matches actual primary ID");
 contains(V,'companion?"SELECTED_AND_UPLOADED_COMPLETE_COMPANION":"SELECTED_BUT_NO_COMPANION_ARTIFACT"',"Selection without uploaded artifact remains separate");
 contains(V,'companion===null,"No companion artifact without its genuine complete selection marker"',"No artifact credit without complete selection");
 contains(V,'manifest_body_in_primary:false',"Post-primary manifest never relabelled as part of primary");
 req(S.companion.max_files===2048&&S.companion.max_selected_bytes===1610612736&&S.companion.maximum_upload_roots===9&&S.companion.maximum_upload_path_bytes===4096,"Literal finite short-root companion contract");
 req(S.derived_archive.extract_once===true&&S.derived_archive.retained356_virtual_only===true&&S.derived_archive.retained352_virtual_only===true&&S.derived_archive.retire_only_after_complete_byte_authentication_and_component_close===true,"One protected temporary349 and virtual older carriers remain explicit");
 req(S.limits.parent_max_archive_bytes===12884901888&&S.limits.collection_total_bytes===17179869184,"Literal finite12GiB parent/16GiB current custody bounds");
 req(!V.includes("verifyA0Full34Actual(")&&!V.includes("decodeFull34PostAuditBindingOriginals("),"Host verifier does not invoke native verifier or binding decoder");
 req(Object.values(I.operations).every(x=>x===0),"No actual/synthetic, decoder, native, provider, ref or old-suite action");
 return{
  schema:"p196-a0-full34-post-audit-host-control-source-checks-v1",
  status:"PASS_SOURCE_ONLY_FULL34_POST_AUDIT_CONTROL_AND_BINDING_DECODER",
  check_count:checks.length,checks,
  selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.record])),
  inverse:I.inverse.record,inverse_counts:inv.counts,
  producer_records:{host:F[HP+"a0_full34_host.py"].record,spec:F[HP+"host-spec.json"].record,workflow:F[HP+"workflow.inactive.yml"].record,selector:F[HP+"compact_companion.py"].record,inactive:F[HP+"run-activation.json"].record},
  prospective_native_members:49,separate_original_bindings:2,
  current_fields_unbound:T.required_null_fields.length,
  unchanged_native_actual_verifier:I.native_actual.verifier.record,
  actual_or_synthetic_invocations:0,operations:I.operations
 };
}
