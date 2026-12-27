function reviewFoundation222OuterSourceIndependent(J,U){
  const checks=[];let group="input";
  const ok=(value,label)=>{if(!value)throw Error("Foundation222 independent source: "+group+": "+label);checks.push({group,check:label,pass:true});};
  const same=(a,b,label)=>ok(U.equalLosslessValues(a,b),label);
  const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const pin=(a,b,label)=>{U.assertIdentity(norm(a),norm(b),label);ok(true,label);};
  const auth=(w,label)=>{ok(w&&typeof w.body==="string"&&w.record,label+" complete body");pin(id(w.body),w.record,label+" whole byte identity");return w.body;};
  const json=(w,label)=>JSON.parse(auth(w,label));
  const has=(body,fragment,label)=>ok(body.includes(fragment),label);
  const all=(body,rows,label)=>rows.forEach((x,n)=>has(body,x,label+" ["+(n+1)+"]"));
  ok(J&&J.schema==="p196-independent-foundation222-outer-source-input-v1","independent input schema");
  const A=J.author_source_input,Q=J.supplement;
  ok(A.schema==="p196-foundation222-outer-controls-source-input-v1"&&Q.schema==="p196-independent-foundation222-outer-source-supplement-v1","exact source and supplement schemas");
  pin(id(JSON.stringify(A,null,2)+"\n"),{bytes:3220161,computed_git_blob:"6014f27bac04857d6a64832565dbb60256e3c25a",sha256:"9d9e7ddcba5e569f5d4366d49f6d1fc8c50df826c1cc6090aad666124bbb3129"},"seven-part original source assembly");
  const authorIndex=json(Q.author_index,"sole author index"),authorReview=json(Q.author_review,"whole author review"),authorChecks=json(Q.author_checks,"saved author checks"),definitionHistory=json(Q.author_definition_history,"saved author definition history");
  auth(Q.author_source_manifest,"original source manifest");auth(Q.author_source_loader,"original assembly-only loader");
  ok(Q.author_index.record.computed_git_blob==="7144841f6648f38edcb8c0a5cef2ee3e57e58ea2","sole immutable author index");
  ok(authorIndex.files.length+1===37&&authorIndex.total_publication_paths_including_index===37,"37 author publication paths including its index");
  ok(new Set(authorIndex.files.map(r=>r.path)).size===authorIndex.files.length,"author path uniqueness");
  ok(authorReview.status==="AUTHOR466_SOURCE_ONLY_NEW_OUTER_ADAPTER_PASS_UNINVOKED"&&authorChecks.passed===true&&authorChecks.check_count===466&&authorChecks.checks.every(c=>c.pass===true),"saved author466 evidence read without invocation");
  ok(authorReview.source_check.checker_invocations===1&&authorReview.source_check.old_source_gate_invocations===0,"author attempts retain one new gate and no historical replay");
  pin(authorReview.source_check.checks,Q.author_checks.record,"author review joins saved result");
  ok(definitionHistory.selected_adapter_changed===false&&definitionHistory.actual_reader_invocations===0&&definitionHistory.decoder_invocations===0,"pre-dispatch definition correction changed no selected executable");
  ok(A.current_execution===null&&A.current_originals===null&&A.current_result===null,"source input contains no current actual payload");
  for(const [k,v]of Object.entries(Q.operations))ok(v===0,"independent prohibited operation remains zero: "+k);
  const pool={...A.inverse.body_pool,...A.support_pool};
  ok(Object.keys(A.inverse.body_pool).length===10&&Object.keys(A.support_pool).length===20&&Object.keys(pool).length===30,"30 complete distinct source/interface bodies");
  group="whole-source";
  for(const [git,w]of Object.entries(pool)){auth(w,"pool "+git);ok(w.record.computed_git_blob===git,"pool key exact "+git);}
  const R={};
  for(const [role,record]of Object.entries(A.roles)){ok(own(pool,record.computed_git_blob),"selected role body exists: "+role);R[role]=pool[record.computed_git_blob];pin(R[role].record,record,"selected role "+role);}
  const expectedPins={reader:"473bca9672e4a2ac2ff63759eb5e84da799e974d",template:"0d27be42279127c8863f918a09988870b71dcb75",contract:"5c1be5f81b277871a2c420c4900cf65dd1f33a41",recipe:"31ce033713e6c7c3e9374b34ba6fbbe6045bc287",binding_decoder:"e2fe2bf72974b8609982ccc8c42d6a023376f515",decoder_template:"61457ba11caa867324c0a91072605d6654c7738c",native_reader:"26cb58799bab362e83bacca7d63fb1343211141a",native_template:"eaf7e5abb5a018063a776c2e9d406aa15a599b0b",fixed_host_source:"8ee1d5ef6734c2a55361901e23b7341f200e04e4",fixed_host_spec:"2733d40e46ee17dc91978b5387a24b4ba37a463d",fixed_host_workflow:"6498958eb88b2d1b1896f75fe943ba27720c7633",fixed_inactive_activation:"316549f2fa71d80416fdc6e184a7824f0b1429f8"};
  for(const[k,v]of Object.entries(expectedPins))ok(R[k].record.computed_git_blob===v,"literal selected identity "+k);
  ok(R.donor_reader.record.computed_git_blob==="a207a45c18cdd48d6dff4247f0ea988ab1fe5d02"&&R.donor_template.record.computed_git_blob==="8c22455a5fd6852765d3bff81b7c64a60eeab3b8","corrected donor executable and NULL template preserved");
  group="reversible-delta";
  pin(id(JSON.stringify(A.inverse,null,2)+"\n"),A.inverse_record,"whole embedded source inverse");
  ok(A.inverse_record.computed_git_blob==="c7f68792895dba123d582cdc7dd4edbd9389710e","literal full inverse");
  let stages=0;
  for(const pair of A.inverse.pairs){
    let body=pool[pair.before.computed_git_blob].body;
    pin(id(body),pair.before,pair.role+" before");
    for(const s of pair.stages){
      pin(id(body),s.before,pair.role+" "+s.label+" stage before");
      ok(Number.isSafeInteger(s.position)&&s.position>=0&&typeof s.removed==="string"&&typeof s.inserted==="string",pair.role+" positioned complete span");
      ok(body.slice(s.position,s.position+s.removed.length)===s.removed,pair.role+" exact removed span: "+s.label);
      body=body.slice(0,s.position)+s.inserted+body.slice(s.position+s.removed.length);
      pin(id(body),s.after,pair.role+" "+s.label+" stage after");stages++;
    }
    ok(body===pool[pair.after.computed_git_blob].body,pair.role+" complete selected after body");pin(id(body),pair.after,pair.role+" final identity");
    for(const s of [...pair.stages].reverse()){
      ok(body.slice(s.position,s.position+s.inserted.length)===s.inserted,pair.role+" inverse exact inserted span: "+s.label);
      body=body.slice(0,s.position)+s.removed+body.slice(s.position+s.inserted.length);pin(id(body),s.before,pair.role+" inverse identity: "+s.label);
    }
    ok(body===pool[pair.before.computed_git_blob].body,pair.role+" exact restored before body");
  }
  ok(A.inverse.pairs.length===5&&stages===20&&A.inverse.pair_count===5&&A.inverse.stage_count===20&&A.inverse.position_count===20,"five whole pairs and20 exact reversible spans");
  const reader=R.reader.body,donor=R.donor_reader.body,host=R.fixed_host_source.body,native=R.native_reader.body,controller=R.fixed_native_controller.body,workflow=R.fixed_host_workflow.body;
  const shared=body=>body.slice(body.indexOf("const same="),body.indexOf('req(I&&I.schema'));
  ok(shared(reader)===shared(donor),"complete byte/lossless/path helper block retained literally");
  Function(reader);ok(true,"new reader JavaScript definition parses without calling it");
  group="fixed-scope";
  const T=JSON.parse(R.template.body),S=JSON.parse(R.fixed_host_spec.body),scope=JSON.parse(R.fixed_native_scope.body),inactive=JSON.parse(R.fixed_inactive_activation.body),NB=JSON.parse(R.fixed_native_inactive.body),N=JSON.parse(R.native_template.body),C=JSON.parse(R.contract.body),recipe=JSON.parse(R.recipe.body),DT=JSON.parse(R.decoder_template.body);
  const fixedLiteral=JSON.parse(/^const FIXED=(.*);$/m.exec(reader)[1]),parentLiteral=JSON.parse(/^const PARENT_REPORTED=(.*);$/m.exec(reader)[1]);
  same(Object.keys(T.fixed).sort(),A.fixed_roles.slice().sort(),"template fixed role set");
  ok(A.fixed_roles.length===11,"exact11 fixed source/authority roles");
  for(const role of A.fixed_roles){pin(T.fixed[role].record,R["fixed_"+role].record,"template full role "+role);ok(T.fixed[role].body===R["fixed_"+role].body,"template complete literal body "+role);pin(fixedLiteral[role],R["fixed_"+role].record,"reader FIXED role "+role);}
  same(C.current_source_approval.selected,fixedLiteral,"Root approval exact11 selected role map");
  same(parentLiteral,S.parent,"reader literal parent equals frozen spec");
  ok(S.state==="ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"&&S.root_authority_source_pending===false&&S.component_source_files_pending===false,"operative spec state matches entry precondition");
  same([S.counts.new_modules,S.counts.full_endpoints,S.counts.explicit_arguments,S.counts.native_stages,S.counts.success_native_originals],[2,9,222,6,49],"exact new scope counts");
  same(scope.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[32,15,19,29,30,20,20],[29,28]],"nine complete binder arities");
  same(scope.targets.map(t=>t.imports),[["P196.Foundations.LychrelDigitSums"],["P196.Foundations.LychrelDigitSums"]],"Foundation-only imports");
  same(S.component.native_counts,scope.counts,"whole host/native counts");
  same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"fresh scope prior0");
  same(S.native_prior_debits,scope.prior_native_costs,"host prior0 matches native");
  same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"finite unchanged native group caps");
  same(S.native_group_caps,scope.native_group_caps,"host/native caps");
  same(S.native_limits,scope.limits,"host/native process limits");
  same(S.runtime,scope.runtime,"whole exact R95 contract");
  pin(S.runtime_archive_record,scope.exact_runtime_zip_record,"exact direct runtime archive");
  same(C.native.context_progression,[{objects:1,files:2},{objects:1,files:6},{objects:3,files:8}],"strict context progression in contract");
  same([scope.counts.retained_parent_objects,scope.counts.retained_parent_context_files,scope.counts.initial_context_objects,scope.counts.initial_context_files,scope.counts.final_context_objects,scope.counts.final_context_files],[1,2,1,6,3,8],"strict native context counts");
  same(S.foundation.context,scope.foundation_context,"Foundation pair only");
  for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])ok(scope.counts[k]===0,"closed scope no duplicate work "+k);
  same(Object.keys(NB).sort(),S.component.binding_keys.slice().sort(),"exact23 current-binding keys");
  ok(S.component.binding_keys.length===23&&S.foundation_copy_contract.required_fields.length===30,"binding23 and copy30");
  same(Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,S.foundation_copy_contract[k]])),scope.foundation_copy_contract,"producer/native copy contract exact");
  ok(S.source_files.length===30&&S.source_preflight_count===33&&S.source_runtime_file_count===34,"selected source30/preflight33/runtime34");
  ok(new Set(S.source_files.map(r=>r.path)).size===30,"unique supplied source paths");
  for(const row of S.source_files){ok(row.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/")&&!row.path.split("/").some(p=>p==="."||p===".."),"repository-relative selected source path "+row.path);}
  for(const key of ["controller","scope","inactive_binding"])pin(S.component[key],R[{controller:"fixed_native_controller",scope:"fixed_native_scope",inactive_binding:"fixed_native_inactive"}[key]].record,"host current native role "+key);
  group="runtime-parent-only";
  const pa=JSON.parse(R.fixed_parent_authority.body),original=JSON.parse(R.fixed_parent_original_authority.body),peer=JSON.parse(R.fixed_parent_peer.body),fa=JSON.parse(R.fixed_foundation_authority.body);
  const removeQ=o=>Object.fromEntries(Object.entries(o).filter(([k])=>k!=="qualification"));
  same(removeQ(pa),removeQ(original),"operative parent preserves every original non-qualification field");
  same(pa.execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,S.parent[k]])),"past failed execution exact");
  ok(pa.execution.terminal_conclusion==="failure"&&S.parent.native_acceptance_required===false&&S.parent.parent_native_adoption_record===null,"failed parent is runtime-only authority");
  same(pa.compact_artifact,{...S.parent.artifact,name:S.parent.artifact_name},"selected uploaded wrapper");
  same(pa.primary_artifact,S.parent.primary_artifact,"distinct historical primary");
  ok(pa.compact_artifact.id!==pa.primary_artifact.id&&pa.compact_artifact.bytes!==S.parent.inner_archive_record.bytes,"wrapper, inner ZIP and old primary distinct");
  same(pa.qualification,{only_runtime_and_existing_foundation_authorized:true,parent_native_admission_required:false,compact_completed_prefix_is_new_admission:false,archive_body_held:false,compact_binding_body_held:false,creation_body_held:false,current_intake_requests:0,current_native_calls:0},"exact eight-field operative runtime qualification");
  pin(peer.root_runtime_authority_record,R.fixed_parent_original_authority.record,"independent peer binds original authority");
  same(peer.execution,pa.execution,"independent parent execution");
  for(const key of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","root_custody_review_record","original_job_log_record","terminal_jobs_record","artifact_metadata_record"])pin(peer[key],pa[key],"parent peer exact observed record "+key);
  same(peer.copied_Foundation_records,scope.foundation_context,"runtime-only peer exact old Foundation");
  same(peer.exact_runtime_contract,scope.runtime,"runtime-only peer exact R95");
  ok(peer.qualification.whole_member_bijection_verified_by_this_review===false&&peer.qualification.physical_wrapper_inner_archive_binding_runtime_authentication_required_before_first_use===true&&peer.qualification.proof_credit_from_runtime_custody===0,"reported parent custody never substitutes for first intake");
  for(const k of ["archive_body_held","inner_archive_body_held","compact_binding_body_held","primary_binding_body_held","creation_body_held","runtime_retirement_body_held"])ok(peer.qualification[k]===false,"parent payload unheld "+k);
  ok(S.compact_intake.wrapper_regular_files===2&&S.compact_intake.whole_wrapper_copies===1&&S.compact_intake.inner_archive_virtual===true&&S.compact_intake.physical_inner_archive_copies===0,"one physical wrapper and virtual inner");
  same(S.compact_intake.wrapper_regular_members,["foundation177-reusable.zip","compact-creation.json"],"two exact wrapper members");
  ok(S.compact_intake.full_inner_inventory_required&&S.compact_intake.unlisted_member_allowed===false&&S.compact_intake.creation_only_allowed_for_intake===false&&S.compact_intake.failed_or_omitted_creation_allowed_for_intake===false,"only a complete usable parent can enter native preparation");
  pin(fa.source,S.foundation.source_record,"old Foundation source identity");pin(fa.object,S.foundation.object_record,"old Foundation object identity");
  all(reader,['p.terminal_conclusion==="failure"','p.native_acceptance_required===false','p.parent_native_adoption_record===null','parentPeer.qualification.proof_credit_from_runtime_custody===0','parent_completed_prefix_objects_installed_into_native:0','parent_completed_prefix_payload_read_by_this_verifier:false'],"runtime-only no parent proof admission");
  group="null-and-current-execution";
  ok(Object.values(T.execution).every(v=>v===null)&&Object.keys(T.execution).length===6,"six current execution fields remain NULL");
  for(const k of ["runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])ok(T[k]===null,"current original slot remains NULL "+k);
  ok(T.original_log_acquisition_requests===0&&T.current_output_archive_body_requests===0&&T.current_output_archive_bodies_held===false,"template has no actual acquisitions");
  pin(T.source_verifier,R.reader.record,"template selected outer pin");
  same(T.source_entry,"verifyFoundation222Reusable177Outer(I,U)","outer exact entry");
  ok(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===S.parent.artifact.id,"parent bound while current activation inactive");
  for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])ok(inactive[k]===null,"inactive current authority NULL "+k);
  ok(Object.values(S.future).every(v=>v===null),"frozen spec future fields NULL");
  all(reader,['e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome)','e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id','job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit','job.head_branch===spec.branch&&job.status==="completed"','job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name','same(rootSourceReview.selected,SELECTED,','rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0','clearance.base_commit===e.base_commit','clearance.parent_artifact.id===p.artifact.id','clearance.parent_artifact.bytes===p.artifact.bytes','clearance.parent_artifact.sha256===p.artifact.sha256','clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false','same(I.activation_delta.parents,[e.base_commit]','delta.length===2','activeRow.before===null','activationRow.before.sha===norm(I.fixed.inactive_activation.record).computed_git_blob','activationRow.after.sha===norm(I.activation.record).computed_git_blob'],"current identity and exact activation guards");
  for(const [key,obj]of [["current_source_approval",C.current_source_approval],["first_intake_clearance",C.first_intake_clearance]]){has(reader,'schema==="'+obj.schema+'"',"exact "+key+" schema");has(reader,'status==="'+obj.status+'"',"exact "+key+" status");ok(obj.current_record===null,"future "+key+" record remains NULL");}
  all(reader,['U.assertIdentity(logRecord,norm(I.original_log.record)','safeInt(I.original_log_acquisition_requests,1)','I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false','const actualPathsObserved=safeAbs(I.runner_temp)','actualPathsObserved||e.terminal_outcome==="FAILURE"'],"original LOG and honest unavailable-path boundary");
  const titles=[...reader.matchAll(/(?:checkout|source|native|collect|upload):"([^"]+)"/g)].map(m=>m[1]);
  ok(titles.length===5,"five exact current workflow step titles");
  for(const title of titles)has(workflow,"name: "+title,"workflow emits exact step "+title);
  ok(!workflow.includes("Select optional")&&!workflow.includes("Upload optional"),"no optional current compact workflow");
  has(workflow,'name: foundation222-reusable177-${{ github.run_id }}-${{ github.run_attempt }}',"exact one primary name");
  group="producer-marker-and-receipt-interface";
  for(const marker of ["FOUNDATION222_SOURCE","FOUNDATION222_CUSTODY","FOUNDATION222_HOST_FAILURE"]){has(host,'print("'+marker+' "',"producer marker "+marker);has(reader,'marker("'+marker+'")',"consumer marker "+marker);}
  has(controller,'print("FOUNDATION222_ATTEMPT "',"native attempt marker emitted");has(reader,'marker("FOUNDATION222_ATTEMPT")',"native attempt marker read");
  all(host,['"new_source_compiles":2','"same_object_replays":2','"full_audits":2','"full_endpoints":9','"explicit_arguments":222','"selected_files":len(source["source_records"])','"observed_free_bytes_before_intake":source["observed_free_bytes_before_intake"]','"minimum_free_bytes_before_intake":source["minimum_free_bytes_before_intake"]'],"literal source marker fields");
  all(reader,['s.selected_files===spec.source_preflight_count','s.new_source_compiles===2&&s.same_object_replays===2&&s.full_audits===2&&s.full_endpoints===9&&s.explicit_arguments===222','s.observed_free_bytes_before_intake>=spec.limits.minimum_free_bytes_before_intake','s.minimum_free_bytes_before_intake===spec.limits.minimum_free_bytes_before_intake'],"source marker finite observations");
  for(const field of ["whole_current_compact_verified","reusable177_parent_authenticated","exact_runtime_archive_verified","request_counts","fallback_upload_paths","observed_runtime_retirement","inner_archive_virtual","physical_inner_archive_copies","parent_target_native_admission","native_acceptance"]){has(host,'"'+field+'":',"producer custody field "+field);has(reader,field,"consumer custody field "+field);}
  all(reader,['c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths)','c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests','safeInt(v)&&v<=1','c.native_acceptance===false','c.reusable177_parent_authenticated','c.whole_current_compact_verified===true&&c.exact_runtime_archive_verified===true'],"genuine bounded custody conditions");
  all(host,['"root_input_review":self.source["root_host_review"]','"current_host_source_review":self.source["root_host_review"]','"current_carrier_record":native_pin(self.archive_record)','"current_runtime_archive_record":native_pin(self.runtime_archive_record)','"copied_files":self.spec["foundation"]["context"]','"foundation_copy_receipt_record":native_pin(self.foundation_copy_record)','"job_name":self.spec["workflow"]["job_key"]','"whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"])'],"emitted binding/copy authority fields");
  all(reader,['same(b,expected,"Exact23-field native binding','Object.keys(b).length===23','currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256','U.assertIdentity(norm(b.foundation_copy_receipt_record),copyOriginal.record','same(r.copied_files,scope.foundation_context','for(const key of ["current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated"])req(r[key]===true','r.project_objects_installed===1&&r.project_files_installed===2&&r.native_acceptance_claimed===false'],"consumed binding/copy exact joins");
  group="native49-and-separate2";
  const members=[...scope.output_contract.extra_native_members];
  for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;members.push(n+".json");for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+suffix);}
  for(let i=1;i<=6;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+suffix);for(const dir of ["stage-inputs","stage-results"])members.push(dir+"/"+n+".json");}
  ok(members.length===49&&new Set(members).size===49,"derive literal49 from6x6+2x5+3");
  same(members,A.expected_native_members,"author source exact expected native inventory");same(members,C.native.success_members,"contract exact expected native inventory");
  same(scope.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"],"six strict new stages");
  for(const extra of scope.output_contract.extra_native_members){has(reader,extra,"reader exact native extra "+extra);has(controller,extra,"producer exact native extra "+extra);}
  same(S.host_binding_export,C.original_transport.separate,"same separate producer contract");
  same(S.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"two separate member roles");
  ok(S.host_binding_export.first_transfer_id===9900000000&&S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384&&S.host_binding_export.native_raw_members_added===0,"literal transfer IDs and chunk sizes");
  for(const field of ["per_file_bytes","total_original_bytes","console_bytes","wall_seconds"])ok(S.host_binding_export[field]==={per_file_bytes:1048576,total_original_bytes:2097152,console_bytes:4194304,wall_seconds:20}[field],"separate finite cap "+field);
  all(reader,['native.schema==="p196-original18-native-raw-decoder-result-v1"','native.files.length<=49','native.file_count===native.files.length','expectedNative.includes(file.member)','U.decodeCanonicalBase64(file.base64)','U.assertIdentity(U.rawIdentity(raw),norm(file.record)','raw.length<=8388608','native.raw_bytes<=25165824','begin.chunk_bytes===32768','begin.chunks===Math.ceil(raw.length/32768)','same(begin,complete,','native.original_log','bindings.original_log','native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"','empty(native.errors)&&empty(native.missing_members)&&empty(native.incomplete_transfers)','native.files.length===49&&expectedNative.every(n=>own(nativeFiles,n))'],"native original-only bounded framing");
  all(reader,['bindings.schema==="p196-foundation222-host-binding-copy-originals-decoded-v1"','bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1','bindings.native_raw_members_added===0','bindings.missing_bytes_synthesized===0','FOUNDATION222_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT)','same(bindings.reports,actualReports','f.transfer_id===exportCfg.first_transfer_id+slot','b.run_id===String(e.run_id)&&b.attempt==="1"','rows[0]===begin[0]&&rows[rows.length-1]===complete[0]','chunks.length===b.chunks','v.index===j&&v.count===b.chunks','U.equalBytes(reconstructed,bytes)','r.native_raw_members_added===0','r.original_bytes_rewritten===0','r.missing_originals_synthesized===0','Object.keys(r.files).sort()','r.missing_originals.every(n=>exportCfg.members.includes(n)&&!own(r.files,n))'],"separate complete bytes, current execution and missing-original honesty");
  const dd=JSON.parse(R.binding_decoder_delta.body);let adapted=R.old_binding_decoder.body;
  for(const [before,after]of dd.literal_substitutions){ok(adapted.includes(before),"decoder exact retained substitution "+before);adapted=adapted.split(before).join(after);}
  ok(adapted===R.binding_decoder.body,"Root decoder differs only by its four literal namespace/ID substitutions");
  same(dd.host_export_contract,S.host_binding_export,"Root decoder delta matches current exporter");
  same(DT.expected,{log_record:null,source_commit:null,run_id:null,attempt:null,require_both:null},"separate decoder all current input NULL");
  ok(DT.log===null&&DT.invocations===0,"separate decoder remains uninvoked");
  pin(DT.decoder,R.binding_decoder.record,"decoder template selected pin");
  all(R.binding_decoder.body,['U.assertIdentity(U.rawIdentity(logBytes),normalize(expected.log_record)','expected.require_both===true','files.length===2&&incomplete.length===0&&reports.length===1','report.native_raw_members_added===0','U.parseLosslessJSON(body)','U.equalBytes(U.utf8Encode(body),raw)','missing_bytes_synthesized:0'],"unchanged exact decoder guards");
  group="bridge-and-failure-boundary";
  const bridgeStart=reader.indexOf("const bridge=nativeReady?{")+"const bridge=nativeReady?{".length,bridgeEnd=reader.indexOf("\n}:null;",bridgeStart),bridgeText=reader.slice(bridgeStart,bridgeEnd);
  function topKeys(body){let depth=0,quote=null,escape=false,start=0,parts=[];for(let i=0;i<body.length;i++){const c=body[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==="'"||c==='"'||c==="`"){quote=c;continue;}if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===","&&depth===0){parts.push(body.slice(start,i));start=i+1;}}parts.push(body.slice(start));return parts.map(p=>/^\s*([A-Za-z_]\w*)\s*:/.exec(p)).map(m=>m&&m[1]);}
  const bridgeKeys=topKeys(bridgeText),external=Object.keys(N.external_expected);
  ok(bridgeStart>=0&&bridgeEnd>bridgeStart&&bridgeKeys.length===22&&bridgeKeys.every(Boolean),"literal22-field bridge extracted without invoking reader");
  same(bridgeKeys,external,"bridge exact native external field order");same(bridgeKeys,C.native_bridge.fields,"contract exact native fields");same(bridgeKeys,recipe.native_bridge.fields,"recipe exact native fields");
  ok(Object.values(N.external_expected).every(v=>v===null)&&N.raw_files===null,"closed native template current fields and raw files NULL");
  same(C.native_bridge.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"],"exact three materialization paths");
  same(recipe.native_bridge,C.native_bridge,"recipe and contract whole bridge semantics");
  all(bridgeText,['host_run_binding_record:norm(I.activation.record)','host_actual_output_review:null','job_name:spec.workflow.job_key','component_binding_original:{record:currentBinding.record,body:currentBinding.body}','foundation_copy_original:{record:copyOriginal.record,body:copyOriginal.body}','current_carrier_expected:currentCarrier','materialization_paths:materialization','raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))'],"typed bridge genuine authority roles");
  all(native,['keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]','same(binding[k],e.materialization_paths[k]','pinned(binding.current_carrier_record,e.current_carrier_expected','pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record','for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k]','require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome)'],"unchanged native bridge consumes the emitted field semantics");
  all(reader,['const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved','const fullHostCandidate=e.terminal_outcome==="SUCCESS"','primary!==null&&nativeReady&&completeNative49&&parentNative!==null&&acceptance!==null&&attempt!==null','attempt.status===successState&&attempt.failure===null','attempt.completed_prefix_requires_separate_root_and_peer_admission===false','Object.keys(attempt.accepted_fresh_modules).length===2','Object.keys(attempt.completed_stage_records).length===6&&empty(attempt.raw_export_errors)','if(attempt){','if(parentNative){','if(acceptance){','OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION','mathematical_admission:false,current_project_object_admission:false','canonical_ledger_entries_added:0','current_optional_compact_defined:false'],"strict success versus honest genuine partial output");
  all(reader,['artifacts.total_count<=1','const primaryName="foundation222-reusable177-"+e.run_id+"-"+e.attempt','a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit','a.id!==p.artifact.id&&a.id!==p.primary_artifact.id','if(primary)req(steps.upload.conclusion==="success"','else req(steps.upload.conclusion!=="success"'],"one observed current primary only");
  ok(!reader.includes('marker("FOUNDATION177_REUSABLE_COMPACT")')&&!reader.includes('compactStep')&&!reader.includes('const compactMarker='),"donor optional output branch absent");
  ok(reader.lastIndexOf("check_count:checks.length")>reader.lastIndexOf("norm(")&&reader.match(/check_count:checks\.length/g).length===1,"check_count is evaluated after every normalization check");
  ok(!/(?:^|[^.\w])(?:fetch|exec|spawn|require)\s*\(/m.test(reader)&&!/\b(?:fetch|spawn|XMLHttpRequest|WebSocket|child_process|exec_command)\b/.test(reader),"outer source has no direct I/O or process call");
  pin(C.native.selected_reader,R.native_reader.record,"contract closed native source");pin(C.native.selected_template,R.native_template.record,"contract closed native template");
  same(recipe.entries,C.entries,"recipe exact source entries");
  has(recipe.exact_call_sources.separate,"log_record:input.original_log.record","recipe supplies mandatory original LOG record");
  has(recipe.exact_call_sources.generic,"expectedChunkBytes:32768","recipe explicit native chunk protocol");
  ok(!recipe.exact_call_sources.generic.includes("expectedFiles"),"diagnostic decoder call does not demand absent success members");
  for(const [k,v]of Object.entries(C.operations))ok(v===0,"contract operation remains zero "+k);
  for(const [k,v]of Object.entries(recipe.invocations))ok(v===0,"recipe invocation remains zero "+k);
  const groups=[...new Set(checks.map(c=>c.group))];
  return{schema:"p196-independent-foundation222-outer-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_FOUNDATION222_OUTER_INTERFACE",passed:true,checks,groups,group_count:groups.length,selected:A.roles,whole_source_bodies:30,inverse:{record:A.inverse_record,pairs:5,stages:20,positions:20,bidirectional_restoration:true},scope:{modules:2,full_endpoints:9,explicit_arguments:222,native_stages:6,native_originals:49,separate_originals:2,bridge_fields:22,current_source_roles:11,parent_runtime_only:true},current_execution:null,current_originals:null,current_result:null,operations:{independent_source_checker_invocations:1,author_gate_reexecutions:0,old_gate_reexecutions:0,actual_reader_invocations:0,native_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_runs:0,provider_original_requests:0,archive_requests:0,ref_mutations:0},authorship:Q.review_boundary.independence,check_count:checks.length};
}
