function checkCritical3OuterActualSourcePeerCore(I,U){
 const checks=[];const req=(v,m)=>{if(!v)throw Error("Critical3 outer actual source peer: "+m);checks.push(m);};
 const eq=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 function body(w,label){req(w&&typeof w.body==="string",label+" complete body");const id=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));U.assertIdentity(id,norm(w.record),label);checks.push(label+" exact whole bytes");return w.body;}
 function json(w,label){return JSON.parse(body(w,label));}
 function has(s,part,label){req(s.includes(part),label);}
 function lacks(s,part,label){req(!s.includes(part),label);}
 function once(s,part,label){const p=s.indexOf(part);req(p>=0&&s.indexOf(part,p+part.length)<0,label);return p;}
 function span(s,start,end,label){const a=once(s,start,label+" start"),b=s.indexOf(end,a+start.length);req(b>a,label+" end");return s.slice(a,b);}
 function constJSON(s,name){const a=once(s,"const "+name+"=","Literal constant "+name)+name.length+7;const b=s.indexOf(";",a);req(b>a,"Terminated JSON constant "+name);return JSON.parse(s.slice(a,b));}
 function pyMethod(s,name){const lines=s.split("\n"),a=lines.findIndex(x=>new RegExp("^    def "+name+"\\(").test(x));req(a>=0,"Producer method "+name);let b=a+1;for(;b<lines.length;b++)if(/^(?:    def |def |class )/.test(lines[b]))break;return lines.slice(a,b).join("\n");}
 function pyTop(s,name){const lines=s.split("\n"),a=lines.findIndex(x=>new RegExp("^def "+name+"\\(").test(x));req(a>=0,"Producer top function "+name);let b=a+1;for(;b<lines.length;b++)if(/^(?:def |class )/.test(lines[b]))break;return lines.slice(a,b).join("\n");}
 function topKeys(s){const a=s.indexOf("{"),z=s.lastIndexOf("}");req(a>=0&&z>a,"Complete literal object for key projection");let q=null,escape=false,d=0,start=a+1,parts=[];for(let i=a+1;i<z;i++){const c=s[i];if(q){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===q)q=null;continue;}if(c==='"'||c==="'"||c.charCodeAt(0)===96){q=c;continue;}if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(c===","&&d===0){parts.push(s.slice(start,i));start=i+1;}}parts.push(s.slice(start,z));return parts.map(p=>{const m=/^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:/.exec(p);req(!!m,"Explicit literal object key");return m[1];});}
 req(I&&I.schema==="p196-critical3-outer-actual-independent-source-input-v1","Exact source-only independent input");
 const v=body(I.verifier,"Selected outer actual verifier"),t=json(I.template,"Selected NULL-current template"),d=body(I.binding_decoder,"Unchanged separate binding/copy decoder");
 req(norm(I.verifier.record).computed_git_blob==="cf8b6ad263f7a81d6b9e291d178c2c591dd3f9ba","Exact selected cf8b reader");
 req(norm(I.template.record).computed_git_blob==="ab463e06ee15cc0f3c8127dbc1d4bc53d5f3b899","Exact selected ab46 template");
 req(norm(I.binding_decoder.record).computed_git_blob==="065a09909b05da35a0b5f8e36ac347858bde07e8","Exact unchanged separate decoder");
 new Function(v);new Function(d);checks.push("Selected new reader and separate decoder parse as JavaScript without invoking either");
 const fixed=constJSON(v,"FIXED"),selected=constJSON(v,"SELECTED_BOUND");
 eq(Object.keys(t.fixed).sort(),Object.keys(fixed).sort(),"Exactly ten frozen baseline roles");
 req(Object.keys(fixed).length===10&&Object.keys(selected).length===5,"Fixed10 and selected5 roles are distinct and finite");
 for(const [k,r]of Object.entries(fixed)){body(t.fixed[k],"Embedded fixed "+k);eq(norm(t.fixed[k].record),norm(r),"Reader fixed constant matches whole "+k);}
 for(const [k,r]of Object.entries(selected)){body(t[k],"Embedded selected "+k);eq(norm(t[k].record),norm(r),"Reader selected constant matches whole "+k);}
 const current=["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
 eq(Object.keys(t).filter(k=>t[k]===null).sort(),current.slice().sort(),"All15 actual-current fields NULL with no fabricated output");
 eq(t.qualification.current_fields,current,"Template explicitly lists the same15 current fields");
 for(const k of current)req(t[k]===null,"Unbound actual input "+k);
 eq(norm(t.source_verifier),norm(I.verifier.record),"Template selects exact reader bytes");
 req(t.source_entry==="verifyCriticalAncestry3ActualHostBoundary(input,U)","Literal actual-host entry");
 const spec=JSON.parse(t.host_spec.body),h=t.host_source.body,w=t.host_workflow.body;
 const scope=JSON.parse(t.fixed.component_scope.body),nativeTemplate=JSON.parse(t.fixed.component_binding_template.body);
 body(I.native_verifier,"Literal separate native67 verifier");const nativeActualTemplate=json(I.native_template,"Literal separate native67 NULL template");
 req(norm(I.native_verifier.record).computed_git_blob==="66bcbd42ae96d944edc79f02e3f726e00729099d"&&norm(I.native_template.record).computed_git_blob==="777427411ddad6039cc3fd50e9f43d673c9bc80a","No native-reader or native-template mutation");
 eq(norm(t.qualification.native_verifier),norm(I.native_verifier.record),"Template exact native reader reference");
 eq(norm(t.qualification.native_template),norm(I.native_template.record),"Template exact native NULL template reference");
 eq(norm(t.qualification.binding_decoder),norm(I.binding_decoder.record),"Template exact separate decoder reference");
 body(I.generic_decoder,"Literal generic native raw decoder");
 req(norm(I.generic_decoder.record).computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","No generic raw protocol change");
 eq(norm(t.qualification.generic_decoder),norm(I.generic_decoder.record),"Template exact generic decoder reference");
 for(const k of ["actual_verifier_invocations","decoder_invocations","synthetic_fixtures","provider_requests","native_actions"])req(t.qualification[k]===0,"Template source-only zero "+k);
 eq(spec.component.native_counts,scope.counts,"Outer declaration uses exact selected native counts");
 req(scope.counts.fresh_modules===3&&scope.counts.new_full_endpoints===6&&scope.counts.explicit_arguments===27&&scope.counts.native_stages===9,"Exact ancestry scope3/6/27/9");
 req(scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===8&&scope.counts.final_context_objects===4&&scope.counts.final_context_files===11,"Strict Foundation1/2 to1/8 to4/11");
 eq(spec.native_group_caps,scope.native_group_caps,"Outer preserves literal1200 group cap");
 eq(spec.native_prior_debits,scope.prior_native_costs,"Outer preserves genuine zero prior attempts");
 json(I.prior_binding_peer,"Previously completed independent518 binding review");json(I.prior_native_peer,"Previously completed independent539 native-reader review");
 req(norm(I.prior_binding_peer.record).computed_git_blob==="b8af776a19618c58238d4796e7d57cd75751383f","Reuse exact binding518 review without its checker");
 req(norm(I.prior_native_peer.record).computed_git_blob==="358f60b1c8b5eacce26b670a88f0ab5d4aebc372","Reuse exact native539 review without its checker");
 for(const [part,label]of [
  ['const SELECTED_BOUND=',"Whole selected parent-bound runtime is pinned before current inputs"],
  ['for(const [role,pin]of Object.entries(SELECTED_BOUND))',"All five parent-bound roles authenticated"],
  ['const value=JSON.parse(p.body);',"Authored historical wrappers use JSON.parse after byte authentication"],
  ['return U.parseLosslessJSON(p.body).value;',"Genuine current JSON uses lossless parsing"],
  ['const sizes=["bytes","size"]',"Explicit size aliases"],
  ['const hashes=["computed_git_blob","git_blob"]',"Explicit Git identity aliases"],
  ['sizes.every(x=>Number.isSafeInteger(x)&&x>=0&&x===sizes[0])',"Conflicting size aliases rejected"],
  ['hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])',"Conflicting Git aliases rejected"],
  ['Object.values(spec.future).every(v=>v===null)',"Source template keeps all execution observations external"],
  ['spec.state==="ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3"',"Selected parent binding state required"],
  ['req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false',"No unrequested output archive payload claim"],
  ['safeInt(I.original_log_acquisition_requests,1)',"Original LOG request count explicit, no invented uniqueness"],
  ['U.assertIdentity(logRecord,norm(I.original_log.record)',"Whole original LOG byte authentication"],
  ['U.assertIdentity(norm(native.original_log),logRecord',"Native extraction joins exact same original LOG"],
  ['U.assertIdentity(norm(bindings.original_log),logRecord',"Separate extraction joins exact same original LOG"]
 ])has(v,part,label);
 const titleBody=span(v,"const titles={","const steps={};","Exact current step names");
 const titles=Array.from(titleBody.matchAll(/(?:checkout|source|native|collect|upload):"([^"]+)"/g),m=>m[1]);
 req(titles.length===5&&new Set(titles).size===5,"Exactly five current producer step roles");
 for(const name of titles)once(w,"- name: "+name,"Exact workflow and reader step "+name);
 has(v,'job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name',"Current workflow and display job are literal");
 has(v,'e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")',"Observed terminal metadata controls outcome");
 has(v,'Object.values(steps).every(s=>s.conclusion==="success")',"Success requires all current native and custody steps");
 has(v,'same(I.activation_delta.parents,[e.base_commit]',"Exactly one observed clean-base activation parent");
 has(v,'delta.length===2&&new Set(delta.map(r=>r.path)).size===2',"Exactly two activation changed paths");
 for(const name of ["activeRow.before===null","activationRow.before.sha===norm(I.inactive_activation.record).computed_git_blob","activationRow.after.sha===norm(I.activation.record).computed_git_blob"])has(v,name,"Exact activation tree relation "+name);
 const preflight=pyTop(h,"main");
 for(const [k,n]of Object.entries({new_source_compiles:3,same_object_replays:3,full_audits:3,full_endpoints:6,explicit_arguments:27,planned_foundation_objects:1,provider_requests:0})){has(preflight,'"'+k+'":'+n,"Producer preflight scalar "+k);has(v,"s."+k+"==="+n,"Reader preflight scalar "+k);}
 for(const k of ["restored_project_objects","Foundation_restoration","old31_restoration"]){has(preflight,'"'+k+'":0',"Producer preflight zero "+k);has(v,'"'+k+'"',"Reader preflight zero-loop field "+k);}
 has(v,'req(s[k]===0,"Preflight has not yet restored project objects "+k)',"Reader requires all preflight restoration zeros");
 has(v,'s.selected_files===22',"Exact source preflight22");has(h,'require(len(records) == 22',"Producer source preflight22");
 for(const k of ["ANCESTRY3_RUNTIME_COMPANION_SOURCE","ANCESTRY3_RUNTIME_COMPANION_CUSTODY","ANCESTRY3_RUNTIME_COMPANION_HOST_FAILURE","CRITICAL_ANCESTRY3_ATTEMPT"])has(v,'marker("'+k+'"',"Exact separate marker "+k);
 has(v,'rows.length<2&&(!required||rows.length===1)',"Duplicate exact current markers rejected");
 const custody=pyTop(h,"collect");
 for(const k of ["status","binding_record","files","unverified_files","custody_errors","whole_current_companion_verified","exact_runtime_archive_verified","request_counts","fallback_upload_paths","native_acceptance"])has(custody,'"'+k+'"',"Producer custody marker includes "+k);
 for(const part of ['c.files<=spec.limits.collection_file_limit','c.native_acceptance===false','c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths)','c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests'])has(v,part,"Exact custody claim guard "+part);
 has(v,'artifacts.total_count<=1',"Only complete-primary metadata, no invented optional companion");
 has(v,'primary.name==="critical-ancestry3-runtime-"+e.run_id+"-"+e.attempt',"Exact current primary name");
 has(v,'primary.id!==p.artifact.id&&primary.id!==p.primary_artifact.id',"Current output distinct from both old parent artifacts");
 has(v,'steps.upload.conclusion==="success"&&I.original_log.body.includes("Artifact ID is "+primary.id)',"Current upload joins observed artifact ID");
 const nativeMembers=[...scope.output_contract.extra_native_members];
 for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;nativeMembers.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/"+n+"/"+tail);}
 for(let i=1;i<=9;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeMembers.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])nativeMembers.push(dir+"/"+n+".json");}
 req(nativeMembers.length===67&&new Set(nativeMembers).size===67,"Independent literal native67 member enumeration");
 req(scope.output_contract.extra_native_members.length===3,"Exactly three native extra originals");
 for(const name of scope.output_contract.extra_native_members)has(t.fixed.component_source.body,'"'+name+'"',"Actual native producer exports "+name);
 for(const s of ['for(let i=1;i<=9;i++)','expectedNative.length===67&&new Set(expectedNative).size===67','native.files.length<=67','native.files.length===67&&expectedNative.every(n=>own(nativeFiles,n))','U.assertIdentity(U.rawIdentity(raw),norm(file.record)','begin.chunk_bytes===32768','native.raw_bytes<=25165824','native.summary_checks.every(x=>x.valid===true&&empty(x.unrecovered_completed_members))'])has(v,s,"Literal native extraction contract "+s);
 const cfg=spec.host_binding_export;
 eq(cfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Exactly one materialized binding and one copied-Foundation receipt");
 eq({schema:cfg.schema,prefix:cfg.prefix,first:cfg.first_transfer_id,raw:cfg.chunk_raw_bytes,base64:cfg.chunk_base64_bytes,one:cfg.per_file_bytes,total:cfg.total_original_bytes,console:cfg.console_bytes,seconds:cfg.wall_seconds},{schema:"p196-critical-ancestry3-host-original-binding-copy-export-v1",prefix:"ANCESTRY3_HOST_BINDING",first:9100000000,raw:12288,base64:16384,one:1048576,total:2097152,console:4194304,seconds:20},"Exact bounded separate exporter protocol");
 const exporter=pyTop(h,"export_original_component_binding");
 for(const m of cfg.members){has(exporter,'"'+m+'"',"Producer separate role "+m);has(d,'"'+m+'"',"Decoder separate role "+m);}
 for(const n of ["12288","16384","1048576","2097152","4194304","9100000000"])has(d,n,"Decoder finite export constant "+n);
 for(const k of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"]){req(cfg[k]===0,"Separate exporter source zero "+k);has(v,k+"===0","Outer report exact zero "+k);}
 has(d,'v.run_id===String(expected.run_id)&&v.attempt===String(expected.attempt)',"Separate decoder preserves genuine environment-string identities");
 has(v,'b.run_id===String(e.run_id)&&b.attempt==="1"',"Outer header uses literal producer environment strings");
 has(v,'r.run_id===String(e.run_id)&&r.attempt==="1"',"Outer report uses literal producer environment strings");
 for(const s of ['chunks.length===b.chunks','v.index===j&&v.count===b.chunks','U.decodeCanonicalBase64(v.base64)','U.equalBytes(reconstructed,bytes)','U.assertIdentity(norm(b.record),record','same(b,z,','r.raw_frame_console_bytes===bindingFrames.filter','same(bindings.reports,actualReports','empty(r.missing_originals)&&empty(r.export_errors)','bindings.incomplete.length===0'])has(v,s,"Separate complete original byte join "+s);
 for(const s of ['require(!transfers.has(v.transfer_id)','require(t.complete===null','!t.chunks.has(v.index)','require(t.chunks.size===t.begin.chunks','U.assertIdentity(record,normalize(t.begin.record)','U.equalBytes(U.utf8Encode(body),raw)'])has(d,s,"Unchanged decoder completeness guard "+s);
 const copyWriter=pyMethod(h,"prepare_component_binding");
 const copyLiteral=span(copyWriter,'        copy = {','        raw = h.json_bytes(copy)',"Whole Foundation-copy constructor");
 const writerKeys=Array.from(copyLiteral.matchAll(/"([A-Za-z_][A-Za-z0-9_]*)"\s*:/g),m=>m[1]).concat(["source_commit","base_commit","run_id","attempt","job_id"]).sort();
 const readerKeys=JSON.parse(span(v," const keys=["," same(Object.keys(r).sort()","Whole Foundation-copy reader keys").slice(" const keys=".length).trim().replace(/;$/,"")).sort();
 eq(readerKeys,writerKeys,"Complete exact Foundation-copy writer/reader dictionary, including execution spread");
 req(new Set(readerKeys).size===readerKeys.length,"No duplicate Foundation-copy field");
 for(const [reader,writer,label]of [
 ['currentCarrier=norm(b.current_carrier_record);','current_carrier_record=native_pin(self.archive_record)',"Whole protected current carrier"],
 ['foundation_copy_receipt_record:b.foundation_copy_receipt_record','foundation_copy_receipt_record=native_pin(self.foundation_copy_record)',"Exact whole copy receipt in native binding"],
 ['whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive','whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])',"Owned whole carrier path"],
 ['input_root:I.runner_temp+"/"+spec.paths.inputs_directory','input_root=str(self.inputs)',"Owned direct input root"],
 ['runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory','runtime_root=str(self.runtime)',"Owned R95 runtime root"],
 ['same(r.copied_files,scope.foundation_context','"copied_files":self.scope["foundation_context"]',"Exact Foundation source/object pair"],
 ['norm(r.runtime_companion_authority_record),norm(I.runtime_companion_authority.record)','"runtime_companion_authority_record":self.spec["parent"]["root_runtime_authority_record"]',"Exact past runtime authority"],
 ['norm(r.companion_manifest_record),norm(p.manifest_record)','"companion_manifest_record":self.manifest_record',"Observed companion manifest identity"],
 ['norm(r.original_producer_primary_binding_record),norm(p.primary_binding_record)','"original_producer_primary_binding_record":self.primary_binding_record',"Observed original producer binding identity"]
 ]){has(v,reader,"Reader "+label);has(copyWriter,writer,"Producer "+label);}
 has(v,'same(b,expected,"Whole current component binding has only literal producer substitutions")',"Whole native binding exact substitution equality");
 has(v,'currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256',"Selected whole carrier bytes/SHA join");
 has(v,'r.project_objects_installed===1&&r.project_files_installed===2',"Copy supplies exactly1 object/2 project files");
 for(const part of ['same(r.foundation_authority,scope.foundation_authority.record','runtimeZip.sha256===scope.runtime.zip_sha256','r.runtime_manifest_sha256===scope.runtime.manifest_sha256','norm(r.compact_record),norm(producer.compact_record)'])has(v,part,"Exact accepted runtime/Foundation/compact provenance "+part);
 const nativeSource=t.fixed.component_source.body;
 for(const [member,schema]of [
 ["critical-ancestry3-foundation-validation.json","p196-critical-ancestry3-foundation-validation-v1"],
 ["critical-ancestry3-acceptance.json","p196-critical-ancestry3-scoped-acceptance-v1"],
 ["attempt-result.json","p196-critical-ancestry3-attempt-v1"]]){has(nativeSource,'"'+member+'"',"Native producer original "+member);has(v,'"'+member+'"',"Outer observed native original "+member);has(v,'"'+schema+'"',"Outer exact native schema "+schema);}
 for(const k of ["current_copy_receipt_record","current_carrier_record","parent_context_epoch","parent_object_epoch","initial_context_records","retained_objects","retained_context_files","new_source_audit_files"])has(v,"parentNative."+k,"Native restoration receipt read "+k);
 for(const k of ["fresh_modules","fresh_module_count","fresh_full_endpoint_count","fresh_explicit_arguments","fresh_full_audit_examples","fresh_source_compilations","fresh_same_object_replays","fresh_full_imported_audits","current_stage_records","final_context_records","native_group_caps","prior_native_costs"]){has(v,"acceptance."+k,"Native candidate receipt read "+k);has(nativeSource,'"'+k+'"',"Native candidate producer field "+k);}
 for(const k of ["completed_stage_records","accepted_fresh_modules","partial_object_presence_is_not_acceptance","completed_prefix_requires_separate_root_and_peer_admission","raw_export_errors","native_group_caps","prior_native_costs"]){has(v,"attempt."+k,"Native attempted-prefix read "+k);has(nativeSource,'"'+k+'"',"Native attempted-prefix producer field "+k);}
 const bridge=span(v,"const bridge=nativeReady?{","}:null;","Complete native22 input bridge")+"}";
 const bridgeKeys=topKeys(bridge).sort();
 eq(bridgeKeys,Object.keys(nativeActualTemplate.external_expected).sort(),"Exact22-field bridge for independently reviewed native67 reader");
 req(bridgeKeys.length===22&&Object.values(nativeActualTemplate.external_expected).every(x=>x===null),"Separate native actual template keeps22 external originals NULL");
 has(bridge,"host_actual_output_review:null","Saved outer review identity remains a later genuine Root prerequisite");
 has(v,'bridge_missing_authority:nativeReady?["host_actual_output_review must be the exact saved result identity after independent Root review"]',"No fabricated current outer review authority");
 for(const s of [
 'fullHostCandidate=e.terminal_outcome==="SUCCESS"',
 'source!==null&&hostFailure===null&&completeCustody&&primary!==null',
 'nativeReady&&completeNative67&&parentNative!==null&&acceptance!==null&&attempt!==null&&attemptMarker!==null',
 'same(attempt.accepted_fresh_modules,acceptance.fresh_modules',
 'same(attempt.completed_stage_records,acceptance.current_stage_records',
 'status:fullHostCandidate?"MATCHED_CURRENT_ANCESTRY3_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ANCESTRY_ADMISSION"',
 'mathematical_admission:false,current_project_object_admission:false',
 'native_full_originals_require_separate_verifier:"66bcbd42ae96d944edc79f02e3f726e00729099d"',
 'current_output_archive_body_requests:0,current_output_archive_bodies_held:false',
 'artifact_only_records:["artifact-bindings.json","receipts/host-result.json","complete archive and binary object payloads"]',
 'actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0'
 ])has(v,s,"Full/partial authority boundary "+s);
 for(const s of ["fetch(","XMLHttpRequest","child_process","execSync","spawn(","tools.","https://api.github.com"])lacks(v,s,"No external/native route in actual reader: "+s);
 req(I.invocations.actual_verifier===0&&I.invocations.decoder===0&&I.invocations.synthetic_fixture===0&&I.invocations.native===0&&I.invocations.provider===0&&I.invocations.old_gates===0,"No actual, decoder, fixture, native, provider or historical gate invocation");

 const inverse=json(I.construction_inverse,"Complete six-pair source inverse");
 req(norm(I.construction_inverse.record).computed_git_blob==="634f147c7eb87f73e5149635aa0825ebeb2bb362","Exact complete construction inverse");
 eq(inverse.counts,{pairs:6,stages:19,positions:19},"Six complete pairs and19 positioned source stages");
 const pool=inverse.pool,seen=new Set();let stageCount=0,editCount=0;
 function deref(ref,label){req(ref&&typeof ref.body_ref==="string"&&Object.prototype.hasOwnProperty.call(pool,ref.body_ref),"Complete inverse reference "+label);const p=pool[ref.body_ref];eq(norm(p.record),norm(ref.record),"Inverse record "+label);if(!seen.has(ref.body_ref)){body(p,"Inverse pooled whole source "+ref.body_ref);seen.add(ref.body_ref);}return p.body;}
 const afterRoles={actual_host_verifier:I.verifier,actual_input_template:I.template,separate_binding_copy_decoder:I.binding_decoder,separate_decoder_template:I.decoder_template,output_contract:I.contract,review_recipe:I.recipe};
 eq(inverse.pairs.map(p=>p.role).sort(),Object.keys(afterRoles).sort(),"Exact six independently reviewed selected roles");
 for(const pair of inverse.pairs){
  const old=deref(pair.before,pair.role+" original"),final=deref(pair.after,pair.role+" selected");let cur=old;
  for(const s of pair.stages){
   const before=deref(s.before,pair.role+" stage before"),after=deref(s.after,pair.role+" stage after");
   req(cur===before,"Ordered complete stage before "+pair.role+" "+stageCount);
   for(const e of s.edits){req(Number.isSafeInteger(e.offset_utf16)&&e.offset_utf16>=0&&typeof e.removed==="string"&&typeof e.inserted==="string","Bounded positioned source edit");req(cur.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed,"Exact removed source span "+pair.role);cur=cur.slice(0,e.offset_utf16)+e.inserted+cur.slice(e.offset_utf16+e.removed.length);editCount++;}
   req(cur===after,"Whole forward stage reconstruction "+pair.role+" "+stageCount);
   let back=after;for(const e of s.edits.slice().reverse()){req(back.slice(e.offset_utf16,e.offset_utf16+e.inserted.length)===e.inserted,"Exact inverse inserted span "+pair.role);back=back.slice(0,e.offset_utf16)+e.removed+back.slice(e.offset_utf16+e.inserted.length);}
   req(back===before,"Whole inverse stage reconstruction "+pair.role+" "+stageCount);stageCount++;
  }
  req(cur===final,"Whole selected pair forward reconstruction "+pair.role);
  req(final===body(afterRoles[pair.role],"Selected inverse role "+pair.role),"Inverse final equals exact reviewed role "+pair.role);
 }
 req(stageCount===19&&editCount===19,"All19 source edits reconstructed in both directions");
 req(seen.size===Object.keys(pool).length,"All complete inverse pool bodies covered");
 const c=json(I.contract,"Exact output contract"),recipe=json(I.recipe,"Exact genuine-input review recipe"),dt=json(I.decoder_template,"Separate NULL decoder template");
 eq(c.current_external_inputs,current,"Contract exact15 actual fields");
 req(Object.values(c.current_output_authority).every(x=>x===null),"Contract has no current output authority");
 eq(c.native_export.members,nativeMembers.slice().sort(),"Contract exact67 originals derived independently");
 req(c.native_export.count===67&&c.native_scope.modules===3&&c.native_scope.endpoints===6&&c.native_scope.explicit_arguments===27&&c.native_scope.native_stages===9&&c.native_scope.compiler_observations===2,"Contract native3/6/27/9 and two compiler observations");
 req(c.native_scope.parent_objects===1&&c.native_scope.parent_context_files===2&&c.native_scope.initial_objects===1&&c.native_scope.initial_context_files===8&&c.native_scope.final_objects===4&&c.native_scope.final_context_files===11,"Contract strict Foundation epoch counts");
 for(const k of Object.keys(cfg))eq(c.separate_export[k],cfg[k],"Contract exact exporter setting "+k);
 req(c.separate_export.require_both_for_success===true&&c.separate_export.diagnostic_template_require_both===false,"Complete success and partial diagnostic decoding remain distinct");
 req(dt.original_log===null&&dt.expected.source_commit===null&&dt.expected.run_id===null&&dt.expected.attempt===null&&dt.expected.log_record===null&&dt.expected.require_both===false,"Separate decoder current originals NULL; diagnostic extraction does not fabricate success");
 eq(norm(dt.decoder),norm(I.binding_decoder.record),"NULL decoder template selects exact source");
 req(recipe.steps.length===7&&recipe.steps[5].exact_assignments.length===3&&Object.values(recipe.future_result_fields).every(x=>x===null),"Explicit seven-step future recipe with no current result");
 eq(norm(recipe.selected_contract),norm(I.contract.record),"Recipe binds complete selected contract");
 eq(norm(recipe.inputs),norm(I.template.record),"Recipe binds exact current NULL template");
 for(const k of ["actual","decoders","fixtures","native","provider_originals"])req(recipe.authoring_operations[k]===0,"Recipe source-only operation "+k);
 const idx=json(I.author_index,"Final author consolidation"),ac=json(I.author_checks,"Saved author854 evidence, not rerun"),ar=json(I.author_review,"Saved complete author source review");
 req(norm(I.author_index.record).computed_git_blob==="e4423c7b0e433d61786c52eaf8376c3a015de96c","Sole selected final author index");
 req(ac.check_count===854&&ac.status==="PASS_SOURCE_ONLY_NO_ACTUAL_OR_FIXTURE_INVOCATION"&&ac.source_checker_invocations===1,"Reuse saved author854 result exactly once, no re-invocation");
 for(const k of ["actual_verifier_invocations","decoder_invocations","synthetic_fixtures","native_actions","provider_original_requests","old_source_gate_reruns"])req(ac[k]===0,"Saved author source-only zero "+k);
 req(ar.source_gate.checks===854&&ar.source_gate.failures===0&&ar.source_gate.selected_source_checker_invocations===1,"Author review matches original854 evidence");
 eq(norm(ar.source_gate.result),norm(I.author_checks.record),"Author review exact854 result pin");
 eq(norm(idx.author_review),norm(I.author_review.record),"Final author index complete review");
 eq(norm(idx.author_checks),norm(I.author_checks.record),"Final author index complete854 result");
 for(const [k,w]of Object.entries({actual_host_verifier:I.verifier,input_template:I.template,separate_decoder:I.binding_decoder,decoder_template:I.decoder_template,generic_native_decoder:I.generic_decoder,native_verifier:I.native_verifier,native_template:I.native_template}))eq(norm(idx.selected[k]),norm(w.record),"Final index exact selected role "+k);
 req(idx.publication.listed_file_count===27&&idx.publication.total_paths_including_index===28&&idx.publication.files.length===27&&new Set(idx.publication.files.map(f=>f.path)).size===27,"Exact complete27 publication files plus sole index");
 for(const bad of ["I.accepted_next18","I.current_full34","I.current372","expectedFiles:49"])lacks(v,bad,"No stale outer-native scope inherited: "+bad);

 return {schema:"p196-critical3-outer-actual-independent-source-checks-v1",status:"PASS_FOCUSED_SOURCE_AND_PRODUCER_INTERFACE",check_count:checks.length,failures:0,checks,selected:{verifier:norm(I.verifier.record),template:norm(I.template.record),binding_decoder:norm(I.binding_decoder.record)},native_scope:{modules:3,endpoints:6,arguments:27,stages:9,native_originals:67,separate_originals:2},native_members:nativeMembers,bridge_fields:bridgeKeys,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixtures:0,native_actions:0,provider_requests:0,old_source_gate_invocations:0,authorship:"Reviewer authored the historical native producer and original outer host; independent of ZeroGapReview's new outer-output reader. Mathematical source and historical checks are not rerun."};
}

function checkCritical3OuterActualSourcePeer(assembled,P,U){
 const require=(v,m)=>{if(!v)throw Error("Critical3 independent source input: "+m);};
 const pin=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 function exact(w,label){require(w&&typeof w.body==="string",label+" whole body");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),label);return w.body;}
 require(P.schema==="p196-critical3-outer-actual-independent-source-supplement-v1","Exact source supplement");
 const m=JSON.parse(exact(P.source_manifest,"Source input manifest"));exact(P.source_loader,"Source input loader");
 require(pin(P.source_manifest.record).computed_git_blob==="45d87f8718a7fef3b37a16edbb122cc637e19ed9"&&pin(P.source_loader.record).computed_git_blob==="0428158f46213dcd8d50752496f8897d3e251208","Exact complete thirteen-part input authority");
 require(m.whole_git_blob_saved_directly===false&&m.part_count===13&&m.parts.length===13,"Complete source input is assembly-only from13 durable parts");
 U.assertIdentity(pin(assembled.record),m.whole,"Assembled source input record");
 const A=JSON.parse(exact(assembled,"Complete assembled original source input"));
 require(A.schema==="p196-critical-ancestry3-actual-outer-complete-source-input-v1","Exact source input schema");
 const inv=JSON.parse(A.construction_inverse.body);
 function resolve(ref){const w=A.pool[ref.body_ref]||inv.pool[ref.body_ref];require(w&&w.record,"Full source body reference");U.assertIdentity(pin(w.record),pin(ref.record),"Complete source reference");return w;}
 const S=A.selected,C=A.context;
 const I={
 schema:"p196-critical3-outer-actual-independent-source-input-v1",
 verifier:resolve(S.actual_host_verifier),template:resolve(S.input_template),binding_decoder:resolve(S.separate_decoder),decoder_template:resolve(S.decoder_template),
 native_verifier:resolve(C.native_verifier),native_template:resolve(C.native_template),generic_decoder:resolve(C.generic_decoder),
 contract:resolve(S.output_contract),recipe:resolve(S.review_recipe),construction_inverse:A.construction_inverse,
 author_index:P.author_index,author_checks:P.author_checks,author_review:P.author_review,
 prior_binding_peer:P.prior_binding_peer,prior_native_peer:P.prior_native_peer,invocations:P.invocations};
 const result=checkCritical3OuterActualSourcePeerCore(I,U);
 return {...result,complete_source_input:{manifest:pin(P.source_manifest.record),loader:pin(P.source_loader.record),assembled:pin(assembled.record),assembled_identity_only:true,parts:13},inverse:pin(I.construction_inverse.record),inverse_counts:{pairs:6,stages:19,positions:19},author854_reused_without_rerun:true};
}
