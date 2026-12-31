function validateM1Nine153Custody(I,U){
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const P=I.publication,D=I.diff,A=P.archive,X=I.index,F=new Map(D.changes.map(c=>[c.path,c.new]));
 const readable=Object.entries(P.readable_files),expected=new Set(readable.map(([,p])=>p.path));
 expected.add(I.publication_pin.path);
 check("same original source parent",U.eq(I.commit.parents.map(p=>p.sha),[I.source]));
 check("actual original publication source/run/attempt",P.source_commit===I.source&&String(P.run_id)===String(I.run_id)&&String(P.attempt)===String(I.attempt));
 check("exact terminal original push attempt",I.run.id===Number(I.run_id)&&I.run.head_sha===I.source&&I.run.run_attempt===Number(I.attempt)&&I.run.event==="push"&&I.run.status==="completed");
 check("original-only proof scope",P.p196==="UNRESOLVED");
 check("all published readable outputs recovered",Object.keys(I.raw).length===readable.length&&Object.keys(I.raw).every(k=>Object.hasOwn(P.readable_files,k)));
 for(const [name,p]of readable){
   check("readable single exact published file "+name,p.storage==="single_blob");
   const f=F.get(p.path),r=I.raw[name];
   check("readable exact tree identity "+name,!!f&&f.sha===p.blob_sha&&f.size===p.bytes);
   check("readable full original bytes "+name,typeof r==="string"&&U.git(r)===p.blob_sha&&U.bytes(r)===p.bytes&&U.sha256(r)===p.sha256);
 }
 const pp=I.publication_pin,pt=F.get(pp.path);
 check("publication full bytes and actual tree",!!pt&&pt.sha===pp.blob&&pt.size===pp.bytes&&U.git(I.publication_raw)===pp.blob&&U.bytes(I.publication_raw)===pp.bytes&&U.sha256(I.publication_raw)===pp.sha256);
 if(A.storage==="concatenated_chunks"){
   const descriptor=I.descriptor,p=I.descriptor_pin,f=F.get(p.path);expected.add(p.path);
   check("archive descriptor full original bytes",!!f&&f.sha===p.blob&&f.size===p.bytes&&U.git(I.descriptor_raw)===p.blob&&U.bytes(I.descriptor_raw)===p.bytes&&U.sha256(I.descriptor_raw)===p.sha256);
   check("archive descriptor literal publication",descriptor.bytes===A.bytes&&descriptor.sha256===A.sha256&&U.eq(descriptor.parts,A.parts)&&descriptor.reconstructed_path===A.path&&p.blob===A.parts_manifest_blob_sha&&p.sha256===A.parts_manifest_sha256);
   check("original archive chunk metadata",A.blob_sha===null&&A.parts.length>0);
   let offset=0;for(let i=0;i<A.parts.length;i++){const p=A.parts[i],f=F.get(p.path);expected.add(p.path);check("archive part actual tree/offset "+i,p.index===i&&p.offset===offset&&!!f&&f.sha===p.blob_sha&&f.size===p.bytes);offset+=p.bytes;}check("whole original archive reported byte count",offset===A.bytes);
 }else{
   check("original archive exact single blob",A.storage==="single_blob"&&typeof A.blob_sha==="string"&&A.bytes>0);
   expected.add(A.path);const f=F.get(A.path);check("single original archive actual tree",!!f&&f.sha===A.blob_sha&&f.size===A.bytes);
 }
 check("only exact original evidence additions",D.counts.MOD===0&&D.counts.DEL===0&&D.counts.ADD===expected.size&&D.changes.length===expected.size&&D.changes.every(c=>c.path.startsWith(I.prefix+"/")&&expected.has(c.path)));
 const sums=JSON.parse(I.raw["SHA256SUMS.json"]);
 for(const [member,p]of Object.entries(X.files))check("indexed original checksum "+member,!!sums[member]&&sums[member].bytes===p.bytes&&sums[member].sha256===p.sha256);
 const recorded=JSON.parse(I.raw["job-outcomes.json"]);
 check("actual recorded job source/run/attempt",recorded.source_commit===I.source&&String(recorded.run_id)===String(I.run_id)&&String(recorded.attempt)===String(I.attempt));
 const stages={};
 if(Object.hasOwn(I.raw,"original-transport-restoration.json")){
   const tr=JSON.parse(I.raw["original-transport-restoration.json"]);stages.original_restoration=tr.status;
   check("actual153 restoration-only intake",tr.status==="passed"&&tr.proof_processes===0&&tr.selected_original_count===153&&tr.source_object_members===306&&tr.accepted_dependency_rebuilds===0&&tr.accepted_dependency_replays===0);
   check("literal historical trace presence",tr.historical_trace_null===126&&tr.historical_trace_absent===27&&tr.retained_trace_members===0&&tr.source_node_trace_null===16&&tr.source_node_trace_absent===137);
   check("literal selected restoration plan",U.eq(tr.routes,I.restoration)&&tr.accepted_original_records_unchanged===true&&tr.historical_gate_qualification_preserved===true);
   check("one current archive and zero historical carriers",tr.transport.length===1&&I.plan.original_archives.length===1&&tr.archive_original_count===153&&tr.historical_original_count===0);
   check("literal archive membership counts",U.eq(tr.archive_member_counts,I.restoration.archive_member_counts));
   check("literal original authority bindings",U.eq(tr.authority_projection,I.restoration.authority_projection)&&U.eq(tr.source_restoration_map,I.restoration.source_restoration_map));
   check("complete199 authority and four admissions preserved",tr.complete_original199_authority_retained===true&&tr.current_four_original_acceptances_preserved===true&&tr.inherited_cross_run_qualifications_preserved===true);
   check("selected historical Git identity presence preserved",U.eq(tr.historical_object_git_absent,I.restoration.historical_object_git_absent)&&tr.historical_object_git_absent.length===0);
   const identity=(a,b)=>!!a&&["blob","bytes","sha256"].every(k=>!Object.hasOwn(b,k)||a[k]===b[k]);
   const archiveTransports=tr.transport.filter(t=>t.kind==="existing_archive_member"),historicalTransports=tr.transport.filter(t=>t.kind!=="existing_archive_member");
   check("exact archive/historical transport population",archiveTransports.length===1&&historicalTransports.length===0);
   let totalMembers=0,totalParts=0;
   for(let ai=0;ai<I.plan.original_archives.length;ai++){
     const original=I.plan.original_archives[ai],actual=archiveTransports.find(t=>t.archive.id===original.id);
     check("actual original archive descriptor "+ai,!!actual&&U.eq(actual.archive,original)&&actual.observed.bytes===original.bytes&&actual.observed.sha256===original.sha256);
     check("all actual original archive parts "+ai,actual.parts.length===original.parts.length);
     totalParts+=original.parts.length;
     original.parts.forEach((p,i)=>{const a=actual.parts[i];check("actual original archive part "+ai+" "+i,U.eq(a.pin,p)&&identity(a.observed,p));});
     const rows=I.plan.accepted_members.filter(r=>r.route.kind==="existing_archive_member"&&r.route.archive_id===original.id);
     check("literal selected archive population "+ai,rows.length===I.restoration.archive_member_counts[original.id]);
     const members=rows.flatMap(r=>[r.route.source_member.member,r.route.object_member.member]).sort();
     check("exact selected original archive members "+ai,members.length===2*rows.length&&new Set(actual.selected_members).size===members.length&&U.eq([...actual.selected_members].sort(),members));
     totalMembers+=members.length;
     for(const r of rows)for(const kind of ["source","object"]){
       const route=r.route[kind+"_member"],member=(kind==="source"?"target-work/sources/":"target-work/objects/")+r.module.replaceAll(".","/")+(kind==="source"?".lean":".olean");
       check("actual restored archive identity "+r.module+" "+kind,route.member===r[kind].member&&route.archive_id===original.id&&identity(X.files[member],r[kind])&&identity(route,r[kind]));
     }
   }
   check("153 archive originals and342 members12 parts",I.plan.accepted_members.filter(r=>r.route.kind==="existing_archive_member").length===153&&totalMembers===306&&totalParts===12);
   for(const r of I.plan.accepted_members.filter(r=>r.route.kind==="existing_historical_original")){
     const h=I.restoration.historical_routes[r.route.historical_index],a=historicalTransports.find(t=>t.module===r.module);
     check("literal historical selector "+r.module,!!h&&h.module===r.module&&r.route.ready_map_selector==="/historical_routes/"+r.route.historical_index);
     check("actual historical kind and original-only processes "+r.module,!!a&&a.kind===h.object_route.kind&&a.proof_processes===0&&a.accepted_dependency_rebuilds===0&&a.accepted_dependency_replays===0);
     check("literal historical qualification "+r.module,U.eq(a.historical_qualification,h.qualification)&&U.eq(a.admission.qualification,h.qualification));
     check("literal historical admission metadata "+r.module,U.eq(a.admission.literal_metadata,h.acceptance_metadata)&&U.eq(a.admission.pin,h.acceptance_metadata.pin)&&identity(a.admission.observed,h.acceptance_metadata.pin));
     const carrierPins=h.object_route.carrier?[h.object_route.carrier]:h.object_route.literal_parts.map(p=>p.physical_pin||p.pin||p);
     check("all selected historical carrier steps "+r.module,Array.isArray(carrierPins)&&a.transport_steps.length===carrierPins.length&&carrierPins.every((p,i)=>U.eq(a.transport_steps[i].pin,p)&&identity(a.transport_steps[i].observed,p)));
     for(const kind of ["source","object"]){
       const member=(kind==="source"?"target-work/sources/":"target-work/objects/")+r.module.replaceAll(".","/")+(kind==="source"?".lean":".olean");
       check("actual restored historical identity "+r.module+" "+kind,identity(a[kind+"_identity"],r[kind])&&identity(X.files[member],r[kind])&&identity(r[kind],h[kind]));
     }
   }
   check("153 distinct selected restoration rows",I.plan.accepted_members.length===153&&new Set(I.plan.accepted_members.map(r=>r.module)).size===153&&I.plan.accepted_members.every(r=>["existing_archive_member","existing_historical_original"].includes(r.route.kind)));
 }else stages.original_restoration="NO_COMPLETION_RECORD";
 if(Object.hasOwn(I.raw,"runtime-identity.json")){
   const runtime=JSON.parse(I.raw["runtime-identity.json"]);stages.runtime="OBSERVED";
   check("actual pinned Lean4.19",runtime.version.startsWith("Lean (version 4.19.0,")&&runtime.files["bin/lean"]==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&runtime.files["lib/lean/libleanshared.so"]==="2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d");
 }else stages.runtime="NO_COMPLETION_RECORD";
 if(Object.hasOwn(I.raw,"official-checker-identity.json")){
   const checker=JSON.parse(I.raw["official-checker-identity.json"]);stages.checker="OBSERVED";
   check("actual pinned official checker",checker.source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&checker.executable_bytes===154840392&&checker.executable_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 }else stages.checker="NO_COMPLETION_RECORD";
 for(const [name,pin]of Object.entries(I.frozen_functions)){const p=X.files["actual-controls/"+name+".py.txt"];if(p)check("literal executed frozen verification leaf "+name,p.blob===pin.blob&&p.bytes===pin.bytes&&p.sha256===pin.sha256);}
 for(const [member,pin]of Object.entries(I.executed_controls)){const p=X.files[member];if(p)check("exact actual control "+member,p.blob===pin.blob&&p.bytes===pin.bytes&&p.sha256===pin.sha256);}
 if(recorded.outcomes.COLLECT_OUTCOME==="success"){
   check("all frozen leaves collected",Object.keys(I.frozen_functions).every(name=>Object.hasOwn(X.files,"actual-controls/"+name+".py.txt")));
   check("all selected controls collected",Object.keys(I.executed_controls).every(member=>Object.hasOwn(X.files,member)));
 }
 for(const [member,pin]of Object.entries(I.published_controls)){const p=P.readable_files[member];check("exact separately published control "+member,!!p&&p.blob_sha===pin.blob&&p.bytes===pin.bytes&&p.sha256===pin.sha256);}
 const sparse=JSON.parse(I.raw["sparse-checkout-inventory.json"]),sparseExpected=I.sparse_inventory;
 check("actual sparse guard passed before proof",sparse.status==="passed"&&sparse.source_commit===I.source&&sparse.proof_processes===0&&sparse.accepted_provider_rebuilds===0&&sparse.accepted_provider_replays===0);
 check("actual exact sparse guard counts",sparse.checkout_path_count===226&&sparse.runtime_files===70&&sparse.published_acceptance_files===141&&sparse.required_materialized_files===224&&sparse.required_materialized_bytes===65819060);
 check("actual sparse selected inventory identity",U.eq(sparse.inventory,I.sparse_inventory_pin));
 const checkout=I.jobs.jobs[0].steps.find(s=>s.name==="Check out the exact finite candidate");
 check("actual original checkout timing",I.jobs.jobs.length===1&&I.jobs.jobs[0].head_sha===I.source&&I.jobs.jobs[0].run_attempt===Number(I.attempt)&&checkout.conclusion==="success"&&Number.isFinite(Date.parse(checkout.started_at))&&Number.isFinite(Date.parse(checkout.completed_at))&&Date.parse(checkout.completed_at)>=Date.parse(checkout.started_at));
 const artifact=I.artifacts.artifacts.find(a=>a.workflow_run?.id===Number(I.run_id)&&a.workflow_run?.head_sha===I.source);
 check("actual original artifact fallback metadata",!!artifact&&Number.isInteger(artifact.id)&&artifact.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(artifact.digest||""));
 check("complete actual original job log",U.git(I.job_log.raw)===I.job_log.pin.blob&&U.bytes(I.job_log.raw)===I.job_log.pin.bytes&&U.sha256(I.job_log.raw)===I.job_log.pin.sha256);
 return{status:"ACTUAL_ORIGINAL_CUSTODY_PASS",checks,count:checks.length,source:I.source,run_id:I.run_id,attempt:I.attempt,original_terminal_conclusion:I.run.conclusion,original_checkout:{started_at:checkout.started_at,completed_at:checkout.completed_at,elapsed_ms:Date.parse(checkout.completed_at)-Date.parse(checkout.started_at)},publication_mathematical_status:P.mathematical_status,published_math_acceptance:P.mathematical_acceptance,recorded_job_outcomes:recorded.outcomes,stages,actual_added_files:expected.size,actual_readables:readable.length,artifact,mathematical_acceptance_requires_separate_exact_stage_validation:true,opaque_payloads_acquired:false,archive_decodes:0,proof_processes:0,ref_mutations:0};
}