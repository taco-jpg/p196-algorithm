return function(H,T,I){
 const checks=[],ok=(v,n)=>{checks.push({check:n,passed:!!v});if(!v)throw Error(n);};
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const ip=(raw,p)=>{const q=H.pin(raw);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
 const C=JSON.parse(I.catalog),G=JSON.parse(I.tree),M=JSON.parse(I.commit),ref=JSON.parse(I.ref),F=I.files,get=p=>JSON.parse(F[p]),S=JSON.parse(I.source);
 const target={commit:"7a208b8ad678e3fbf18ae79252181d55fa09e709",tree:"b8a56b06121254487dd7cbb5d19d60ab7602ea36",parent:"b283d2db20630113f53ca5f8ceff7d8212218480"};
 ok(ip(I.catalog,{bytes:42820,sha256:"9b40cac06fb74f7d24e924428bc9ef6bf73fee9c266c850b119ff06e28a75227",git_blob:"be44c1a41211768f63a0ab2632b11a8b69b31a9f"}),"whole-actual-catalog");
 ok(M.sha===target.commit&&M.tree.sha===target.tree&&eq(M.parents.map(x=>x.sha),[target.parent]),"exact-commit-root-parent");
 const b=H.utf8(I.rawCommit),h=H.utf8("commit "+b.length+"\0"),o=new Uint8Array(h.length+b.length);o.set(h);o.set(b,h.length);ok(H.sha1(o)===M.sha,"complete-raw-commit-hash");
 ok(G.sha===target.tree&&!G.truncated&&G.tree.length===102,"complete-fresh-tree");
 const dirs=[{path:"",sha:G.sha},...G.tree.filter(x=>x.type==="tree")],proof=[];
 for(const d of dirs){const prefix=d.path?d.path+"/":"";const kids=G.tree.filter(x=>x.path.startsWith(prefix)&&!x.path.slice(prefix.length).includes("/")).map(x=>({...x,path:x.path.slice(prefix.length)}));const p=T(H,kids);ok(p.sha===d.sha,"raw-directory:"+d.path);proof.push({path:d.path,...p});}
 const leaves=G.tree.filter(x=>x.type==="blob"),declared=[...C.files,{path:"catalog.json",identity:H.pin(I.catalog)}];
 ok(dirs.length===6&&leaves.length===97&&C.files.length===96&&new Set(declared.map(x=>x.path)).size===97,"exact-complete-typed-domain");
 for(const r of declared){const t=leaves.find(x=>x.path===r.path);ok(t&&t.mode==="100644"&&t.sha===r.identity.git_blob&&t.size===r.identity.bytes,"typed-leaf:"+r.path);}
 const small=C.files.filter(x=>!x.path.startsWith("archive/")&&x.identity.bytes<=8388608),omitted=C.files.filter(x=>!small.includes(x));
 ok(eq(Object.keys(F).sort(),small.map(x=>x.path).sort())&&small.length===87&&omitted.length===9,"exact-independent-read-domain");
 for(const r of small)ok(ip(F[r.path],r.identity),"whole-body:"+r.path);
 const K=get("records/Root-controls.json"),cfg=get("records/configuration.json");
 ok(eq(C.source,K.source)&&ip(I.source,K.source)&&eq(C.Root_source_adoption,K.Root_source_adoption),"selected-complete-source");
 ok(ip(F["records/configuration.json"],K.configuration),"selected-configuration");
 for(const name of ["recover_saved.py","test_saved.py"])ok(eq(K.programs[name],S.current_operative.programs[name]),"selected-program:"+name);
 for(const [name,p]of [["Root_source_adoption",K.Root_source_adoption],["Root_input_admission",K.Root_input_admission],["ownership",K.authority.ownership.receipt]])ok(ip(I.authority[name],p),"whole-Root-record:"+name);
 const own=JSON.parse(I.authority.ownership);
 ok(own.agent_id===879&&K.authority.owner_agent_id===879,"current-Root-owner");
 for(const k of ["assembly","transport","organization"])ok(own.leases[k].fence===K.authority.ownership.fences[k],"fence:"+k);
 for(const name of ["Root_source_adoption","Root_input_admission"]){const r=JSON.parse(I.authority[name]);ok(r.author==="/root"&&eq(r.source,K.source),"Root-source-join:"+name);}
 ok(eq(K.authority.publication_base,C.custody_parent)&&C.custody_parent.commit===target.parent,"published-parent-control");
 ok(ref.ref===K.authority.custody_ref&&ref.object.sha===target.commit&&ref.object.type==="commit","fresh-live-ref");
 ok(K.authority.custody_expected_old===null&&K.authority.custody_push_limit===1&&K.authority.saved_artifact_requests===1,"creation-only-once");
 ok(C.recovery_context.run_id===52825873582&&C.recovery_context.attempt===1&&C.recovery_context.head==="6709e148fdc99e2561de8b4bff998ff26128a8b3"&&C.recovery_context.before===K.authority.main_before.commit,"actual-run-activation");
 ok(Date.parse(K.authority.issued_at)<=Date.parse(M.author.date)&&Date.parse(M.author.date)<=Date.parse(K.authority.expires_at),"actual-authority-window");
 ok(eq(C.outputs,cfg.output_pins)&&eq(C.saved_target,cfg.saved_target)&&eq(C.consumed_original,cfg.consumed_original),"exact-eight-outputs-and-targets");
 ok(["candidate","Root_DATA_acceptance","canonical_gate_acceptance","native_acceptance"].every(k=>C[k]===null),"no-candidate-or-verification-promotion");
 const E=get("records/prepublication-execution.json"),V=get("records/original-validation.json"),N=get("records/original-member-inventory.json"),outer=get("records/saved-member-inventory.json");
 ok(E.status==="COMPLETE_RECOVERED_DATA"&&eq(E.acquisition.saved_target,C.saved_target)&&eq(E.acquisition.archive_identity,C.saved_archive.original_identity),"fixed-recorded-acquisition");
 ok(eq(E.acquisition.counts,{archive_gets:1,blob_posts:0,metadata_gets:2,received_bytes:283762939,requests:4,sent_bytes:0,signed_delivery_gets:1}),"actual-four-request-zero-POST");
 ok(E.acquisition.original_producer_artifact_requests===0&&E.acquisition.original_LOG_requests===0,"no-consumed-original-requests");
 ok(outer.complete===true&&outer.members_executed===false&&outer.members.every(x=>x.complete_CRC_checked===true),"recorded-outer-member-closure");
 const current=[];
 for(const [suite,count,prefix,role]of [["relay",26,"01-cases-relay","bundle/test_relay.py"],["saved",14,"02-cases-saved","bundle/test_saved.py"]]){
  const r=get("records/"+suite+"-cases.json"),body=S.records.find(x=>x.role===role).complete_utf8;
  const names=[...body.matchAll(/^    def (test_[^(]+)\(/gm)].map(x=>x[1]).sort();
  ok(r.cases===count&&r.complete===true&&r.errors===0&&r.failures===0&&r.skipped===0&&r.original_requests===0&&r.native_commands===0,"current-cases:"+suite);
  ok(eq(r.names.map(x=>x.split(".").pop()).sort(),names)&&new Set(r.names).size===count,"current-case-domain:"+suite);
  ok(eq(JSON.parse(F["records/phases/"+prefix+".stdout"].trim().split("\n").at(-1)),r),"current-case-stream:"+suite);current.push({suite,cases:count});
 }
 for(const p of E.phases){
  ok(eq(get("records/phases/"+p.label+".result.json"),p),"actual-process-record:"+p.label);
  ok(p.status==="PASS"&&p.exit_code===0&&p.failure===null&&p.spawn_outcome==="PROCESS_RETURNED"&&p.stream_complete===true&&!p.overflow&&p.cleanup.complete===true&&!p.cleanup.survivors.length&&!p.cleanup.errors.length,"current-process-custody:"+p.label);
  for(const k of ["stdout","stderr"])ok(ip(F["records/phases/"+p.label+"."+k],p.streams[k].identity),"current-whole-stream:"+p.label+":"+k);
 }
 ok(E.phases.length===8,"eight-complete-prepublication-phases");
 const D={};
 for(let i=0;i<C.diagnostics.length;i++){const r=C.diagnostics[i],raw=F["diagnostics/"+String(i).padStart(3,"0")+".bin"];ok(ip(raw,r.identity)&&!Object.hasOwn(D,r.member),"whole-original-diagnostic:"+r.member);D[r.member]=raw;}
 ok(Object.keys(D).length===45,"exact45-original-diagnostics");
 const admission=JSON.parse(D["publication/admission.json"]),diagnostic=JSON.parse(D["publication/diagnostic.json"]);
 ok(admission.selection.file_count===410&&admission.selection.files.length===410&&admission.snapshot.file_count===410&&admission.snapshot.every_complete_identity_verified===true&&admission.snapshot.original_payloads_modified===false,"original410-snapshot");
 ok(ip(D["publication/admission.json"],diagnostic.selected_inventory)&&diagnostic.complete_artifact_admitted===true&&diagnostic.owned_cases.actual===true&&diagnostic.owned_cases.count===6&&diagnostic.owned_cases.passed.length===6,"original-six-guard-cases");
 const expected=new Map(admission.selection.files.map(x=>[x.path,x.identity]));
 expected.set("publication/admission.json",H.pin(D["publication/admission.json"]));expected.set("publication/diagnostic.json",H.pin(D["publication/diagnostic.json"]));
 ok(N.complete===true&&!N.members_executed&&N.members.length===412&&expected.size===412&&N.directory.member_count===412,"exact412-member-domain");
 const seen=new Set();let total=0;
 for(const r of N.members){ok(!seen.has(r.path)&&r.directory===false&&r.complete_CRC_checked===true&&eq(r.identity,expected.get(r.path))&&r.bytes===r.identity.bytes,"member:"+r.path);seen.add(r.path);total+=r.identity.bytes;}
 ok(total===N.total_uncompressed_bytes,"complete-member-byte-total");
 const required=JSON.parse(I.required),byMember=Object.fromEntries(N.members.map(x=>[x.path,x]));
 for(const [path,p]of Object.entries(required.expected_members))ok(eq(byMember[path].identity,p),"known-original-member:"+path);
 const failed=get("records/failed-manifest.json");
 ok(eq(C.diagnostics,failed.diagnostics)&&eq(C.original_snapshot,failed.original_snapshot)&&eq(C.original_integration_outputs,failed.original_integration_outputs),"literal-original-joins");
 const originalPhases=[];
 for(const [name,passed]of [["01-cases-wrapper",true],["02-cases-post14d",true],["22-post14d-integration",true],["23-isolated-clone",true],["24-isolated-checkout",true],["25-isolated-baseline",false]]){
  const prefix="p196-ledger-integration-evidence/phases/"+name,p=JSON.parse(D[prefix+".result.json"]);
  ok(p.label===name&&p.stream_complete===true&&!p.overflow&&p.cleanup.complete===true&&!p.cleanup.survivors.length&&!p.cleanup.errors.length&&p.spawn_outcome==="PROCESS_RETURNED","original-process:"+name);
  ok((p.exit_code===0&&p.failure===null)===passed&&p.status===(passed?"PASS":"FAILED"),"original-true-outcome:"+name);
  for(const k of ["stdout","stderr"])ok(ip(D[prefix+"."+k],p.streams[k].identity),"original-whole-stream:"+name+":"+k);
  originalPhases.push({label:name,exit_code:p.exit_code,status:p.status,identity:H.pin(D[prefix+".result.json"])});
 }
 for(const [role,count]of [["wrapper",12],["post14d",18]]){
  const r=JSON.parse(D["p196-ledger-integration-evidence/"+role+"-cases.json"]),wanted=required.integration_cases[role];
  ok(r.complete===true&&r.successful===true&&r.count===count&&r.failures===0&&r.errors===0&&r.skips===0,"original-case-result:"+role);
  ok(eq(r.methods.map(x=>x.split(".").pop()).sort(),wanted.methods.slice().sort()),"original-case-methods:"+role);
 }
 ok(V.complete===true&&V.member_inventory_complete===true&&V.original_wrapper_outcome==="FAILED"&&V.inverse_reexecuted===false&&V.candidate===null&&V.native_acceptance===null,"actual-validation-scope");
 ok(eq(V.outputs,C.outputs)&&eq(V.original_snapshot,C.original_snapshot)&&eq(N.original_snapshot,C.original_snapshot)&&eq(V.original_integration_outputs,C.original_integration_outputs)&&eq(N.original_integration_outputs,C.original_integration_outputs),"actual-validation-joins");
 for(const p of originalPhases){const v=V.phase_custody.find(x=>x.label===p.label);ok(v.exit_code===p.exit_code&&v.status===p.status&&eq(v.identity,p.identity)&&v.complete_streams===true&&v.complete_cleanup===true,"actual-validation-phase:"+p.label);}
 const terminal=get("outputs/terminal.json"),report=get("outputs/integration-report.json");
 ok(terminal.status==="SUCCESS"&&terminal.actual_export_authenticated===true&&terminal.native_commands===0&&terminal.refs_changed===false,"original-helper-terminal");
 for(const [name,p]of Object.entries(terminal.outputs))ok(eq(p,C.outputs[name]),"original-terminal-output:"+name);
 ok(report.status==="EXACT_INTEGRATED_SOURCE_EXPORT_ONLY"&&report.historical_approval_records===227&&report.whole_manifest_inverse===true&&report.actual_candidate===null&&report.native_commands===0,"original-helper-report-scope");
 let offset=0;for(let i=0;i<C.saved_archive.parts.length;i++){const p=C.saved_archive.parts[i];ok(p.offset===offset&&p.path==="archive/part-"+String(i).padStart(3,"0")+".gzpart"&&p.identity.bytes>0&&p.identity.bytes<=33554432,"ordered-archive-part:"+i);ok(eq(C.files.find(x=>x.path===p.path).identity,p.identity),"typed-archive-part:"+i);offset+=p.identity.bytes;}
 ok(C.saved_archive.parts.length===7&&offset===211355516&&offset===C.saved_archive.compressed_identity.bytes&&eq(get("records/saved-archive.json"),C.saved_archive)&&C.saved_archive.whole_inverse_verified===true,"recorded-whole-gzip-inverse");
 for(const k of ["LOG","terminal","publication","guard"])ok(ip(I.late[k],I.latePins[k]),"whole-current-Root-shared:"+k);
 const frames=marker=>I.late.LOG.split("\n").flatMap(line=>{const at=line.indexOf(marker);if(at<0)return [];try{return [JSON.parse(line.slice(at+marker.length))];}catch{return [];}});
 const late=JSON.parse(I.late.terminal),pub=JSON.parse(I.late.publication),guard=JSON.parse(I.late.guard);
 for(const [marker,value]of [["P196_SAVED_RECOVERY_RESULT ",late],["P196_RECOVERY_CUSTODY ",pub],["P196_UPLOAD_ADMISSION ",guard]]){
  const got=frames(marker);ok(got.length===1&&eq(got[0],value),"exact-whole-LOG-frame:"+marker.trim());
 }
 const caseFrames=frames("P196_SAVED_RECOVERY_CASES ");
 ok(eq(caseFrames,[get("records/relay-cases.json"),get("records/saved-cases.json")]),"whole-current40-LOG-frames");
 ok(late.status==="COMPLETE_RECOVERY_CUSTODY"&&late.failure===null&&late.original_LOG_requests===0&&late.original_producer_requests===0&&late.producer_rerun===false&&late.candidate===null&&late.native_acceptance===null,"current-complete-recovery-terminal");
 ok(eq(late.publication,pub)&&pub.status==="PUBLISHED_RECOVERY_CUSTODY"&&pub.commit===target.commit&&pub.tree===target.tree&&pub.parent===target.parent&&eq(pub.catalog,H.pin(I.catalog))&&pub.ref===ref.ref,"actual-publication-tree-ref-join");
 ok(pub.push_attempts===1&&pub.creation_only_expected_old===null&&pub.main_updates===0&&pub.validation_ref_updates===0&&pub.original_producer_requests===0&&pub.candidate===null&&pub.native_acceptance===null,"one-current-creation-only-publication");
 ok(pub.new_blob_payload_bytes===declared.reduce((n,r)=>n+r.identity.bytes,0)&&pub.new_blob_payload_bytes===385110930&&pub.preflight_pack.bytes===233610431&&pub.preflight_pack.bytes<=536870912&&pub.measured_actual_network_wire_bytes===null,"measured-payload-pack-qualified-wire");
 const push=pub.push_phase;
 ok(push.status==="PASS"&&push.exit_code===0&&push.failure===null&&push.stream_complete===true&&!push.overflow&&push.cleanup.complete===true&&!push.cleanup.survivors.length&&!push.cleanup.errors.length,"recorded-complete-current-push-phase");
 ok(push.argv.includes("--force-with-lease="+ref.ref+":")&&push.argv.at(-1)===target.commit+":"+ref.ref,"exact-empty-lease-push-destination");
 ok(ip(target.commit+"\t"+ref.ref+"\n",pub.exact_readback),"exact-recorded-ref-readback");
 ok(guard.status==="ADMITTED"&&guard.complete_artifact_admitted===true&&guard.failure===null&&guard.owned_cases.actual===true&&guard.owned_cases.count===6&&guard.owned_cases.passed.length===6&&guard.original_requests===0&&guard.native_commands===0,"current-six-guard-cases");
 return {schema:"p196.independent-saved-recovery.actual-tree-check.v1",status:"PASS_ACTUAL_CUSTODY_TREE_AND_EVIDENCE",target,conditions:checks.length,checks,tree_proofs:proof,typed_leaves:97,whole_read_catalog_files:87,whole_read_unique_catalog_blobs:71,current_cases:current,current_guard_cases:6,original_members:412,original_diagnostics:45,original_phases:originalPhases,original_wrapper_outcome:"FAILED",candidate:null,native_acceptance:null,pack_bytes:233610431,payload_bytes:385110930,omitted_whole_REST_reads:omitted,late_execution_identity:late.execution,late_push_stream_identities:push.streams,qualification:"Catalog plus87 catalog paths and complete Root-shared original LOG/terminal/publication/guard records were read. Two large raw maps and seven archive parts were not read wholesale through REST: their typed Git identities/sizes match selected source and actual reviewed runtime records. ZIP/gzip/CRC and large-byte streaming remain recorded-runtime evidence, not independent reinflation. The48953-byte final execution and late push-stream files were not directly reread; complete terminal/publication records retain their identities and true process status."};
};