"use strict";
const NATIVE48_RECOVERY_INPUT_MAP={"git_blob":"c0ec2cc269a5d64dee688db5945a0498e68501e9","bytes":33357,"sha256":"ac093162df2ae28a59869ae8d82d02ce76cb4b9e038606577790662be44867b4"};

function checkNative48SpentUnknownRecoveryEvidence(I,H){
  const checks=[];
  const test=(ok,label,topic)=>{checks.push({topic,label,pass:!!ok});if(!ok)throw Error("Native48 independent recovery evidence: "+label);};
  const exact=(a,b,label,topic)=>test(H.equal(a,b),label,topic);
  const pin=w=>{test(w&&typeof w.raw==="string","whole immutable wrapper",1);exact(H.textPin(w.raw),w.pin,"whole wrapper three-field identity",1);return w.pin;};
  exact(pin(I.input_map),NATIVE48_RECOVERY_INPUT_MAP,"exact bounded input-map identity",1);
  const S=JSON.parse(I.input_map.raw),D=I.documents;
  exact(I.schema,S.input_schema,"new recovery input schema",1);
  exact(Object.keys(D).sort(),Object.keys(S.documents).sort(),"exact bounded role set",1);
  const unique=new Map();
  for(const role of Object.keys(S.documents).sort()){
    exact(pin(D[role]),S.documents[role],"pinned complete role "+role,1);
    const p=D[role].pin,old=unique.get(p.git_blob);test(!old||H.equal(old,p),"no conflicting full identity "+role,1);unique.set(p.git_blob,p);
  }
  exact({roles:Object.keys(D).length,unique_documents:unique.size,unique_bytes:[...unique.values()].reduce((s,p)=>s+p.bytes,0),current_original_text_roles:Object.keys(D).filter(k=>k.startsWith("original/")).length,current_original_binary_members:6},S.counts,"bounded complete descriptor dimensions",1);
  const j=k=>JSON.parse(D[k].raw),original=p=>j("original/"+p),raw=p=>D["original/"+p].raw;
  const U=j("unknown_record"),E=j("unknown_entry"),B=j("bindings"),M=j("manifest"),P=j("prior_providers"),L=j("prior_current"),A=j("prior_adoption"),R=j("prior_ratification");
  exact(U.status,"ACTUAL_ENTRY_OUTCOME_UNKNOWN_NO_AUTOMATIC_RETRY","spent entry UNKNOWN status",2);
  exact([U.result_pin_returned,U.result_status,U.source_entry_consumed,U.authority_update_published,U.automatic_retry],[false,"UNKNOWN",true,false,false],"unknown result never converted to success or failure",2);
  exact(U.actual_entry,D.unknown_entry.pin,"spent original entry pin",2);
  exact(U.root_review,D.unknown_preentry_review.pin,"original pre-entry review retained",2);
  exact(U.hydration,D.unknown_hydration.pin,"original complete hydration retained as history",2);
  exact(U.entered_function,"buildFinite196Native48Adoption(input)","exact historical entered function named without calling it",2);
  exact(E.source.git_blob,U.source.git_blob,"spent source identity retained",2);
  exact(E.bindings,D.bindings.pin,"spent exact bindings retained",2);
  exact(E.no_automatic_retry,true,"original entry never becomes replayable",2);
  const authority={providers:D.prior_providers.pin,current:D.prior_current.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin};
  exact(authority,S.prior_authority,"current233 authority fixed in new input map",2);
  exact(authority,B.original_authority,"original runtime233 authority retained",2);
  for(const k of Object.keys(authority))exact(U.actual_authority[k],authority[k],"unknown record retains prior "+k,2);
  exact([P.providers.length,L.count,L.excluded_source_ids.length,P.providers.reduce((n,r)=>n+r.object.bytes,0)],[233,1189,1189,134077296],"already-ratified233 exact dimensions",2);
  exact(L.excluded_source_ids,[...new Set(L.excluded_source_ids)].sort(),"prior1189 ledger unchanged and canonical",2);
  exact(R.providers,D.prior_providers.pin,"ratification exact provider document",2);
  exact(R.current,D.prior_current.pin,"ratification exact ledger document",2);
  exact(R.adoption,D.prior_adoption.pin,"ratification exact adoption document",2);
  exact([R.counts.providers,R.counts.exclusions,R.counts.total_object_bytes],[233,1189,134077296],"ratified prior counts",2);
  exact(R.recompilation_of_admitted_sources_authorized,false,"previously admitted source replay remains prohibited",2);
  exact(S.history_keys,B.preserved_history_keys,"complete retained historical field inventory",2);
  exact(S.history_keys.length,240,"all240 historical fields remain selected",2);
  for(const k of S.history_keys)test(Object.prototype.hasOwnProperty.call(A,k),"retained whole historical field "+k,2);
  const unknownRB=j("unknown_physical_readback");
  exact([unknownRB.status,unknownRB.mismatches],["ALL_PATHS_MATCH",0],"unknown history physically preserved",2);
  for(const p of[D.unknown_record.pin,D.unknown_entry.pin,D.unknown_preentry_review.pin,D.unknown_hydration.pin])
    test(unknownRB.checks.some(r=>r.matched===true&&r.sha===p.git_blob),"CP845 exact unknown-history member "+p.git_blob,2);
  const O=j("observation"),OR=j("observer_receipt"),OE=j("observer_entry"),OP=j("observer_peer"),OC=j("observer_postcheck"),N=j("native_result"),V=j("inventory"),C=j("custody"),RB=j("readback"),BR=j("binary_readback"),PR=j("physical_readback"),TR=j("raw_tree_metadata");
  exact(OR.status,"ACTUAL_OBSERVATION_CLOSED","one completed actual observer",3);
  exact(OR.entry,D.observer_entry.pin,"observer receipt entry",3);
  exact(OR.result,D.observation.pin,"observer actual result pin",3);
  exact(OR.peer,D.observer_peer.pin,"observer exact distinct peer",3);
  exact(OR.root_postcheck,D.observer_postcheck.pin,"observer Root completed-output postcheck",3);
  exact(OR.findings,[],"observer receipt no findings",3);exact(OC.findings,[],"observer Root postcheck no findings",3);
  exact(OP.status,"CLOSED_BOUND_CURRENT_ORIGINAL_EVIDENCE","bound original-evidence peer",3);exact(OP.findings,[],"bound peer no findings",3);
  for(const k of["source","plan","input","peer"])exact(OE[k],OR[k],"observer single entry/receipt "+k,3);
  exact(O.plan,OR.plan,"observation exact plan pin",3);exact(OR.source,B.observer,"actual observer source remains fixed",3);
  exact(OR.plan,B.plan,"actual observer plan remains fixed",3);exact(OR.input,B.document_pins.observer_input,"actual observer input remains fixed",3);
  exact([OR.actual_observer_invocations,OR.source_compiler_invocations,OR.original_endpoint_requests,OR.authority_changes],[1,0,0,0],"observer invocation and zero action counters",3);
  exact([O.complete_batch,O.all_current_members_read,O.current_member_count,O.findings],[true,true,68,[]],"actual complete all68-member observation",3);
  exact([O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits],[3,7,7],"actual observer candidate type/audit counts",3);
  exact([O.run_id,O.job_id,O.head],[S.origin.run_id,S.origin.job_id,S.origin.head],"actual original observer origin",3);
  exact([N.run_id,N.head,N.attempt,N.run_number],[S.origin.run_id,S.origin.head,1,1],"original terminal result origin",3);
  exact(N.manifest,D.manifest.pin,"original terminal frozen manifest",3);exact(N.inventory,D.inventory.pin,"original terminal exact inventory",3);
  exact(C.origin,S.origin,"complete original custody origin",3);exact(RB.origin,S.origin,"whole-member readback origin",3);
  exact(C.current_authority.providers,D.prior_providers.pin,"custody actual233 providers",3);exact(C.current_authority.current,D.prior_current.pin,"custody prior1189",3);
  for(const [field,role]of[["result","native_result"],["inventory","inventory"],["run","run"],["jobs","jobs"],["activation_published","published_activation"],["member_readback","readback"],["physical_readback","physical_readback"]])exact(C[field],D[role].pin,"custody exact "+field,3);
  exact([C.original_log_requests,C.prior_provider_compiler_invocations,C.source_compiler_invocations,C.imported_type_compiler_invocations,C.admissions_claimed],[1,0,5,3,0],"original invocation and no pre-admission counters",3);
  exact([V.file_count,V.files.length,V.unique_blob_count,V.total_bytes],[68,68,61,2811991],"complete original68 inventory",3);
  exact([RB.file_count,RB.unique_blob_count,RB.total_bytes,RB.findings],[68,61,2811991,[]],"full original readback counts",3);
  exact(RB.inventory,D.inventory.pin,"full readback exact original inventory",3);exact(RB.binary_readback,D.binary_readback.pin,"separate actual binary whole-readback record",3);
  exact([PR.status,PR.mismatches,PR.commit],["ALL_PATHS_MATCH",0,C.physical_checkpoint.commit],"original physical checkpoint exact",3);
  exact(TR.sha,V.raw_tree,"complete original raw tree identity",3);exact(TR.truncated,false,"complete untruncated original tree",3);
  const files=new Map(V.files.map(r=>[r.path,r.pin])),rb=new Map(RB.checks.map(r=>[r.path,r])),tree=new Map(TR.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  exact(files.size,68,"all original paths distinct",3);exact(rb.size,68,"all full readback paths distinct",3);exact(tree.size,68,"complete original raw tree has exactly68 files",3);
  for(const [path,p]of files){const r=rb.get(path),t=tree.get(path);test(!!r&&!!t,"every original file present in full readback and tree "+path,3);exact(r.pin,p,"full original byte pin "+path,3);exact(r.byte_verified,true,"Root whole-byte verification "+path,3);exact([t.sha,t.size],[p.git_blob,p.bytes],"original tree byte identity "+path,3);test(PR.checks.some(x=>x.path===C.physical_checkpoint.prefix+"/"+path&&x.sha===p.git_blob&&x.matched===true),"physical original member "+path,3);
    if(path.endsWith(".olean")){exact(r.encoding,"base64","binary explicit encoding "+path,3);test(BR.results.some(x=>x.path===path&&H.equal(x.pin,p)&&x.whole_byte_read===true&&x.source_ref===C.physical_checkpoint.commit&&x.source_path===C.physical_checkpoint.prefix+"/"+path),"closed strict whole binary identity "+path,3);}
    else exact(D["original/"+path].pin,p,"new bounded whole text read "+path,3);
  }
  exact(BR.findings,[],"binary readback no findings",3);exact(BR.results.length,6,"six actual source/type objects",3);
  exact(V.files.filter(r=>r.path.endsWith(".olean")).map(r=>r.path).sort(),BR.results.map(r=>r.path).sort(),"only exact six binary members",3);
  const run=j("run"),jobs=j("jobs");exact([run.id,run.head_sha,run.status,run.run_attempt,run.run_number],[S.origin.run_id,S.origin.head,"completed",1,1],"original run terminal metadata",3);
  exact(jobs.jobs.length,1,"one actual original job",3);exact([jobs.jobs[0].id,jobs.jobs[0].status],[S.origin.job_id,"completed"],"original job terminal metadata",3);
  const AC=original("ACTIVATION_CUSTODY.json"),ACT=original("ACTIVATE.json"),PUB=j("current_publication_result"),PEER=j("current_control_peer"),REL=j("current_release"),VD=j("actual_validation_receipt"),INPUTS=original("INPUTS_VERIFIED.json"),REST=original("RESTORED_QUALIFIED.json"),RT=original("RUNTIME.json");
  exact(ACT,j("published_activation"),"saved and published activation are logically identical, distinct byte pins retained",4);
  exact(C.activation_saved,files.get("ACTIVATE.json"),"custody saved activation original serialization",4);
  exact([AC.run_id,AC.head,AC.stage_commit,AC.attempt,AC.run_number],[S.origin.run_id,S.origin.head,S.origin.stage,1,1],"activation exact actual parent origin",4);
  exact(PUB.parent,S.origin.stage,"actual publication parent remains distinct from prepared checkpoint",4);exact(PUB.commit,S.origin.head,"actual publication head",4);exact(PUB.ref.success,true,"original publication succeeded",4);
  exact(PUB.activation,D.published_activation.pin,"published activation full pin",4);
  for(const [field,role]of[["manifest","manifest"],["peer","current_control_peer"],["release","current_release"],["activation","published_activation"]])exact(AC[field],D[role].pin,"activation custody "+field,4);
  exact(PEER.status,"CLOSED_COMPACT_FINITE196_NATIVE48_CONTROL","exact original control consumer peer token",4);exact(PEER.findings,[],"original full control peer no findings",4);
  exact(REL.manifest,D.manifest.pin,"original release frozen manifest",4);exact(REL.peer,D.current_control_peer.pin,"original release exact control peer",4);exact(REL.findings,[],"original release no findings",4);
  exact(VD.status,"ACTUAL_COMPLETE_PINNED_DATA_VALIDATION_PASS","existing actual complete input predicate gate pass retained",4);exact(VD.manifest,D.manifest.pin,"existing gate frozen manifest",4);exact(VD.controller,AC.controller,"existing gate exact executed controller",4);exact([VD.unvisited_require_sites,VD.findings],[0,[]],"existing complete gate no unvisited site or finding",4);
  exact([ACT.source_count,ACT.full_public_type_count,ACT.ordered_audit_count,ACT.prior_provider_compiler_invocations_authorized,ACT.automatic_retry_allowed],[9,18,16,0,false],"fixed original source/type/audit count and no retry",4);
  exact(INPUTS.manifest,D.manifest.pin,"original verified-input manifest",4);exact(INPUTS.baseline,M.baseline,"entire original verified baseline",4);exact(INPUTS.counts,M.counts,"entire original verified counts",4);
  exact([INPUTS.excluded_source_count,INPUTS.prior_qualification_scope_unchanged,INPUTS.old_source_type_provider_invocations,INPUTS.old_original_endpoint_requests],[1189,true,0,0],"original fresh source/exclusion preflight",4);
  exact(INPUTS.verified,M.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),"all nine original input source/driver/API/peer rows",4);
  exact([REST.provider_count,REST.providers.length,REST.object_bytes,REST.provider_compiler_invocations,REST.prior_type_reexecutions,REST.old_archive_downloads,REST.old_original_endpoint_requests],[233,233,134077296,0,0,0,0],"original exact233 copy-only restore counters",4);
  exact(REST.authority,M.baseline,"original restore whole baseline",4);
  for(let i=0;i<233;i++){const r=REST.providers[i],p=P.providers[i];for(const key of["module","source","object","imports"])exact(r[key],p[key],"copied accepted provider"+i+" "+key,4);exact(r.qualification,Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(p,k)).map(k=>[k,p[k]])),"literal accepted provider"+i+" qualification scope",4);exact([r.provider_compiler_invocations,r.prior_type_reexecutions],[0,0],"no accepted provider"+i+" proof/type replay",4);}
  exact([RT.archive,RT.executable,RT.hydration_receipt,RT.version_from_original,RT.version_probe_invocations],[M.runtime.archive,M.runtime.executable,M.runtime.hydration_pin,M.runtime.version,0],"exact original official runtime record",4);
  const batch=original("BATCH_RECEIPT.json"),pass=[],failed=[],uninvoked=[],entered=[],newObjects=[],types=[],sourceAudits=[],auditCounts=[],available=new Set(P.providers.map(p=>p.module));
  exact([batch.run_id,batch.head,batch.manifest],[S.origin.run_id,S.origin.head,D.manifest.pin],"original complete batch origin",5);
  exact([batch.source_compiler_invocations,batch.imported_type_compiler_invocations,batch.prior_provider_compiler_invocations,batch.prior_type_reexecutions,batch.old_original_endpoint_requests,batch.automatic_retry_allowed],[5,3,0,0,0,false],"original batch invocation counters",5);
  const expectedLean="/home/runner/work/_temp/native311-runtime-"+S.origin.run_id+"/lean-4.19.0-linux/bin/lean",root="/home/runner/work/_temp/p196-finite196-native48-"+S.origin.run_id;
  const look=(a,path)=>path.reduce((x,k)=>x[k],a);
  const readAxioms=text=>[...text.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g)].map(m=>({declaration:m[1],axioms:m[2]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[]}));
  for(const t of M.build_order){const i=t.index,dir="source_"+i,pub=dir+"_public_types",un=files.has(dir+"/UNINVOKED.json"),enteredHere=files.has(dir+"/SOURCE_CONSUMED.json");
    test(un!==enteredHere,"exact invoked versus uninvoked partition "+i,6);
    test(!P.providers.some(p=>p.module===t.module||H.equal(p.source,t.source)),"selected source was not previously qualified "+i,6);
    test(!L.excluded_source_ids.includes(t.source.git_blob),"selected original source was fresh in prior1189 "+i,6);
    const state=O.source_dispositions.find(r=>r.index===i);test(!!state,"observed disposition exists "+i,6);exact([state.module,state.source],[t.module,t.source],"observed exact source identity "+i,6);
    if(un){const r=original(dir+"/UNINVOKED.json");exact([r.index,r.module,r.source,r.status,r.compiler_invocations],[i,t.module,t.source,"EXPLICIT_UNINVOKED",0],"explicit original uninvoked row "+i,6);exact([...files.keys()].filter(k=>k.startsWith(dir+"/")||k.startsWith(pub+"/")),[dir+"/UNINVOKED.json"],"uninvoked identity has no process/source/type/object records "+i,6);test(r.blocked_imports.length>0&&r.blocked_imports.every(m=>t.imports.includes(m)&&!available.has(m)),"original blocked dependencies remain unavailable "+i,6);exact([state.status,state.consumed],["EXPLICIT_UNINVOKED",false],"observed uninvoked state "+i,6);uninvoked.push(i);continue;}
    entered.push(i);const consume=original(dir+"/SOURCE_CONSUMED.json"),start=original(dir+"/PROCESS_STARTED.json"),r=original(dir+"/RECEIPT.json"),q=original(dir+"/QUALIFIED_RECEIPT.json");
    const objectPath=dir+"/"+t.module.split(".").pop()+".olean";
    exact(consume.target,t,"whole original source consumption target "+i,5);exact([consume.status,consume.reentry_allowed,consume.historical_object_reused,consume.unknown_outcome_requires_preservation],["CONSUMED_BEFORE_PROCESS_ENTRY",false,false,true],"source entry remains consumed without retry "+i,5);
    exact(consume.command,[expectedLean,"-j","1","-o",root+"/"+objectPath,t.relative_source],"original exact source command "+i,5);exact(consume.limits,M.limits,"source budget remains literal "+i,5);
    exact([start.module,start.source,start.role,start.new_guard_source_compiler_invocations,start.dependency_cache_compiler_invocations],[t.module,t.source,"new_guard_source",1,0],"actual started source identity "+i,5);test(Number.isInteger(start.pid)&&start.pid>0,"actual source process started "+i,5);
    exact([r.module,r.source,r.role,r.original_invocations,r.new_guard_source_compiler_invocations,r.dependency_cache_compiler_invocations,r.historical_object_reused,r.historical_registry_or_ledger_writes],[t.module,t.source,"new_guard_source",1,1,0,false,0],"isolated original source receipt "+i,5);
    exact(r.limits,M.limits,"original source receipt fixed limits "+i,5);
    exact(D["original/"+dir+"/SOURCE.lean.txt"].pin,t.source,"complete original source bytes "+i,5);
    exact(r.stdout,{bytes:files.get(dir+"/STDOUT.txt").bytes,sha256:files.get(dir+"/STDOUT.txt").sha256},"original source stdout identity "+i,5);exact(r.stderr,{bytes:files.get(dir+"/STDERR.txt").bytes,sha256:files.get(dir+"/STDERR.txt").sha256},"original source stderr identity "+i,5);
    exact(q.original,r,"qualified row retains whole original source receipt "+i,5);exact([q.index,q.module,q.source,q.historical_object_reused,q.historical_registry_or_ledger_writes],[i,t.module,t.source,false,0],"qualified row exact source identity "+i,5);exact(batch.results.find(x=>x.index===i),q,"whole original batch qualified row "+i,5);
    if(q.status==="PASS"){
      exact([r.status,r.exit_code,r.adoptable_object,q.usable_fresh_object],["PASS",0,true,true],"source pass and original object eligibility "+i,5);
      exact(r.candidate_object,files.get(objectPath),"original complete source object identity "+i,5);
      test(t.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)),"every successful source imported only previously qualified or prior successful objects "+i,5);
      const tr=original(pub+"/RECEIPT.json"),te=original(pub+"/AUDIT_ENTRY.json"),a=j("candidate_"+i+"_API"),p=j("candidate_"+i+"_peer");
      exact(q.imported_type_audit,tr,"whole qualified imported-type receipt "+i,5);exact(batch.type_results.find(x=>H.equal(x.source,t.public_type_audit.source)),tr,"whole original batch imported-type row "+i,5);
      exact([tr.status,tr.exit_code,tr.source,tr.public_type_count,tr.structure_field_count,tr.accepted_provider_source_invocations,tr.original_subject_proof_recompilations,tr.separate_official_object_checker],["PASS",0,t.public_type_audit.source,t.public_type_audit.public_type_count,t.public_type_audit.structure_field_count,0,0,false],"complete imported-type pass contract "+i,5);
      exact([te.source,te.accepted_provider_source_invocations,te.original_subject_proof_recompilations,te.separate_official_object_checker,te.automatic_retry_allowed],[t.public_type_audit.source,0,0,false,false],"single isolated imported driver entry "+i,5);
      const command=[expectedLean,"-j","1","-o",root+"/"+pub+"/Audit.olean",t.public_type_audit.relative_source];exact(tr.command,command,"exact original imported-type command "+i,5);exact(te.command,command,"type entry command unchanged "+i,5);exact(tr.limits,M.limits,"imported-type receipt limits "+i,5);exact(te.limits,M.limits,"imported-type entry limits "+i,5);
      exact(D["original/"+pub+"/AUDIT.lean.txt"].pin,t.public_type_audit.source,"complete original imported driver bytes "+i,5);
      exact(tr.stdout,files.get(pub+"/STDOUT.txt"),"imported driver stdout identity "+i,5);exact(tr.stderr,files.get(pub+"/STDERR.txt"),"imported driver stderr identity "+i,5);exact(raw(pub+"/STDERR.txt"),"","successful imported driver stderr empty "+i,5);exact(raw(dir+"/STDERR.txt"),"","successful source stderr empty "+i,5);
      exact(readAxioms(raw(dir+"/STDOUT.txt")),r.printed_axioms,"independent source axiom stdout parse "+i,5);exact(readAxioms(raw(pub+"/STDOUT.txt")),tr.printed_axioms,"independent imported axiom stdout parse "+i,5);exact(r.printed_axioms,tr.printed_axioms,"source/imported axiom sets agree "+i,5);
      exact(r.printed_axioms.map(x=>x.declaration),t.audits,"complete ordered source audit names "+i,5);exact(tr.printed_axioms.map(x=>x.declaration),t.public_type_audit.audits,"complete ordered imported audit names "+i,5);test(r.printed_axioms.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))),"no unapproved or sorry axiom "+i,5);
      exact(D["candidate_"+i+"_API"].pin,t.api,"actual candidate full API pin "+i,5);exact(D["candidate_"+i+"_peer"].pin,t.peer,"actual candidate full peer pin "+i,5);
      exact([p.subject.source,p.subject.driver,p.subject.API],[t.source,t.public_type_audit.source,t.api],"closed whole source/type/API peer subjects "+i,5);exact(p.status,t.peer_status,"literal candidate peer status "+i,5);exact(look(p,t.peer_findings_check.path),t.peer_findings_check.expected,"candidate peer exact findings "+i,5);
      exact(look(a,t.api_source_text_path),raw(dir+"/SOURCE.lean.txt"),"whole approved API source matches actual compiler bytes "+i,5);exact(look(a,t.api_driver_text_path),raw(pub+"/AUDIT.lean.txt"),"whole approved API full-type driver matches actual compiler bytes "+i,5);exact(look(a,t.api_ordered_audits_path),t.audits,"approved API ordered audit list "+i,5);
      exact(a.public_types.length,t.public_type_audit.public_type_count,"every complete public type present "+i,5);
      for(const typ of a.public_types){exact(typ.source,t.source,"full public type defining source "+i+" "+typ.name,5);test(typeof typ.complete_imported_type==="string"&&typ.complete_imported_type.length>0,"complete imported type text "+i+" "+typ.name,5);test(raw(pub+"/AUDIT.lean.txt").includes(typ.complete_imported_example),"whole imported example literal "+i+" "+typ.name,5);exact(H.textPin(typ.complete_imported_type),typ.type_identity,"complete imported type identity "+i+" "+typ.name,5);exact(H.textPin(typ.complete_imported_example),typ.example_identity,"complete imported example identity "+i+" "+typ.name,5);}
      const candidate=O.admitted_candidates.find(x=>x.index===i);test(!!candidate,"closed actual observer candidate "+i,5);
      exact([candidate.module,candidate.source,candidate.object,candidate.driver,candidate.public_type_count,candidate.ordered_audits,candidate.printed_axioms],[t.module,t.source,r.candidate_object,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits,r.printed_axioms],"full observed candidate tuple independently reconciled "+i,5);
      exact([candidate.source_receipt,candidate.qualified_receipt,candidate.type_receipt],[files.get(dir+"/RECEIPT.json"),files.get(dir+"/QUALIFIED_RECEIPT.json"),files.get(pub+"/RECEIPT.json")],"candidate exact original receipt pins "+i,5);
      exact(candidate.object_member,{path:objectPath,pin:files.get(objectPath)},"candidate source-object member "+i,5);exact(candidate.type_object_member,{path:pub+"/Audit.olean",pin:files.get(pub+"/Audit.olean")},"candidate imported-type-object member "+i,5);
      exact([state.status,state.consumed],["SOURCE_AND_TYPE_PASS_CANDIDATE",true],"observed source/type candidate disposition "+i,5);
      pass.push(i);newObjects.push(r.candidate_object);types.push(tr.public_type_count);sourceAudits.push(...t.audits);auditCounts.push(t.audits.length);available.add(t.module);
    }else{
      exact([q.status,q.usable_fresh_object,r.status,r.adoptable_object],["REJECTED",false,"REJECTED",false],"original source rejection remains nonadmissible "+i,6);test(r.exit_code!==0,"rejected original exit code "+i,6);test(!files.has(objectPath)&&![...files.keys()].some(x=>x.startsWith(pub+"/")),"rejected source has no qualified or imported-type object "+i,6);test(!O.admitted_candidates.some(x=>x.index===i),"rejected source absent from observer candidates "+i,6);exact([state.status,state.consumed,state.admitted],["SOURCE_REJECTED",true,false],"observed rejected source disposition "+i,6);failed.push(i);
    }
  }
  exact(pass,S.expected_partition.source_pass,"exact three source/type passes",6);exact(failed,S.expected_partition.source_rejected,"exact two source rejections",6);exact(uninvoked,S.expected_partition.uninvoked,"exact four explicit uninvoked",6);exact(entered,S.expected_partition.source_entered,"exact five source consumption markers",6);
  exact(batch.results.map(r=>r.index),entered,"batch contains all and only actual entered sources",6);exact(batch.uninvoked.map(r=>r.index),uninvoked,"batch contains all and only uninvoked sources",6);exact(O.source_dispositions.map(r=>r.index),M.build_order.map(t=>t.index),"observer disposition covers all nine targets",6);exact(O.admitted_candidates.map(r=>r.index),pass,"observer candidates equal independently derived pass set",6);
  exact([types.reduce((n,x)=>n+x,0),auditCounts.reduce((n,x)=>n+x,0),newObjects.reduce((n,x)=>n+x.bytes,0)],[7,7,1880120],"derived complete types/audits/object bytes",7);
  const consumedIds=entered.map(i=>M.build_order[i].source.git_blob),ids=[...new Set([...L.excluded_source_ids,...consumedIds])].sort();
  exact(ids.length,1194,"only five new source IDs extend prior1189",7);test(consumedIds.every(s=>!L.excluded_source_ids.includes(s)),"no reused consumed source identity",7);
  exact({providers:P.providers.length+pass.length,exclusions:ids.length,object_bytes:P.providers.reduce((n,r)=>n+r.object.bytes,0)+newObjects.reduce((n,r)=>n+r.bytes,0)},S.prospective_only,"independent prospective exact union dimensions",7);
  test(new Set([...P.providers.map(r=>r.module),...pass.map(i=>M.build_order[i].module)]).size===236,"no provider module replacement",7);
  test(new Set([...P.providers.map(r=>r.source.git_blob),...pass.map(i=>M.build_order[i].source.git_blob)]).size===236,"no accepted source identity replacement",7);
  exact(S.historical_validator_or_builder_calls,0,"no historical invocation required by recipe",8);exact(S.original_current_validator_or_builder_calls,0,"no original current invocation required by recipe",8);exact(S.original_observer_or_native_calls,0,"no observer/native invocation required by recipe",8);exact(S.no_automatic_retry,true,"separate recovery never makes spent entry replayable",8);
  return{schema:"P196_NATIVE48_SPENT_UNKNOWN_RECOVERY_EVIDENCE_CHECKS_V1",status:"BOUNDED_CURRENT_EVIDENCE_RECONCILED_NO_ADOPTION_OUTPUT_CREATED",input_map:NATIVE48_RECOVERY_INPUT_MAP,comparisons:checks.length,checks,findings:[],topic_count:8,unknown_entry:D.unknown_entry.pin,unknown_record:D.unknown_record.pin,original_adopter_outcome:"UNKNOWN",actual_native_origin:S.origin,derived_partition:{passed:pass,rejected:failed,uninvoked,entered,full_types:7,ordered_audits:7,new_object_bytes:1880120},prospective_only:S.prospective_only,outputs_created:0,execution:{original_or_retained_validators:0,original_or_retained_builders:0,observer:0,native:0,source:0,type:0,original_endpoints:0,refs:0}};
}

const NATIVE48_RECOVERY_EVIDENCE_CHECKER={"git_blob":"a687f311d709536c191d5ca3f0c417e14effdfda","bytes":28207,"sha256":"18b30191f4adc851b06497316ce30e20b76609a68136398c38b6ee9149ab0be9"};

function reconcileNative48SpentUnknownAdopter(I,H,X){
  const evidence=checkNative48SpentUnknownRecoveryEvidence(I,H);
  const checks=[];
  const require=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error("Native48 separate reconciliation: "+label);};
  const exact=(a,b,label)=>require(H.equal(a,b),label);
  const copy=x=>JSON.parse(JSON.stringify(x));
  const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return{pin:H.textPin(raw),raw};};
  const D=I.documents,j=k=>JSON.parse(D[k].raw),S=JSON.parse(I.input_map.raw);
  const P=j("prior_providers"),L=j("prior_current"),A=j("prior_adoption"),R=j("prior_ratification"),B=j("bindings");
  const O=j("observation"),OR=j("observer_receipt"),C=j("custody"),V=j("inventory"),U=j("unknown_record");
  const M=j("manifest"),original=p=>j("original/"+p),files=new Map(V.files.map(r=>[r.path,r.pin]));
  exact(Object.keys(X).sort(),["entry","peer","source"],"exact new recovery execution envelope");
  for(const name of["source","peer","entry"]){
    require(X[name]&&typeof X[name].raw==="string","complete new "+name+" wrapper");
    exact(H.textPin(X[name].raw),X[name].pin,"complete new "+name+" identity");
  }
  const peer=JSON.parse(X.peer.raw),entry=JSON.parse(X.entry.raw);
  exact(peer.status,"CLOSED_NATIVE48_SPENT_UNKNOWN_RECOVERY_STATIC_REVIEW","new independent recovery peer status");
  exact(peer.findings,[],"new independent recovery peer findings");
  const subject={source:X.source.pin,input_map:NATIVE48_RECOVERY_INPUT_MAP,evidence_checker:NATIVE48_RECOVERY_EVIDENCE_CHECKER,
    unknown_entry:D.unknown_entry.pin,unknown_record:D.unknown_record.pin,prior_providers:D.prior_providers.pin,
    prior_current:D.prior_current.pin,prior_adoption:D.prior_adoption.pin,prior_ratification:D.prior_ratification.pin};
  for(const k of Object.keys(subject))exact(peer.subject[k],subject[k],"new reviewed subject "+k);
  exact(entry.schema,"P196_ROOT_NATIVE48_SPENT_UNKNOWN_RECOVERY_ENTRY_V1","new Root recovery entry schema");
  exact(entry.status,"ROOT_AUTHORIZED_SINGLE_BOUNDED_RECOVERY","new Root recovery entry status");
  exact(entry.entry,"reconcileNative48SpentUnknownAdopter(I,H,X)","new distinct callable entry");
  for(const k of Object.keys(subject))exact(entry[k],subject[k],"new Root entry fixed "+k);
  exact(entry.peer,X.peer.pin,"new Root entry distinct peer pin");
  exact([entry.authorized,entry.automatic_retry_allowed,entry.original_or_retained_validator_builder_calls_authorized,
    entry.original_endpoint_calls_authorized,entry.source_type_or_native_calls_authorized],
    [true,false,0,0,0],"one separate authorized reconciliation with no replay grants");
  exact(entry.original_adopter_outcome,"UNKNOWN","Root entry preserves spent original UNKNOWN");
  require(!/^function\s+buildFinite196Native48Adoption\s*\(/m.test(X.source.raw),"original builder is not installed");
  require(!/^function\s+validateFinite196Native48Adoption\s*\(/m.test(X.source.raw),"original current validator is not installed");
  exact(H.textPin(X.source.raw.slice(0,X.source.raw.indexOf("\nconst NATIVE48_RECOVERY_EVIDENCE_CHECKER="))),
    NATIVE48_RECOVERY_EVIDENCE_CHECKER,"new source retains the entire reviewed current evidence checker");

  const states=copy(O.source_dispositions),passed=evidence.derived_partition.passed;
  const consumed=states.filter(s=>s.consumed===true),rejected=states.filter(s=>s.status==="SOURCE_REJECTED");
  const uninvoked=states.filter(s=>s.status==="EXPLICIT_UNINVOKED"),admissions=[];
  const p=(path)=>{require(files.has(path),"required original member "+path);return copy(files.get(path));};
  for(const i of passed){
    const t=M.build_order[i],dir="source_"+i,pub=dir+"_public_types";
    const r=original(dir+"/RECEIPT.json"),tr=original(pub+"/RECEIPT.json");
    const objectPath=dir+"/"+t.module.split(".").pop()+".olean";
    admissions.push({
      index:i,module:t.module,source:copy(t.source),object:copy(r.candidate_object),
      status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:copy(S.origin),
      public_types:tr.public_type_count,ordered_source_audits:copy(t.audits),
      ordered_type_audits:copy(t.public_type_audit.audits),printed_axioms:copy(r.printed_axioms),
      driver:copy(t.public_type_audit.source),
      evidence:{consumed:p(dir+"/SOURCE_CONSUMED.json"),started:p(dir+"/PROCESS_STARTED.json"),
        source_receipt:p(dir+"/RECEIPT.json"),qualified_receipt:p(dir+"/QUALIFIED_RECEIPT.json"),
        source_stdout:p(dir+"/STDOUT.txt"),source_stderr:p(dir+"/STDERR.txt"),
        type_entry:p(pub+"/AUDIT_ENTRY.json"),type_receipt:p(pub+"/RECEIPT.json"),
        type_stdout:p(pub+"/STDOUT.txt"),type_stderr:p(pub+"/STDERR.txt")},
      object_member:{path:objectPath,pin:p(objectPath)},
      type_object_member:{path:pub+"/Audit.olean",pin:p(pub+"/Audit.olean")},
      scope:"Actual original Lean4.19 source and exact imported complete-type PASS; no proof, type or binary checker replay.",
      source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)
    });
  }
  const selectedEvidence=M.build_order.map(t=>{
    const dir="source_"+t.index,pub=dir+"_public_types",admission=admissions.find(a=>a.index===t.index);
    const members=V.files.filter(r=>r.path.startsWith(dir+"/")||r.path.startsWith(pub+"/"));
    return{index:t.index,module:t.module,source:copy(t.source),driver:copy(t.public_type_audit.source),
      source_API:copy(t.api),source_peer:copy(t.peer),imports:copy(t.imports),original_run:copy(S.origin),
      required_public_types:t.public_type_audit.public_type_count,ordered_source_audits:copy(t.audits),
      ordered_type_audits:copy(t.public_type_audit.audits),disposition:copy(states.find(s=>s.index===t.index)),
      original_members:copy(members),original_object:admission?{...copy(admission.object_member),admitted:true}:null};
  });
  const ids=[...new Set([...L.excluded_source_ids,...consumed.map(s=>s.source.git_blob)])].sort();
  const providers=[...copy(P.providers),...copy(admissions)],newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  exact(admissions.map(r=>r.index),[0,3,4],"only the three independently reconciled original passes");
  exact(consumed.map(r=>r.index),[0,1,3,4,6],"only five actual original source entries");
  exact(rejected.map(r=>r.index),[1,6],"both failed original sources remain consumed and excluded");
  exact(uninvoked.map(r=>r.index),[2,5,7,8],"four never-entered sources remain uninvoked");
  exact(providers.slice(0,233),P.providers,"all complete first233 provider rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  require(new Set(providers.map(r=>r.source.git_blob)).size===providers.length,"no qualified source replacement");
  exact({providers:providers.length,exclusions:ids.length,object_bytes:providers.reduce((n,r)=>n+r.object.bytes,0)},
    S.prospective_only,"exact236/1194/135957416 union");
  exact(newBytes,1880120,"exact three new original object bytes");
  const histories=Object.fromEntries(S.history_keys.map(k=>[k,copy(A[k])]));
  const spentUnknown={record:D.unknown_record.pin,record_value:copy(U),entry:D.unknown_entry.pin,
    entry_record:copy(j("unknown_entry")),preentry_review:D.unknown_preentry_review.pin,hydration:D.unknown_hydration.pin,
    physical_readback:D.unknown_physical_readback.pin,result_pin_returned:false,result:null,outcome:"UNKNOWN",
    entry_spent:true,automatic_retry_allowed:false,original_builder_pass_claimed:false,
    data_function_entry_added_to_lean_consumption:false};
  const recovery={schema:"P196_NATIVE48_SEPARATE_SPENT_UNKNOWN_RECONCILIATION_PROVENANCE_V1",
    source:X.source.pin,entry:X.entry.pin,peer:X.peer.pin,input_map:NATIVE48_RECOVERY_INPUT_MAP,
    evidence_checker:NATIVE48_RECOVERY_EVIDENCE_CHECKER,prior_authority:copy(S.prior_authority),
    original_spent_unknown:spentUnknown,
    basis:"Independent current original source/type receipts, complete imported examples and audits, closed original whole-member readbacks, actual observer48, and already-ratified233.",
    original_or_retained_validator_builder_calls:0,original_observer_calls:0,
    original_native_source_type_calls:0,original_endpoint_calls:0,
    historical_verifier_reexecution:false,original_current_builder_result_reconstructed:false,
    binary_bytes_reread_by_reconciliation:false,
    binary_evidence_scope:"The six exact original binary identities are joined to Root's closed whole-byte readback; no new binary checker or compiler is executed.",
    automatic_retry_allowed:false,root_ratification_required:true};
  const counts={original_runtime_providers:233,prior_providers:233,admitted:3,providers:236,entered:5,
    rejected:2,source_rejected:2,held_source_objects:0,held_source_object_bytes:0,uninvoked:4,
    unresolved:0,no_source_entry:0,exclusions:1194,new_public_types:7,new_ordered_audits:7,
    total_object_bytes:135957416,held_source_consumption_delta:0};
  const priorReceipt=B.records.prior_adopter_receipt;
  const adoption={
    schema:"P196_FINITE196_NATIVE48_ROOT_RECONCILIATION_V1",
    status:"INDEPENDENT_NATIVE48_EVIDENCE_RECONCILED_PENDING_ROOT_RATIFICATION",
    ...histories,
    reconciliation:recovery,original_adopter_entry_outcome:"UNKNOWN",original_adopter_result:null,
    original_adopter_replay_authorized:false,origin:copy(S.origin),inventory:D.inventory.pin,custody:D.custody.pin,
    observer:OR.source,observer_plan:OR.plan,observer_input:OR.input,observer_result:D.observation.pin,
    observer_peer:D.observer_peer.pin,actual_observer_entry:D.observer_entry.pin,actual_observer_receipt:D.observer_receipt.pin,
    observer_postcheck:D.observer_postcheck.pin,actual_observer_invocations:1,complete_results:1,valid_results:1,
    original_job_log_requests:1,observer_execution:copy(B.observer_execution),
    prior_actual233:D.prior_providers.pin,prior_current1189:D.prior_current.pin,
    prior_native47_adoption:D.prior_adoption.pin,prior_native47_ratification:D.prior_ratification.pin,
    prior_native47_ratification_record:copy(R),prior_native47_observer_execution:copy(A.observer_execution),
    prior_native47_observer_result:A.observer_result,prior_native47_actual_observer_entry:A.actual_observer_entry,
    prior_native47_actual_observer_receipt:A.actual_observer_receipt,
    prior_native47_data_adopter_history:{source:priorReceipt.source,bindings:priorReceipt.bindings,
      input_map:priorReceipt.input_map,entry:priorReceipt.entry,result:priorReceipt.result,
      receipt:R.actual_adopter_receipt,peer:priorReceipt.full_peer,postcheck:priorReceipt.root_postcheck,
      actual_invocations:1,complete_results:1,qualification:"Already-ratified history, not reexecuted by recovery."},
    prior_native47_publication_history:copy(A.current_native47_publication_history),
    prior_native47_complete_validation_preflight:copy(A.complete_validation_preflight),
    prior_native47_syntax_only_preflight:copy(A.syntax_only_preflight),
    prior_native47_original_execution_authority:copy(A.original_execution_authority),
    historical_native47_source:B.historical_native47_source,historical_native47_bindings:B.historical_native47_bindings,
    historical_native47_input_map:B.historical_native47_input_map,
    original_execution_authority:{...copy(S.prior_authority),provider_count:233,total_object_bytes:134077296,manifest:D.manifest.pin},
    complete_validation_preflight:copy(B.actual_complete_validation_preflight),syntax_only_preflight:copy(B.actual_syntax_preflight),
    current_native48_publication_history:copy(B.current_native48_publication_history),
    native42_transport_history:copy(A.native42_transport_history),
    current_native48_transport_history:copy(B.current_transport_history),
    frozen_manifest_identity:copy(B.frozen_manifest_identity),current_native48_manifest_identity:D.manifest.pin,
    no_native41_adoption_invented:true,no_native44_adoption_invented:true,
    current_native48_activation_consumer_reuse:copy(B.current_activation_consumer_reuse),
    prior_native47_activation_consumer_reuse:copy(A.current_native47_activation_consumer_reuse),
    companion_physical_checkpoint:copy(B.actual_companion_checkpoint),
    companion_physical_readback:D.observer_companion_readback.pin,
    physical_checkpoint:copy(C.physical_checkpoint),physical_readback:D.physical_readback.pin,
    whole_member_readback:D.readback.pin,binary_full_readback:D.readback.pin,
    original_raw_tree:V.raw_tree,original_raw_tree_record:D.raw_tree_metadata.pin,
    comparisons:evidence.comparisons,findings:[],complete_batch:true,complete_partition:true,
    source_and_type_admissions:admissions,rejected_sources:copy(rejected),source_rejected_only:copy(rejected),
    consumed:copy(consumed),uninvoked:copy(uninvoked),unresolved_sources:[],no_source_entry:[],
    source_dispositions:states,selected_source_evidence:selectedEvidence,held_source_objects:[],
    original_uninvoked_records:uninvoked.map(s=>({pin:p("source_"+s.index+"/UNINVOKED.json"),
      record:copy(original("source_"+s.index+"/UNINVOKED.json"))})),
    held_source_recompilation_authorized:false,original_provider_count:233,admission_base_provider_count:233,
    provider_count_after_admission:236,prior_provider_scopes_unchanged:true,first233_complete_rows_literal:true,
    new_original_object_bytes:newBytes,provider_recompilations:0,original_failed_held_driver_credit:0,
    held_source_consumption_delta:0,counts,
    global_status:copy(A.global_status),closed_original_routes:copy(A.closed_original_routes),
    additional_prior_closed_routes:copy(A.additional_prior_closed_routes),
    current_closed_routes:{original_native48:true,original_job_log:true,original_observer48:true,
      original_adopter48:{entry:D.unknown_entry.pin,spent:true,outcome:"UNKNOWN",replay_allowed:false}},
    qualification:"All233 prior complete qualification rows and240 historical fields remain literal. Only original Native48 source plus full imported-type PASS records0/3/4 are appended. This separate reconciliation does not claim that the spent original data adopter returned or passed.",
    native48_route_owner:"Root owns this separate reconciliation entry and ratification. All original native, observer, log and spent-adopter routes remain closed."
  };
  for(const k of S.history_keys)exact(adoption[k],A[k],"complete retained historical field "+k);
  exact(adoption.reconciliation.original_spent_unknown.record_value,U,"whole UNKNOWN record retained literally");
  exact(adoption.original_adopter_entry_outcome,"UNKNOWN","no original builder completion fabricated");
  exact(adoption.source_and_type_admissions.map(r=>r.source),passed.map(i=>M.build_order[i].source),"only original successful source identities admitted");
  exact(adoption.consumed,states.filter(s=>s.consumed),"source consumption never reset");
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL1194_CONSUMPTION_V1",
    status:"INDEPENDENT_NATIVE48_SOURCE_CONSUMPTION_UNION_PENDING_ROOT_RATIFICATION",
    prior_context:D.prior_current.pin,prior_count:1189,
    retained_held_type_qualification:A.prior_held_type_adoption,held_source_consumption_delta:0,
    native48_adoption:adoptionDoc.pin,native48_reconciliation:adoptionDoc.pin,
    native48_observation:D.observation.pin,native48_inventory:D.inventory.pin,
    recovery_entry:X.entry.pin,spent_unknown_adopter_entry:D.unknown_entry.pin,
    entered_native48:copy(consumed),entered_native48_count:5,native48_uninvoked:copy(uninvoked),
    native48_unresolved:[],native48_no_source_entry:[],excluded_source_ids:ids,count:1194,
    ordering:"SORTED_UNION_PRIOR1189_AND_EXACT_NATIVE48_SOURCE_CONSUMED_MARKERS",
    data_function_entry_added_to_source_ledger:false,source_or_provider_or_audit_execution_by_reconciliation:0,
    historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  exact(current.excluded_source_ids,[...new Set([...L.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort(),
    "exact source-only ledger union");
  exact(current.excluded_source_ids.filter(x=>!L.excluded_source_ids.includes(x)),consumed.map(r=>r.source.git_blob).sort(),
    "only five actual Lean source identities newly excluded");
  const currentDoc=wrap(current);
  const pool={
    schema:"P196_ACTUAL236_QUALIFIED_PROVIDER_TABLE_V1",
    status:"INDEPENDENT_NATIVE48_QUALIFIED_OBJECT_UNION_PENDING_ROOT_RATIFICATION",
    retained_actual233:D.prior_providers.pin,retained_native47_adoption:D.prior_adoption.pin,
    retained_held_type_adoption:A.prior_held_type_adoption,
    adoption:adoptionDoc.pin,reconciliation:adoptionDoc.pin,current1194:currentDoc.pin,
    recovery_entry:X.entry.pin,spent_unknown_adopter_entry:D.unknown_entry.pin,
    providers,
    counts:{prior_qualified:233,original_runtime_qualified:233,new_source_and_type_admissions:3,providers:236,
      total_object_bytes:135957416,new_object_bytes:newBytes,new_public_types:7,new_ordered_audits:7,
      held_source_consumption_delta:0,held_source_recompilations:0},
    binary_full_readback:{prior233:copy(P.binary_full_readback),native48:D.readback.pin},
    qualification:"First233 provider rows are literal. Three original48 source and imported-type passes are independently reconciled. The original data-adopter outcome remains UNKNOWN; no old source, type, observer, validator or builder is replayed."
  };
  exact(pool.providers.slice(0,233),P.providers,"output first233 complete rows literal");
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),135957416,"output complete object-byte sum");
  exact(pool.providers.slice(233),admissions,"output exactly three additions");
  const poolDoc=wrap(pool);
  return{
    schema:"P196_NATIVE48_SPENT_UNKNOWN_RECONCILIATION_RESULT_V1",
    status:"INDEPENDENT_DATA_ONLY_RECORDS_FOR_ROOT_RATIFICATION",
    documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},
    counts,complete_batch:true,original_adopter_outcome:"UNKNOWN",original_adopter_result:null,
    original_entry_spent:true,original_entry_replay_authorized:false,
    recovery_entry:X.entry.pin,recovery_peer:X.peer.pin,recovery_source:X.source.pin,
    evidence_validation:evidence,output_construction:{comparisons:checks.length,checks,findings:[]},
    execution:{original_or_retained_validators:0,original_or_retained_builders:0,observer:0,native:0,
      provider:0,source:0,driver:0,binary_checker:0,original_endpoints:0,refs:0,external_writes:0},
    root_action_required:"Publish these exact returned documents, independently check their rows and source-only union, and ratify the separate recovery. Do not relabel or retry the original UNKNOWN entry."
  };
}
