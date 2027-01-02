function validateFinite196Native45Adoption(input){
 const B=NATIVE45_ADOPTION_BINDINGS;
 const metadata=inspectNative45AdopterMetadata(input,B,{equal,textPin});
 const {audit,values,D,plan,prior,ledger,priorAdoption,ratification43,obs,native,refs,rb}=metadata;
 const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native45 adoption input: "+label);};
 const exact=(a,b,label)=>require(equal(a,b),label),copy=x=>JSON.parse(JSON.stringify(x));
 const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const read=(w,label,pin)=>{require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" whole wrapper");exact(textPin(w.raw),w.pin,label+" complete bytes");if(pin)exact(w.pin,pin,label+" identity");return JSON.parse(w.raw);};
 const retainedMap=values.historical_native43_input_map,retainedInput=input.retained_native43;
 exact([retainedMap.schema,retainedMap.input_schema,retainedMap.source,retainedMap.bindings],["P196_NATIVE43_ADOPTER_INPUT_MAP_V1","P196_FINITE196_NATIVE43_ADOPTION_BUILDER_INPUT_V1",B.historical_native43_source,B.historical_native43_bindings],"complete retained43 validation interface");
 require(retainedInput&&typeof retainedInput==="object","whole retained43 immutable map hydration");
 exact(retainedInput.schema,retainedMap.input_schema,"retained43 schema");
 exact(Object.keys(retainedInput.documents).sort(),Object.keys(retainedMap.documents).sort(),"all retained43 roles");
 for(const[k,p]of Object.entries(retainedMap.documents))exact(retainedInput.documents[k].pin,p,"retained43 exact role "+k);
 const retained=validateFinite196Native43Adoption(retainedInput);
 exact(retained.status,"EXACT_ACTUAL_OBSERVATION_AND_LITERAL214_PREFIX_VALIDATED","all literal retained43 and historical validators");
 exact(prior.providers,retained.prospectiveProviders,"all actual221 complete provider rows satisfy retained validation");
 exact(prior.providers.slice(0,214),retained.prior.providers,"entire first214 qualification rows literal");
 exact(priorAdoption.source_and_type_admissions,retained.admissions,"seven exact actual43 source/type admissions");
 exact([priorAdoption.consumed,priorAdoption.rejected_sources,priorAdoption.uninvoked,priorAdoption.unresolved_sources,priorAdoption.no_source_entry,priorAdoption.held_source_objects],[retained.consumed,retained.rejected,retained.uninvoked,retained.unresolved,retained.notEntered,retained.heldSourceObjects],"entire prior43 mixed partition literal");
 exact(ledger.excluded_source_ids,retained.ids,"all1171 prior consumed identities");
 exact(prior.binary_full_readback,{prior214:retained.prior.binary_full_readback,native43:retainedInput.documents.member_readback.pin},"exact nested prior214/native43 binary custody");
 const union=prior,inv=native.inventory;
 exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"native result no old endpoint or ref action");
  const members=new Map(),seenReadback=new Set();
  for(const row of inv.files){require(typeof row.path==="string"&&!members.has(row.path)&&pinOK(row.pin),"unique exact original member");members.set(row.path,row.pin);}
  for(const row of rb.members){require(members.has(row.path)&&!seenReadback.has(row.path),"one readback per original member");seenReadback.add(row.path);exact(row.pin,members.get(row.path),"readback expected "+row.path);exact(row.matched,true,"Root complete actual-byte match "+row.path);}
  exact(new Set(inv.files.map(r=>r.pin.git_blob)).size,inv.unique_blob_count,"exact unique current blobs");
  exact(inv.files.reduce((n,r)=>n+r.pin.bytes,0),inv.total_bytes,"exact current raw bytes");
  const member=path=>{require(members.has(path),"missing current member "+path);return members.get(path);};
  const targets=plan.targets,states=obs.source_dispositions;
  require(Array.isArray(targets)&&targets.length===B.expected_counts.new_sources&&Array.isArray(states)&&states.length===targets.length,"complete selected identities");
  exact(obs.selected_sources,targets.length,"selected source count");
  exact(obs.complete_batch,obs.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","no inferred batch completion");
  if(obs.complete_batch)require(members.has("BATCH_RECEIPT.json"),"actual complete batch member");
  else require(!members.has("BATCH_RECEIPT.json")&&members.has("CONTROLLER_FAILURE.json"),"actual incomplete output");
  const allowed=new Set(["EXPLICIT_UNINVOKED","NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE","UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY","UNKNOWN_AFTER_SOURCE_CONSUMPTION","SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_INCOMPLETE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_QUALIFICATION_INCOMPLETE","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"]);
  const consumed=[],uninvoked=[],rejected=[],unresolved=[],notEntered=[],passStates=[];
  const oldIDs=new Set(ledger.excluded_source_ids),oldModules=new Set(prior.providers.map(r=>r.module));
  for(let i=0;i<targets.length;i++){
    const t=targets[i],s=states[i],folder="source_"+i;
    exact([t.index,s.index,s.module,s.source],[i,i,t.module,t.source],"exact source disposition "+i);
    require(!oldIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"fresh selected identity "+i);
    require(allowed.has(s.status)&&typeof s.consumed==="boolean","explicit disposition "+i);
    exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i);
    if(s.consumed)consumed.push(copy(s));
    if(s.status==="EXPLICIT_UNINVOKED"){require(!s.consumed&&members.has(folder+"/UNINVOKED.json"),"explicit uninvoked evidence "+i);uninvoked.push(copy(s));}
    else if(s.status==="NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE"){require(!s.consumed&&!obs.complete_batch,"preentry absence "+i);notEntered.push(copy(s));}
    else{
      require(s.consumed,"nonempty disposition consumed "+i);
      if(s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE")passStates.push(s);
      else if(["SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"].includes(s.status))rejected.push(copy(s));
      else unresolved.push(copy(s));
    }
  }
  if(obs.complete_batch)require(unresolved.length===0&&notEntered.length===0,"complete partition cannot hide unresolved identities");
  if(obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY")require(consumed.length===0,"actual zero-entry status");
  if(consumed.length)exact(obs.restored_providers,221,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===221,"preentry restore scope");
  const candidates=obs.admitted_candidates;
  require(Array.isArray(candidates),"actual admission candidates");
  exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted");
  const admissions=[];
  for(const c of candidates){
    const t=targets[c.index],folder="source_"+c.index,tf=folder+"_public_types";
    exact([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"complete current candidate identity "+c.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"actual literal source "+c.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"actual literal driver "+c.index);
    require(pinOK(c.object)&&c.object.bytes>0,"positive actual object "+c.index);
    exact(c.object_member,{path:folder+"/"+t.module.split(".").at(-1)+".olean",pin:c.object},"exact source object member "+c.index);
    exact(member(c.object_member.path),c.object,"current original source object "+c.index);
    exact(c.type_object_member.path,tf+"/Audit.olean","exact type object path "+c.index);
    exact(member(c.type_object_member.path),c.type_object_member.pin,"current original type object "+c.index);
    require(c.type_object_member.pin.bytes>0,"positive original type object "+c.index);
    exact([c.source_receipt,c.qualified_receipt,c.type_receipt],[member(folder+"/RECEIPT.json"),member(folder+"/QUALIFIED_RECEIPT.json"),member(tf+"/RECEIPT.json")],"exact actual receipts "+c.index);
    require(Array.isArray(c.printed_axioms),"complete printed axioms "+c.index);
    exact(c.printed_axioms.map(r=>r.declaration),t.audits,"literal ordered actual audits "+c.index);
    require(c.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"standard original axioms only "+c.index);
    const evidence={
      consumed:member(folder+"/SOURCE_CONSUMED.json"),started:member(folder+"/PROCESS_STARTED.json"),
      source_receipt:c.source_receipt,qualified_receipt:c.qualified_receipt,
      source_stdout:member(folder+"/STDOUT.txt"),source_stderr:member(folder+"/STDERR.txt"),
      type_entry:member(tf+"/AUDIT_ENTRY.json"),type_receipt:c.type_receipt,
      type_stdout:member(tf+"/STDOUT.txt"),type_stderr:member(tf+"/STDERR.txt")
    };
    admissions.push({index:c.index,module:t.module,source:copy(t.source),object:copy(c.object),status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:copy(B.origin),public_types:t.public_type_audit.public_type_count,ordered_source_audits:copy(t.audits),ordered_type_audits:copy(t.public_type_audit.audits),printed_axioms:copy(c.printed_axioms),driver:copy(t.public_type_audit.source),evidence,object_member:copy(c.object_member),type_object_member:copy(c.type_object_member),scope:"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)});
  }
  exact([obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],[admissions.length,admissions.reduce((n,r)=>n+r.public_types,0),admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],"real admission totals");
  const totalProviders=221+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1171+consumed.length,"only actually consumed fresh identities added");
  for(const s of [...uninvoked,...notEntered])require(!ids.includes(s.source.git_blob),"untouched identities remain eligible");
  const selectedEvidence=targets.map(t=>{
    const folder="source_"+t.index,tf=folder+"_public_types",s=states[t.index];
    const files=inv.files.filter(r=>r.path.startsWith(folder+"/")||r.path.startsWith(tf+"/")).map(copy);
    const objectPath=folder+"/"+t.module.split(".").at(-1)+".olean";
    return{index:t.index,module:t.module,source:copy(t.source),driver:copy(t.public_type_audit.source),
      source_API:copy(t.api),source_peer:copy(t.peer),imports:copy(t.imports),original_run:copy(B.origin),
      required_public_types:t.public_type_audit.public_type_count,
      ordered_source_audits:copy(t.audits),ordered_type_audits:copy(t.public_type_audit.audits),
      disposition:copy(s),original_members:files,
      original_object:members.has(objectPath)?{path:objectPath,pin:member(objectPath),admitted:s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE"}:null};
  });
  const heldSourceStates=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT");
  const heldSourceObjects=heldSourceStates.map(s=>{
    const t=targets[s.index],folder="source_"+s.index,tf=folder+"_public_types";
    require(s.held_object&&pinOK(s.held_object)&&s.held_object.bytes>0,"positive held original source object "+s.index);
    exact(member(folder+"/"+t.module.split(".").at(-1)+".olean"),s.held_object,"whole held object exact original member "+s.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"literal held source "+s.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"literal rejected type driver "+s.index);
    const qualified=read(D["held_qualified_"+s.index],"held non-adoptable original receipt "+s.index,member(folder+"/QUALIFIED_RECEIPT.json"));
    exact([qualified.index,qualified.module,qualified.source,qualified.original.status,qualified.original.candidate_object,qualified.usable_fresh_object],[s.index,t.module,t.source,"PASS",s.held_object,false],"held original source PASS remains outside qualification "+s.index);
    require(["REJECTED","TIMEOUT"].includes(qualified.imported_type_audit.status),"held imported type audit failed "+s.index);
    exact(qualified.status,"IMPORT_TYPE_AUDIT_"+qualified.imported_type_audit.status,"explicit held qualification failure "+s.index);
    exact(qualified.imported_type_audit.source,t.public_type_audit.source,"held type receipt original driver "+s.index);
    exact([qualified.imported_type_audit.original_subject_proof_recompilations,qualified.imported_type_audit.accepted_provider_source_invocations],[0,0],"no replay in held original type audit "+s.index);
    exact(qualified.original.printed_axioms.map(r=>r.declaration),t.audits,"complete held source audit order "+s.index);
    require(qualified.original.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"held source original standard axiom evidence "+s.index);
    require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index);
    return{index:s.index,module:t.module,source:copy(t.source),object:copy(s.held_object),driver:copy(t.public_type_audit.source),required_public_types:t.public_type_audit.public_type_count,ordered_audits:copy(t.audits),source_receipt:member(folder+"/RECEIPT.json"),type_receipt:member(tf+"/RECEIPT.json"),qualified_receipt:member(folder+"/QUALIFIED_RECEIPT.json"),printed_source_axioms:copy(qualified.original.printed_axioms),original_run:copy(B.origin),disposition:copy(s),admitted:false,source_consumed:true,source_replay_authorized:false,qualification:"Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."};
  });
  const sourceRejectedOnly=rejected.filter(s=>s.status==="SOURCE_REJECTED"||s.status==="SOURCE_TIMEOUT");
  exact({admitted:admissions.length,consumed:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:admissions.reduce((n,r)=>n+r.public_types,0),ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),new_object_bytes:newBytes},B.actual_summary,"entire measured current observation partition without held-object admission");
  for(const admission of admissions)require(!union.providers.some(row=>row.module===admission.module||equal(row.source,admission.source)),"new current candidate disjoint from all221 qualified rows");
  const retainedHistories=Object.fromEntries(B.preserved_history_keys.map(key=>[key,copy(priorAdoption[key])]));
  exact([prior.providers.length+admissions.length,ledger.count+consumed.length],[totalProviders,ids.length],"derive actual221 successor and exact consumed-marker ledger");
  const prospectiveProviders=[...prior.providers,...admissions];
  exact(prospectiveProviders.slice(0,221),prior.providers,"all first221 complete rows remain literal");
  require(new Set(prospectiveProviders.map(r=>r.module)).size===prospectiveProviders.length,"no current qualified module replacement");
  exact(prospectiveProviders.reduce((n,r)=>n+r.object.bytes,0),127649712+newBytes,"derived prospective total original object bytes");
 return{schema:"P196_NATIVE45_ADOPTION_PREFLIGHT_CONTEXT_V1",status:"EXACT_ACTUAL_OBSERVATION_AND_LITERAL221_PREFIX_VALIDATED",audit,values,D,retained,plan,prior,ledger,priorAdoption,ratification43,union,obs,native,refs,rb,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories,prospectiveProviders,complete_partition:obs.complete_batch,actual_adopter_invocations:0};
}

