function reviewNative49SelectionBase(I,H){
 const checks=[],findings=[],c=(v,t,n)=>{checks.push({topic:t,check:n,pass:!!v});if(!v)findings.push({topic:t,check:n});};
 const doc=(w,n)=>{c(H.equal(H.textPin(w.raw),w.pin),"whole-identity",n);return JSON.parse(w.raw);};
 const T=doc(I.tuples,"complete fixed18 tuple"),S=doc(I.selectors,"fixed18 generic selectors"),P=doc(I.providers,"actual236 providers"),C=doc(I.current,"actual1194 ledger"),A=doc(I.adoption,"separate recovered adoption"),R=doc(I.ratification,"Root236 ratification");
 c(T.rows.length===18&&S.build_order.length===18,"fixed-order","exact eighteen rows");
 c(H.equal(T.counts,{subjects:18,source_bytes:168697,driver_bytes:28157,public_types:64,ordered_audits:58}),"fixed-order","exact tuple totals");
 c(H.equal(S.counts,{copied_providers:236,copied_object_bytes:135957416,new_sources:18,source_bytes:168697,drivers:18,driver_bytes:28157,public_types:64,ordered_audits:58}),"fixed-order","exact intake totals");
 for(const [k,w] of Object.entries({providers:I.providers,current:I.current,adoption:I.adoption,ratification:I.ratification})){c(H.equal(T.authority[k],w.pin),"authority","tuple "+k);c(H.equal(S.authority[k],w.pin),"authority","selector "+k);}
 c(H.equal(S.complete_tuple,I.tuples.pin),"whole-identity","selector whole tuple pin");
 c(P.providers.length===236&&P.counts.total_object_bytes===135957416,"authority","actual provider dimensions");
 c(C.count===1194&&C.excluded_source_ids.length===1194,"authority","actual consumed source dimensions");
 c(new Set(P.providers.map(p=>p.module)).size===236,"authority","unique qualified modules");
 c(new Set(C.excluded_source_ids).size===1194,"authority","unique consumed source IDs");
 c(R.status==="ROOT_RATIFIED_NATIVE48_THREE_SOURCE_AND_TYPE_ADMISSIONS_BY_SEPARATE_RECONCILIATION","authority","actual recovery ratification status");
 for(const [k,w] of Object.entries({providers:I.providers,current:I.current,adoption:I.adoption}))c(H.equal(R[k],w.pin),"authority","ratified "+k);
 c(T.retained_original_unknown.status==="UNKNOWN"&&T.retained_original_unknown.result===null&&T.retained_original_unknown.replay_authorized===false,"unknown-provenance","original entry remains unknown and unreplayable");
 c(T.retained_original_unknown.entry.git_blob==="0ce67110a815a89857682dbea5144b1ef8c2c1f1"&&T.retained_original_unknown.record.git_blob==="5b7f912666a37357e8507c2630ecc7712d8fd162","unknown-provenance","exact original unknown pins");
 c(H.equal(T.retained_original_unknown.entry,R.original_adopter_entry)&&H.equal(T.retained_original_unknown.record,R.original_adopter_incident),"unknown-provenance","Root preserves original unknown pins");
 c(R.original_adopter_outcome==="UNKNOWN"&&R.original_adopter_result===null&&R.original_adopter_replay_authorized===false,"unknown-provenance","Root makes no original success claim");
 c(H.equal(T.separate_actual_recovery.entry,R.actual_reconciliation_entry)&&H.equal(T.separate_actual_recovery.result,R.actual_reconciliation_result)&&H.equal(T.separate_actual_recovery.receipt,R.actual_reconciliation_receipt),"unknown-provenance","separate successful recovery provenance");
 c(T.actual_source_execution===0&&T.control_execution===0&&T.ref_mutations===0,"scope","selection preparation has zero executions");
 c(T.missing_full_peers.length===0&&T.findings.length===0,"peers","author lists no missing peers or findings");
 c(T.rows.reduce((n,r)=>n+r.source.bytes,0)===168697&&T.rows.reduce((n,r)=>n+r.driver.bytes,0)===28157,"fixed-order","literal source and driver byte sums");
 c(T.rows.reduce((n,r)=>n+r.public_type_count,0)===64&&T.rows.reduce((n,r)=>n+r.ordered_audit_count,0)===58,"types-audits","complete types and audits stay distinct");
 c(new Set(T.rows.map(r=>r.module)).size===18&&new Set(T.rows.map(r=>r.source.git_blob)).size===18,"fixed-order","unique selected modules and source identities");
 c(H.equal(T.rows.map(r=>r.index),Array.from({length:18},(_,i)=>i)),"fixed-order","exact order indices");
 const support=T.rows.filter(r=>r.public_type_count!==r.ordered_audit_count).map(r=>({index:r.index,types:r.public_type_count,audits:r.ordered_audit_count}));
 c(H.equal(support,[{index:3,types:3,audits:1},{index:11,types:6,audits:2}]),"types-audits","six support types remain explicit");
 c(T.rows.every(r=>!P.providers.some(p=>p.module===r.module)),"authority","no admitted module selected for replay");
 c(T.rows.every(r=>!C.excluded_source_ids.includes(r.source.git_blob)),"freshness","all eighteen current source IDs unconsumed");
 c(H.equal(T.rows.slice(0,6).map(r=>r.prior_native48_index),[1,2,5,6,7,8]),"freshness","exact six remaining native48 subjects");
 for(const row of T.rows.slice(0,6)){
  const actual=[...C.entered_native48,...C.native48_uninvoked].find(x=>x.index===row.prior_native48_index);
  c(actual&&actual.module===row.module&&actual.status===row.original_disposition.status,"freshness","actual disposition "+row.index);
  c(actual&&H.equal(actual.source,row.original_disposition.source),"freshness","exact prior source "+row.index);
  if(row.original_disposition.status==="SOURCE_REJECTED"){
   c(actual.consumed===true&&C.excluded_source_ids.includes(actual.source.git_blob)&&row.source.git_blob!==actual.source.git_blob,"freshness","fresh measured repair "+row.index);
  }else{
   c(actual.consumed===false&&H.equal(actual.source,row.source),"freshness","literal uninvoked source "+row.index);
   c(row.explicit_uninvoked?.record.compiler_invocations===0&&row.explicit_uninvoked.record.status==="EXPLICIT_UNINVOKED","freshness","zero prior compiler invocation "+row.index);
  }
 }
 return {schema:"P196_NATIVE49_FIXED_SELECTION_BASE_REVIEW_V1",comparisons:checks.length,checks,findings,actual_subject_calls:0};
}
function reviewNative49SelectedSubject(I,H){
 const checks=[],findings=[],c=(v,t,n)=>{checks.push({topic:t,check:n,pass:!!v});if(!v)findings.push({topic:t,check:n});};
 const row=I.row,s=I.source.raw,d=I.driver.raw,p=JSON.parse(I.peer.raw),a=JSON.parse(I.API.raw),sel=I.selector;
 for(const [k,w] of Object.entries({source:I.source,driver:I.driver,peer:I.peer,API:I.API})){c(H.equal(H.textPin(w.raw),w.pin),"whole-identity","whole "+k);c(H.equal(row[k],w.pin),"whole-identity","tuple "+k);}
 const at=(o,path)=>path.reduce((v,k)=>v==null?undefined:v[k],o);
 c(sel.index===row.index&&sel.module===row.module&&sel.namespace===row.module,"fixed-order","selector module and index");
 c(H.equal(sel.source,row.source)&&H.equal(sel.api,row.API)&&H.equal(sel.peer,row.peer),"whole-identity","selector source API peer");
 c(H.equal(sel.public_type_audit.source,row.driver)&&sel.public_type_audit.module===row.module,"whole-identity","selector complete driver");
 c(sel.relative_source===row.module.replaceAll(".","/")+".lean","paths","source relative path");
 c(sel.public_type_audit.relative_source===row.module.replaceAll(".","/")+"ImportedPublicTypes.lean","paths","driver relative path");
 c(sel.public_type_audit.public_type_count===row.public_type_count&&sel.public_type_audit.structure_field_count===0,"types-audits","complete imported type count");
 c(at(a,sel.api_source_text_path)===s,"paths","exact current complete source API selector");
 c(at(a,sel.api_driver_text_path)===d,"paths","exact current complete driver API selector");
 c(H.equal(at(a,sel.api_ordered_audits_path),row.audits),"types-audits","exact complete audit API selector");
 const imports=[...s.matchAll(/^import\s+([^\r\n]+)/gm)].map(m=>m[1].trim());
 c(H.equal(imports,row.imports)&&H.equal(sel.imports,row.imports),"dependency-order","literal source imports");
 c([...s.matchAll(/^namespace\s+(\S+)/gm)].some(m=>m[1]===row.module),"paths","actual source namespace");
 c(H.equal([...d.matchAll(/^import\s+([^\r\n]+)/gm)].map(m=>m[1].trim()),[row.module]),"types-audits","driver imports selected module only");
 const rawAudits=[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1]);
 const sourceAudits=rawAudits.map(x=>x.startsWith(row.module+".")?x:row.module+"."+x);
 const driverAudits=[...d.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1]);
 c(H.equal(rawAudits,row.source_audit_arguments)&&H.equal(rawAudits,I.raw_source_audit.arguments),"types-audits","literal source audit arguments");
 c(H.equal(sourceAudits,row.audits)&&H.equal(driverAudits,row.audits),"types-audits","fully qualified ordered source and driver audits");
 c(H.equal(sel.audits,row.audits)&&H.equal(sel.public_type_audit.audits,row.audits),"types-audits","both generic audit selectors");
 c(driverAudits.length===row.ordered_audit_count&&new Set(driverAudits).size===driverAudits.length,"types-audits","audit count and uniqueness");
 c((d.match(/^example\b/gm)||[]).length+(d.match(/^#check\b/gm)||[]).length===row.public_type_count,"types-audits","literal full driver type sites");
 c(p.status===row.peer_status&&sel.peer_status===row.peer_status,"peers","literal target-specific peer status");
 c(H.equal(p.findings,[])&&H.equal(sel.peer_findings_check,{path:["findings"],expected:[]}),"peers","literal empty peer findings");
 c(row.peer_identity_layout==="SUBJECT"&&sel.peer_identity_layout==="SUBJECT","peers","exact subject identity layout");
 for(const k of ["source","driver","API"])c(H.equal(p.subject?.[k],row[k]),"peers","peer exact "+k);
 if(p.subject?.module!==undefined)c(p.subject.module===row.module,"peers","peer module");
 else c(row.index===1&&typeof row.peer_module_binding==="string"&&s.includes("namespace "+row.module),"peers","retained InfiniteCalendar peer omits module with explicit binding");
 for(const m of imports){
  const provider=I.providers.find(x=>x.module===m),selected=I.selected_modules.indexOf(m);
  if(m==="Std")c(!provider&&selected===-1,"dependency-order","Std runtime import");
  else c(!!provider || (selected>=0&&selected<row.index),"dependency-order","qualified or earlier selected import "+m);
 }
 c(I.providers.every(x=>x.module!==row.module),"freshness","selected module not already qualified");
 c(!I.excluded_source_ids.includes(row.source.git_blob),"freshness","selected source ID not consumed");
 return {schema:"P196_NATIVE49_SELECTED_SUBJECT_REVIEW_V1",index:row.index,module:row.module,subject:{source:row.source,driver:row.driver,API:row.API,peer:row.peer},comparisons:checks.length,checks,findings,actual_subject_calls:0};
}
