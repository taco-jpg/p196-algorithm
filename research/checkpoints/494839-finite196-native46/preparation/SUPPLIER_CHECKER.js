function checkCurrent225SupplierInventory(I,H) {
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const obj=w=>JSON.parse(w.raw),at=(v,p)=>p.reduce((a,k)=>a[k],v),pin=w=>w.pin;
 const R=I.subjects,A=obj(I.authority_documents.providers),Old=obj(I.previous_authority_documents.providers);
 const authority=Object.fromEntries(Object.entries(I.authority_documents).map(([k,w])=>[k,w.pin]));
 const C=obj(I.authority_documents.current),Ad=obj(I.authority_documents.adoption),Rat=obj(I.authority_documents.ratification);
 const S=obj(I.selectors),P=obj(I.parent_interfaces),PP=obj(I.parent_interface_peer),U=obj(I.uninvoked),O=obj(I.observation);
 const wrappers=[...Object.entries(I.authority_documents),...Object.entries(I.previous_authority_documents).map(([k,w])=>["previous_"+k,w]),
 ["selectors",I.selectors],["parent_interfaces",I.parent_interfaces],["parent_interface_peer",I.parent_interface_peer],
 ["uninvoked",I.uninvoked],["observation",I.observation],["observation_receipt",I.observation_receipt],["prior_manifest",I.prior_manifest]];
 for(const [name,w]of wrappers)eq("whole input "+name,H.textPin(w.raw),w.pin);
 ck("actual225 count",A.providers.length===225);ck("historical221 count",Old.providers.length===221);
 for(let i=0;i<221;i++)eq("literal retained provider "+i,A.providers[i],Old.providers[i]);
 eq("actual authority adoption",A.adoption,authority.adoption);eq("actual authority current",A.current1177,authority.current);
 eq("ratified providers",Rat.providers,authority.providers);eq("ratified current",Rat.current,authority.current);
 eq("ratified adoption",Rat.adoption,authority.adoption);eq("ratification findings through exact count",Rat.counts.providers,225);
 ck("current1177",C.count===1177&&C.excluded_source_ids.length===1177);
 ck("four source/full-type admissions",Ad.source_and_type_admissions.length===4&&Ad.provider_count_after_admission===225);
 eq("first221 adopted literally",A.providers.slice(0,221),Old.providers);
 eq("four admitted provider rows",A.providers.slice(221),Ad.source_and_type_admissions);
 ck("nine exact subjects",R.length===9&&S.build_order.length===9);
 eq("target selector actual225 authority",S.authority,authority);
 eq("parent peer exact packet",PP.subject.packet,I.parent_interfaces.pin);
 ck("parent interface distinct closed",PP.status==="CLOSED_BOUNDED_METADATA_REVIEW_PENDING_NATIVE"&&PP.findings.length===0);
 ck("two repairs and all44 headers",P.repair_interfaces.length===2&&P.repair_interfaces.reduce((n,r)=>n+r.rows.length,0)===44);
 ck("17 used bodies literal",P.consumer_contract_bindings.length===17&&P.consumer_contract_bindings.every(r=>r.whole_declaration_literal&&r.full_source_header_literal));
 const subjects=[],allQualified=new Set(),allPending=new Set();
 for(let i=0;i<R.length;i++) {
  const row=R[i],b=I.subject_documents[i],cw=b.closure,cl=obj(cw),api=obj(b.API),peer=obj(b.peer),sel=S.build_order[i],qualified=[],pending=[];
  for(const key of ["source","driver","API","closure","peer"]) {
   eq(i+" whole "+key,H.textPin(b[key].raw),b[key].pin);eq(i+" tuple "+key,b[key].pin,row[key]);
  }
  eq(i+" selection source",sel.source,row.source);eq(i+" selection driver",sel.public_type_audit.source,row.driver);
  eq(i+" selection API",sel.api,row.API);eq(i+" selection peer",sel.peer,row.peer);
  eq(i+" API whole source field",at(api,sel.api_source_text_path),b.source.raw);
  eq(i+" API whole driver field",at(api,sel.api_driver_text_path),b.driver.raw);
  eq(i+" API ordered audits",at(api,sel.api_ordered_audits_path),row.ordered_axiom_audits);
  for(const key of ["source","driver","API"])eq(i+" closed peer exact "+key,peer.subject[key],row[key]);
  eq(i+" closed peer status",peer.status,row.peer_status);eq(i+" closed peer findings",peer.findings,[]);
  ck(i+" closed pending-native review",peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
  const sourceAudits=[...b.source.raw.matchAll(/^\s*#print\s+axioms\s+(\S+)/gm)].map(m=>m[1]);
  const driverAudits=[...b.driver.raw.matchAll(/^\s*#print\s+axioms\s+(\S+)/gm)].map(m=>m[1]);
  const normalizedAudits=sourceAudits.map(x=>x.includes(".")?x:sel.namespace+"."+x);
  eq(i+" exact source audit namespace projection",normalizedAudits,row.ordered_axiom_audits);
  eq(i+" exact imported driver audits",driverAudits,row.ordered_axiom_audits);
  ck(i+" ordered audit/type count",row.full_public_type_count===row.ordered_axiom_audits.length&&row.full_public_type_count===sel.public_type_audit.public_type_count);
  ck(i+" fresh module not admitted",!A.providers.some(p=>p.module===row.module));
  ck(i+" source unconsumed",!C.excluded_source_ids.includes(row.source.git_blob));
  const sourceImports=[...b.source.raw.matchAll(/^\s*import\s+(\S+)/gm)].map(m=>m[1]);
  eq(i+" direct import names",sourceImports,sel.imports);
  let ownCount=0;
  for(let j=0;j<cl.nodes.length;j++) {
   const n=cl.nodes[j];eq(i+" historical full node source "+j,H.textPin(n.full_source_utf8),n.source);
   if(n.module===row.module){ownCount++;eq(i+" exact own source",n.source,row.source);continue;}
   const pi=A.providers.findIndex(p=>p.module===n.module);
   if(pi>=0) {
    const p=A.providers[pi];eq(i+" qualified source "+n.module,n.source,p.source);
    ck(i+" exact qualified object "+n.module,typeof p.object?.git_blob==="string"&&p.object.bytes>0&&typeof p.object.sha256==="string");
    qualified.push({module:n.module,source:p.source,object:p.object,qualification:{authority:authority.providers,path:["providers",pi],provider_index:pi,status:"QUALIFIED_ACTUAL225"},record:p,historical_closure_node_index:j,historical_node_status:n.status});
    allQualified.add(n.module);
   } else {
    const si=R.findIndex(r=>r.module===n.module);ck(i+" pending earlier selected "+n.module,si>=0&&si<i);
    if(si<0)continue;
    const s=R[si],changed=!H.equal(n.source,s.source),repair=P.repair_interfaces.find(r=>r.module===n.module);
    if(changed) {
     ck(i+" pending measured repair exact "+n.module,!!repair&&H.equal(repair.before,n.source)&&H.equal(repair.after,s.source));
     ck(i+" repaired headers and definitions literal "+n.module,repair.all_headers_literal&&repair.non_theorem_definitions_literal);
    } else eq(i+" pending literal source "+n.module,n.source,s.source);
    pending.push({module:s.module,source:s.source,driver:s.driver,API:s.API,primary_API:s.API,peer:s.peer,peer_status:s.peer_status,closure:s.closure,selected_index:si,status:"REVIEWED_PENDING_NATIVE_SAME_SELECTION",historical_closure_node_index:j,historical_node_qualification:n.qualification??null,historical_source:n.source,current_source_resolution:changed?{kind:"MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED",source_inverse:repair.source_inverse,interface_packet:I.parent_interfaces.pin,distinct_interface_peer:I.parent_interface_peer.pin}:null});
    allPending.add(n.module);
   }
  }
  ck(i+" exactly one own node",ownCount===1);
  ck(i+" complete closure coverage",qualified.length+pending.length+ownCount===cl.nodes.length);
  for(const imp of sourceImports.filter(x=>x!=="Std"))ck(i+" direct import resolved "+imp,qualified.some(p=>p.module===imp)||pending.some(p=>p.module===imp));
  subjects.push({index:i,module:row.module,source:row.source,driver:row.driver,API:row.API,primary_API:row.API,closure:row.closure,peer:row.peer,peer_status:row.peer_status,authority,qualified,pending,own_status:"SOURCE_ONLY_UNCOMPILED",counts:{qualified:qualified.length,pending:pending.length,own:ownCount,total:cl.nodes.length},primary_API_and_closure_unchanged:true,full_public_type_count:row.full_public_type_count,ordered_axiom_audits:row.ordered_axiom_audits,source_audit_projection:{raw:sourceAudits,namespace:sel.namespace,qualified:normalizedAudits}});
 }
 const urows=[];
 for(let j=0;j<U.subjects.length;j++){
  const u=U.subjects[j],si=R.findIndex(r=>r.module===u.module),row=R[si],w=I.uninvoked_members[j],member=obj(w);
  ck("uninvoked selected "+u.native45_index,si>=0);
  for(const k of ["source","driver","API","peer"])eq("uninvoked retained "+u.native45_index+" "+k,row[k],u[k]);
  eq("whole uninvoked member "+j,H.textPin(w.raw),u.explicit_uninvoked);
  eq("uninvoked exact source "+j,member.source,row.source);
  ck("uninvoked zero compilation "+j,member.status==="EXPLICIT_UNINVOKED"&&member.compiler_invocations===0);
  eq("observed disposition "+j,O.source_dispositions.find(d=>d.index===u.native45_index),u.actual_disposition);
  ck("observed unconsumed "+j,u.actual_disposition.status==="EXPLICIT_UNINVOKED"&&u.actual_disposition.consumed===false);
  urows.push({...u,selected_index:si});
 }
 ck("all four uninvoked retained",urows.length===4);
 const totals={subjects:R.length,source_bytes:R.reduce((n,r)=>n+r.source.bytes,0),driver_bytes:R.reduce((n,r)=>n+r.driver.bytes,0),public_types:R.reduce((n,r)=>n+r.full_public_type_count,0),ordered_audits:R.reduce((n,r)=>n+r.ordered_axiom_audits.length,0),qualified_references:subjects.reduce((n,r)=>n+r.qualified.length,0),reviewed_pending_references:subjects.reduce((n,r)=>n+r.pending.length,0),unique_qualified_modules:allQualified.size,own:R.length,actual_provider_count:225,retained_provider_prefix:221};
 eq("exact source bytes",totals.source_bytes,86704);eq("exact driver bytes",totals.driver_bytes,17299);
 eq("exact full types",totals.public_types,29);eq("exact audits",totals.ordered_audits,29);
 const result={schema:"P196_ACTUAL225_NINE_SUBJECT_SUPPLIER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),counts:totals,actual_invocations:0};
 return {result,subjects,uninvoked:urows};
}
