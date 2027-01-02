function checkCompleteSourceAPICompanions(I,H){
 const P=JSON.parse(I.packet_utf8),V=JSON.parse(I.inverse_utf8),checks=[];
 const ck=(name,value)=>checks.push({name,ok:!!value});
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 eq("whole inverse",H.textPin(I.inverse_utf8),P.whole_inverse);
 ck("two subjects",P.subjects.length===2&&V.subjects.length===2&&I.rows.length===2);
 for(let i=0;i<2;i++){
  const p=P.subjects[i],v=V.subjects[i],r=I.rows[i],a=JSON.parse(r.before_utf8),b=JSON.parse(r.after_utf8),peer=JSON.parse(r.peer_utf8),tag=p.module+": ";
  eq(tag+"old whole API",H.textPin(r.before_utf8),p.primary_API);
  eq(tag+"new whole API",H.textPin(r.after_utf8),p.API);
  eq(tag+"whole source",H.textPin(r.source_utf8),p.source);
  eq(tag+"whole retained peer",H.textPin(r.peer_utf8),p.retained_complete_peer);
  eq(tag+"complete source text",b.full_source_utf8,r.source_utf8);
  ck(tag+"old field absent",!("full_source_utf8" in a));
  const stripped=JSON.parse(JSON.stringify(b));delete stripped.full_source_utf8;
  eq(tag+"only one new field",stripped,a);
  for(const k of Object.keys(a))eq(tag+"literal prior field "+k,a[k],b[k]);
  eq(tag+"new source identity",b.source,p.source);eq(tag+"new driver identity",b.driver,p.driver);
  eq(tag+"retained peer source",peer.subject.source,p.source);eq(tag+"retained peer driver",peer.subject.driver,p.driver);
  eq(tag+"retained peer old API",peer.subject.API,p.primary_API);
  ck(tag+"retained peer closed",peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
  eq(tag+"inverse before pin",v.before.pin,p.primary_API);eq(tag+"inverse after pin",v.after.pin,p.API);
  eq(tag+"inverse complete before",v.before.full_utf8,r.before_utf8);eq(tag+"inverse complete after",v.after.full_utf8,r.after_utf8);
  eq(tag+"inverse key",v.added_key,"full_source_utf8");
  ck(tag+"unchanged code/type declaration",v.source_changed===false&&v.driver_changed===false&&v.public_types_changed===false);
  const forward={...a,full_source_utf8:r.source_utf8};
  eq(tag+"whole forward reconstruction",JSON.stringify(forward,null,2)+"\n",r.after_utf8);
  eq(tag+"whole reverse reconstruction",JSON.stringify(stripped,null,2)+"\n",r.before_utf8);
  ck(tag+"public type count",b.public_types.length===p.public_type_count);
  ck(tag+"source audit count",b.source_axiom_commands.length===p.source_audit_count);
  ck(tag+"driver audit count",b.driver_axiom_commands.length===p.driver_audit_count);
 }
 return{schema:"P196_COMPLETE_SOURCE_API_COMPANION_DISTINCT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source_executed:false,compiler_invoked:false,native_invoked:false}};
}