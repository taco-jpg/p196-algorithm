function buildNative39TargetPacket(d,H){
 const checks=[],req=(x,label)=>{checks.push({label,pass:!!x});if(!x)throw Error(label);},eq=(a,b,l)=>req(H.equal(a,b),l),pin=v=>H.textPin(JSON.stringify(v,null,2)+"\n");
 const prior=d.providers.data,cur=d.current.data,subjects=d.tuples.data.subjects,targets=[],rows=[];
 const imports=s=>Array.from(s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 const available=new Set(prior.providers.map(x=>x.module)),selected=new Map(subjects.map((s,i)=>[s.module,i]));
 eq(prior.providers.length,203,"Actual203 providers");eq(cur.excluded_source_ids.length,1146,"Current1146");
 for(let i=0;i<subjects.length;i++){
  const s=subjects[i],a=d["API_"+i].data,peer=d["peer_"+i].data,closure=d["closure_"+i].data;
  eq(H.textPin(a.subject.full_source_utf8),s.source,"Whole source "+i);eq(H.textPin(a.subject.full_driver_utf8),s.driver,"Whole driver "+i);
  eq(a.subject.module,s.module,"Module "+i);eq(d["API_"+i].pin,s.API,"Current API "+i);
  eq(peer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE","Closed peer "+i);eq(peer.findings,[],"Peer findings "+i);
  eq(peer.subject.source,s.source,"Peer source "+i);eq(peer.subject.driver,s.driver,"Peer driver "+i);eq(peer.subject.API,s.API,"Peer API "+i);
  req(!cur.excluded_source_ids.includes(s.source.git_blob),"Fresh source outside1146 "+i);req(!available.has(s.module),"New module "+i);
  const direct=imports(a.subject.full_source_utf8),audits=a.ordered_axiom_audits;
  req(direct.every(n=>available.has(n)||["Std","Lean","Lean.Elab.Tactic.Omega"].includes(n)),"Topological actual/same-batch direct imports "+i);
  eq(imports(a.subject.full_driver_utf8),[s.module],"Only reviewed subject imported by driver "+i);
  eq(a.public_types.length,s.public_types,"Complete public type count "+i);eq(audits,s.ordered_axiom_audits,"Full ordered audit names "+i);
  const sourceNames=Array.from(a.subject.full_source_utf8.matchAll(/^#print axioms\s+([^\s]+)/gm),m=>m[1].includes(".")?m[1]:a.subject.namespace+"."+m[1]);
  const driverNames=Array.from(a.subject.full_driver_utf8.matchAll(/^#print axioms\s+([^\s]+)/gm),m=>m[1]);
  eq(sourceNames,audits,"Exact source audit text "+i);eq(driverNames,audits,"Exact driver audit text "+i);
  for(const [kind,text]of [["source",a.subject.full_source_utf8],["driver",a.subject.full_driver_utf8]])req(!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(text),"Literal forbidden-token gate "+kind+" "+i);
  const joined=[];
  for(const n of closure.nodes){
   eq(H.textPin(n.full_source_utf8),n.source,"Whole closure source "+i+" "+n.module);
   if(n.module===s.module){eq(n.source,s.source,"Own closure source "+i);continue;}
   const old=prior.providers.find(p=>p.module===n.module);
   if(old){eq([n.source,n.object,n.imports],[old.source,old.object,old.imports],"Current203 exact parent identity "+i+" "+n.module);if(Number.isInteger(n.qualification?.provider_index))eq(prior.providers[n.qualification.provider_index],old,"Historical index preserved "+i+" "+n.module);joined.push({module:n.module,kind:"ACTUAL203_QUALIFIED",source:n.source,object:n.object,imports:n.imports,current_provider_index:prior.providers.indexOf(old),current_authority:d.providers.pin,complete_provider_scope:pin(old),retained_historical_qualification:n.qualification});}
   else{const j=selected.get(n.module);req(Number.isInteger(j)&&j<i,"Earlier selected pending parent "+i+" "+n.module);const ps=subjects[j],q=n.qualification;eq([n.source,n.imports],[ps.source,imports(d["API_"+j].data.subject.full_source_utf8)],"Pending current source/imports "+i);eq([q.source,q.driver,q.API,q.peer],[ps.source,ps.driver,ps.API,d["peer_"+j].pin],"Exact current pending source/type/API/peer "+i);joined.push({module:n.module,kind:"EARLIER_SAME_BATCH_NATIVE_PENDING",target_index:j,source:ps.source,driver:ps.driver,API:ps.API,peer:d["peer_"+j].pin,retained_top_level_source_API:n.source_API,retained_top_level_source_peer:n.source_peer,current_qualification:q});}
  }
  const t={index:i,module:s.module,relative_source:s.module.replace(/\./g,"/")+".lean",source:s.source,role:"new_guard_source",imports:direct,audits,namespace:a.subject.namespace,api:s.API,peer:d["peer_"+i].pin,public_type_audit:{module:s.module,source:s.driver,relative_source:s.module.replace(/\./g,"/")+"ImportedPublicTypes.lean",public_type_count:a.public_types.length,structure_field_count:a.counts.structure_fields,audits},evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:["subject","full_source_utf8"],api_driver_text_path:["subject","full_driver_utf8"],api_ordered_audits_path:["ordered_axiom_audits"],peer_status:"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",peer_findings_check:{path:["findings"],expected:[]},peer_identity_layout:"SUBJECT"};
  targets.push(t);rows.push({index:i,module:s.module,source:s.source,driver:s.driver,API:s.API,peer:d["peer_"+i].pin,closure:d["closure_"+i].pin,parents:joined});available.add(s.module);
 }
 const counts={copied_providers:203,copied_object_bytes:113548136,new_sources:6,source_bytes:targets.reduce((n,t)=>n+t.source.bytes,0),drivers:6,driver_bytes:targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:targets.reduce((n,t)=>n+t.audits.length,0)};
 eq([counts.source_bytes,counts.driver_bytes,counts.public_types,counts.ordered_audits],[67060,9904,11,11],"Exact fixed-six totals");
 return{schema:"P196_FINITE196_NATIVE39_TARGET_PACKET_V1",status:"SIX_EXACT_REVIEWED_FRESH_TARGETS_PREPARED_NO_EXECUTION",authority:{providers:d.providers.pin,current:d.current.pin,adoption:d.adoption.pin,ratification:d.ratification.pin},targets,counts,parent_join:rows,retained_input_tuple_map:d.tuples.pin,qualification:"ScalarCore first; exact reviewed aliases and two explicitly uninvoked children; same-batch parent order only. No held205 dependency. Current historical source/API snapshots remain literal; current qualification supplies exact pending parent API/peer bindings.",comparisons:checks.length,findings:[],checks,execution:{native:0,source:0,type:0,observer:0,adopter:0}};
}