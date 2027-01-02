function buildNative47FixedTargets(I,H){
 const draft=JSON.parse(I.draft.raw),pool=JSON.parse(I.providers.raw),current=JSON.parse(I.current.raw),checks=[];
 const require=(ok,label)=>{checks.push({label,ok:!!ok});if(!ok)throw Error(label);};
 const select=(x,p)=>p.reduce((v,k)=>v?.[k],x);
 const choose=(obj,paths,value,label)=>{const path=paths.find(p=>H.equal(select(obj,p),value));require(!!path,label);return path;};
 const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
 const audits=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1]);
 const available=new Set(pool.providers.map(p=>p.module)),excluded=new Set(current.excluded_source_ids),selected=[];
 require(pool.providers.length===229&&current.count===1183&&excluded.size===1183,"Exact current229/current1183");
 require(draft.targets.length===10,"Exact ten selected source identities");
 for(let i=0;i<10;i++){
  const d=draft.targets[i],s=I["source_"+i],v=I["driver_"+i],a=I["API_"+i],p=I["peer_"+i],api=JSON.parse(a.raw),peer=JSON.parse(p.raw);
  for(const [role,w]of [["source",s],["driver",v],["API",a],["peer",p]])require(H.equal(H.textPin(w.raw),w.pin),"Whole "+i+" "+role);
  require(s.pin.git_blob===d.source_git_blob&&v.pin.git_blob===d.driver_git_blob,"Exact draft source/driver "+i);
  const module=d.module,srcImports=imports(s.raw),sourceNames=audits(s.raw).map(n=>n.includes(".")?n:module+"."+n),driverNames=audits(v.raw);
  require(!available.has(module)&&!excluded.has(s.pin.git_blob),"Fresh unconsumed and unqualified "+i);
  require(srcImports.every(n=>available.has(n)||["Std","Lean","Lean.Elab.Tactic.Omega"].includes(n)),"Ordered qualified imports "+i);
  require(H.equal(imports(v.raw),[module]),"Driver sole own-module import "+i);
  require(H.equal(api.subject.source,s.pin)&&H.equal(api.subject.driver,v.pin)&&api.subject.module===module,"Exact whole-source API subject "+i);
  const sp=choose(api,[["full_source_utf8"],["subject","full_source_utf8"]],s.raw,"Whole source text selector "+i);
  const dp=choose(api,[["complete_public_type_driver","full_driver_utf8"],["complete_public_type_driver","full_utf8"],["subject","full_driver_utf8"]],v.raw,"Whole driver text selector "+i);
  require(H.equal(sourceNames,driverNames)&&sourceNames.length===d.public_types,"Exact resolved source/driver audit order "+i);
  const ap=choose(api,[["ordered_axiom_audits"],["ordered_source_axiom_audits"]],sourceNames,"Exact API audit selector "+i);
  require(api.public_types.length===d.public_types,"All complete public types "+i);
  require(peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&H.equal(peer.findings,[]),"Closed exact distinct peer "+i);
  require(H.equal(peer.subject.source,s.pin)&&H.equal(peer.subject.driver,v.pin)&&H.equal(peer.subject.API,a.pin),"Distinct full API/source/driver subject "+i);
  const type={module,source:v.pin,relative_source:module.replaceAll(".","/")+"ImportedPublicTypes.lean",public_type_count:d.public_types,structure_field_count:0,audits:sourceNames};
  selected.push({index:i,module,relative_source:module.replaceAll(".","/")+".lean",source:s.pin,role:"new_guard_source",imports:srcImports,audits:sourceNames,namespace:module,api:a.pin,peer:p.pin,public_type_audit:type,evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:sp,api_driver_text_path:dp,api_ordered_audits_path:ap,peer_status:peer.status,peer_findings_check:{path:["findings"],expected:[]},peer_identity_layout:"SUBJECT"});
  available.add(module);
 }
 const counts={copied_providers:229,copied_object_bytes:pool.providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:selected.length,source_bytes:selected.reduce((n,t)=>n+t.source.bytes,0),drivers:selected.length,driver_bytes:selected.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:selected.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:selected.reduce((n,t)=>n+t.audits.length,0)};
 require(H.equal(counts,{copied_providers:229,copied_object_bytes:132088400,new_sources:10,source_bytes:59115,drivers:10,driver_bytes:15167,public_types:24,ordered_audits:24}),"Exact ten-source and complete type totals");
 return {schema:"P196_NATIVE47_FIXED_TARGETS_V1",status:"EXACT_CLOSED_SOURCE_TYPE_API_TUPLES_PENDING_CURRENT_PARENT_QUALIFICATION_AND_NATIVE",draft:I.draft.pin,actual_authority:{providers:I.providers.pin,current:I.current.pin},build_order:selected,counts,checks,comparisons:checks.length,findings:[],actual_invocations:0};
}
