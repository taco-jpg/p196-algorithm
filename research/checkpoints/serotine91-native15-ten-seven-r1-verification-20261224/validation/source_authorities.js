function verifyNative15SourceBindings(H,sourceSpec,files,expectedOrder){
 const checks=[],cache=new Map();
 const P=s=>{if(cache.has(s))return cache.get(s);const b=H.utf8(s),p={bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};cache.set(s,p);return p;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(ok,name)=>{if(!ok)throw Error(name);checks.push({name,passed:true});};
 const at=(o,p)=>{for(const k of p)o=o[k];return o;};
 function imports(raw){
   let out="",i=0,depth=0,quoted=false;
   while(i<raw.length){
     if(depth){if(raw.slice(i,i+2)==="/-"){depth++;i+=2;}else if(raw.slice(i,i+2)==="-/"){depth--;i+=2;}else{out+=raw[i]==="\n"?"\n":" ";i++;}continue;}
     if(quoted){if(raw[i]==="\\"){out+="  ";i+=2;}else if(raw[i]==='"'){quoted=false;out+=" ";i++;}else{out+=raw[i]==="\n"?"\n":" ";i++;}continue;}
     if(raw.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;continue;}
     if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n"){out+=" ";i++;}continue;}
     if(raw[i]==='"'){quoted=true;out+=" ";i++;continue;}
     out+=raw[i++];
   }
   check(depth===0&&!quoted,"Source comment/string delimiters");
   return out.split("\n").flatMap(line=>{const m=line.match(/^\s*import\s+(.+?)\s*$/);return m?m[1].split(/\s+/):[];});
 }
 const counts=[1,3,3,1,1,1,1,1,1,1,1,1,1,1,1];
 check(sourceSpec.schema==="p196-r91-fifteen-source-authorities-v1","Exact source schema");
 check(sourceSpec.modules.length===15&&eq(sourceSpec.module_order,expectedOrder)&&eq(sourceSpec.endpoint_counts,counts),"Exact15/full19 inventory");
 const allReviews=new Set(),endpoints=[];
 for(const [index,item] of sourceSpec.modules.entries()){
   const row=item.canonical_row,name=row.module;
   check(name===expectedOrder[index]&&item.module===name,"Topological module identity "+name);
   const packetRaw=files[item.packet_file],source=files[item.source_file],audit=files[item.audit_file],metadataRaw=files[item.metadata_file];
   for(const [key,raw] of[["packet",packetRaw],["source",source],["audit",audit],["metadata",metadataRaw]])
      check(typeof raw==="string"&&eq(P(raw),item[key]),name+" exact "+key+" pin");
   const packet=JSON.parse(packetRaw),metadata=JSON.parse(metadataRaw);
   check(item.source_packet_body_pointers.length>0&&item.audit_packet_body_pointers.length>0,name+" actual raw body pointers");
   for(const pointer of item.source_packet_body_pointers)check(at(packet,pointer)===source,name+" exact packet source body "+JSON.stringify(pointer));
   for(const pointer of item.audit_packet_body_pointers)check(at(packet,pointer)===audit,name+" exact packet audit body "+JSON.stringify(pointer));
   for(const field of["module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order"])
      check(eq(metadata[field],row[field]),name+" exact complete metadata "+field);
   check(eq(metadata.source,item.source)&&eq(metadata.audit,item.audit)&&eq(metadata.source_packet,item.packet),name+" complete metadata pins");
   check(eq(imports(source),row.imports),name+" literal source imports");
   check(eq(imports(audit),[name]),name+" literal audit import");
   check(row.source_bytes===P(source).bytes&&row.source_sha256===P(source).sha256&&row.audit_bytes===P(audit).bytes&&row.audit_sha256===P(audit).sha256,name+" row pins");
   check(row.audit_layout==="batched"&&row.audit_query_order==="examples_then_queries",name+" exact frozen audit layout");
   check(row.endpoints.length===counts[index]&&row.type_examples.length===counts[index],name+" full endpoint/type count");
   check(audit===row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join(""),name+" byte-exact expanded full audit");
   check(audit.split("\n").filter(line=>line==="example"||line.startsWith("example ")||line.startsWith("example:")).length===counts[index],name+" literal complete examples");
   let currentSource=false,currentAudit=false;
   for(const ref of item.reviews){
     const raw=files[ref.file];check(eq(P(raw),ref.pin),name+" exact independent review "+ref.pin.git_blob);
     const review=JSON.parse(raw);
     check(at(review,ref.status_pointer)===ref.expected_status,name+" actual review verdict "+ref.pin.git_blob);
     for(const [field,value] of Object.entries(ref.identity_fields))check(review[field]===value,name+" actual review identity "+field);
     const list=at(review,ref.checks_pointer),findings=at(review,ref.findings_pointer);
     check(Array.isArray(list)&&list.length===ref.declared_check_count,name+" actual independent check count");
     check(Array.isArray(findings)&&findings.length===ref.declared_finding_count,name+" actual independent finding count");
     if(ref.checks_format.kind==="passing_check_name_strings")check(list.every(x=>typeof x==="string"&&x.length>0),name+" full passing check-name array");
     else check(ref.checks_format.kind==="result_field"&&list.every(x=>x[ref.checks_format.field]===ref.checks_format.value),name+" all actual independent checks pass");
     for(const pointer of ref.source_pin_pointers){check(at(review,pointer)===item.source.sha256,name+" genuine current-source review pin "+JSON.stringify(pointer));currentSource=true;}
     for(const pointer of ref.audit_pin_pointers){check(at(review,pointer)===item.audit.sha256,name+" genuine current full-audit review pin "+JSON.stringify(pointer));currentAudit=true;}
     allReviews.add(ref.pin.git_blob);
   }
   check(currentSource&&currentAudit,name+" full current source and audit review coverage");
   const active=item.reviews.filter(r=>r.source_pin_pointers.length).at(-1),origin=row.source_origin;
   check(origin.packet_blob===item.packet.git_blob&&origin.packet_bytes===item.packet.bytes&&origin.packet_sha256===item.packet.sha256,name+" immutable source origin");
   check(origin.source_blob===item.source.git_blob&&origin.audit_blob===item.audit.git_blob&&eq(origin.review_blobs,item.reviews.map(r=>r.pin.git_blob)),name+" full independent review chain");
   check(origin.review_blob===active.pin.git_blob&&origin.review_bytes===active.pin.bytes&&origin.review_sha256===active.pin.sha256,name+" active current source reviewer");
   check(row.original_source_commit===null&&origin.source_owner_commit===null,name+" no invented source commit");
   endpoints.push(...row.endpoints);
 }
 check(endpoints.length===new Set(endpoints).size&&endpoints.length===19&&allReviews.size===18,"Exact19 unique endpoints and18 independent records");
 check(sourceSpec.historical_review_gap.historical_307_plus_24_raw_recovered===false&&sourceSpec.historical_review_gap.current_fresh_review_blob==="00451b247b10efbb4ee48a53311369960f7c7669","Unrecovered historical307+24 kept separate from fresh368+22");
 return{schema:"p196-r91-native15-source-authority-data-check-v1",status:"PASS_EXACT_CURRENT_SOURCE_REVIEW_BINDINGS",
   check_count:checks.length,checks,modules:15,full_endpoints:19,independent_reviews:18,
   native_executions:0,host_executions:0,provider_original_acquisitions:0,ref_mutations:0,
   limitations:["Executed JavaScript data checks only; no new Lean compilation or acceptance."]};
}