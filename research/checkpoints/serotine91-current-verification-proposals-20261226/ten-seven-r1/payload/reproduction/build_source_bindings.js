function buildSourceBindings(H,normalized,newSources,sourcePackets,reviews,order){
  const P=s=>{const b=H.utf8(s);return{bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}};
  const need=(b,m)=>{if(!b)throw Error(m)};
  const obj=x=>JSON.parse(JSON.stringify(x));
  const rows=[],bindings=[],payload={};
  for(const name of order){
    const n=normalized[name],s=newSources[name],short=name.split(".").pop();
    need(n.module===name&&s.module===name,"module identity");
    const refs=n.independent_reviews.map(ref=>{
      const item=reviews[ref.pin.git_blob],r=item.object;
      need(JSON.stringify(P(item.raw))===JSON.stringify(ref.pin),"exact source review");
      let checkPath;
      if(Array.isArray(r.checks))checkPath=["checks"];
      else if(Array.isArray(r.static_checks))checkPath=["static_checks"];
      else if(Array.isArray(r.independent_static_check_report?.checks))checkPath=["independent_static_check_report","checks"];
      else throw Error("No actual check list "+ref.pin.git_blob);
      let checks=r;for(const k of checkPath)checks=checks[k];
      need(checks.length===ref.declared_check_count,"actual independent check count");
      const first=checks[0];let format;
      if(typeof first==="string"){need(checks.every(v=>typeof v==="string"&&v.length>0),"check names");format={kind:"passing_check_name_strings"};}
      else{
        const field=["pass","passed","status","result"].find(k=>Object.hasOwn(first,k));
        need(!!field,"check result field");
        const value=["pass","passed"].includes(field)?true:"PASS";
        need(checks.every(v=>v[field]===value),"all actual source checks pass");
        format={kind:"result_field",field,value};
      }
      const findingPath=["findings","mathematical_findings","symbolic_findings"].find(k=>Array.isArray(r[k]));
      need(!!findingPath&&r[findingPath].length===ref.declared_finding_count,"actual findings count");
      const identities={};for(const k of["reviewer","source_author","author"])if(typeof r[k]==="string")identities[k]=r[k];
      payload[ref.file]=item.raw;
      return {...obj(ref),checks_pointer:checkPath,checks_format:format,findings_pointer:[findingPath],identity_fields:identities};
    });
    const active=refs.filter(r=>r.source_pin_pointers.length>0).at(-1);
    need(active&&refs.some(r=>r.audit_pin_pointers.length>0),"current reviewed source and audit");
    const sourceOrigin={
      kind:"EXACT_IMMUTABLE_SOURCE_PACKET_WITH_COMPLETE_INDEPENDENT_REVIEW_CHAIN",
      packet_blob:n.source_packet.git_blob,packet_bytes:n.source_packet.bytes,packet_sha256:n.source_packet.sha256,
      review_blob:active.pin.git_blob,review_bytes:active.pin.bytes,review_sha256:active.pin.sha256,
      review_blobs:refs.map(r=>r.pin.git_blob),source_blob:n.source.git_blob,audit_blob:n.audit.git_blob,
      source_owner_commit:null
    };
    const row={
      module:name,source_sha256:n.source.sha256,source_bytes:n.source.bytes,original_source_commit:null,source_origin:sourceOrigin,
      imports:obj(n.imports),endpoints:obj(n.endpoints),audit_path:"audits/"+short+".lean.txt",
      audit_header:n.audit_header,type_examples:obj(n.type_examples),audit_layout:n.audit_layout,audit_query_order:n.audit_query_order,
      audit_bytes:n.audit.bytes,audit_sha256:n.audit.sha256
    };
    const packetFile="source-packets/"+n.source_packet.git_blob+".json";
    const metadataFile="metadata/"+short+".json";
    payload[packetFile]=sourcePackets[n.source_packet.git_blob].raw;
    payload["sources/"+short+".lean.txt"]=s.source.raw;payload[row.audit_path]=s.audit.raw;
    payload[metadataFile]=JSON.stringify({...obj(n),independent_reviews:refs},null,2)+"\n";
    need(P(payload[packetFile]).git_blob===n.source_packet.git_blob,"source packet raw");
    bindings.push({module:name,packet_file:packetFile,packet:n.source_packet,source_file:"sources/"+short+".lean.txt",source:n.source,
      audit_file:row.audit_path,audit:n.audit,metadata_file:metadataFile,metadata:P(payload[metadataFile]),source_packet_body_pointers:obj(n.source_packet_body_pointers),
      audit_packet_body_pointers:obj(n.audit_packet_body_pointers),reviews:refs,canonical_row:row});
    rows.push(row);
  }
  const spec={schema:"p196-r91-fifteen-source-authorities-v1",status:"EXACT_CURRENT_SOURCES_AND_FULL_AUDITS_WITH_INDEPENDENT_REVIEWS",
    module_order:order,endpoint_counts:rows.map(r=>r.endpoints.length),modules:bindings,
    historical_review_gap:{module:"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing",
      historical_307_plus_24_raw_recovered:false,current_fresh_review_blob:"00451b247b10efbb4ee48a53311369960f7c7669",
      current_review_replaces_missing_historical_raw_authority:true},
    new_native_executed_by_author:0,old_native_executed_by_author:0,provider_original_acquisitions:0,ref_mutations:0};
  const raw=JSON.stringify(spec,null,2)+"\n";payload["SOURCE_AUTHORITIES.json"]=raw;
  return{spec,raw,pin:P(raw),rows,source_origins:Object.fromEntries(rows.map(r=>[r.module,r.source_origin])),payload};
}