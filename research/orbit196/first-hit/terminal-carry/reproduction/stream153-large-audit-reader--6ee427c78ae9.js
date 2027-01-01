async function streamBatch(path,count){
 const key="Native153Stream:"+path, target=load("Native153Configuration").targets.find(t=>path===t.key+"/imported-audit.log");if(!target)throw Error("unconfigured imported audit path");
 const H=eval("("+load("RootHFunction")+")"),getContent=eval("("+load("getContentFunction")+")"),fetchExact=eval("("+load("rootFetchRawUnverifiedFunction")+")"),F=eval("("+load("RootStreamingIdentityFunction")+")")(),D=eval("("+load("RootJSONDataChunkDecoderFunction")+")")(),S=eval("("+load("RootStreamingAuditScannerFunction")+")")(),cat=load("Native153ArtifactRecoveryReceipt").catalog.find(x=>x.row.path===path),same=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 let st=load(key+"StreamState");if(!st){const names=target.ordered_public_endpoints;st={next:0,wire:F.initial(cat.row.record.bytes),raw:F.initial(cat.row.raw.bytes),decoder:D.initial(),scan:S.initial(names),verified_parts:[],header:null};}
 if(st.complete)return{complete:true,pin:cat.row.raw};
 const stop=Math.min(st.next+count,cat.record_parts.length);
 for(;st.next<stop;st.next++){
  const i=st.next,p=cat.record_parts[i];if(p.start!==st.wire.seen||p.end_exclusive-p.start!==p.pin.bytes)throw Error("Noncontiguous exact record part");
  let part=i===0?load(key+"FirstPart"):i===cat.record_parts.length-1?load(key+"LastPart"):null;if(typeof part!=="string")part=await fetchExact(p.pin);else if(!same(H(part),p.pin))throw Error("cached exact record part");
  F.update(st.wire,part);let payload=part;
  if(i===0){const at=payload.indexOf('"data":"');if(at<0)throw Error("missing exact data field");const header=JSON.parse(payload.slice(0,at)+'"data":""}');if(header.path!==cat.row.path||header.encoding!=="utf-8"||!same(header.raw,cat.row.raw)||Object.keys(header).sort().join(",")!=="data,encoding,path,raw")throw Error("original record header");st.header=header;payload=payload.slice(at+8);}
  const final=i===cat.record_parts.length-1;if(final){if(!payload.endsWith('"}\n'))throw Error("original wire suffix");payload=payload.slice(0,-3);}
  const decoded=D.feed(st.decoder,payload,final);F.update(st.raw,decoded);S.feed(st.scan,decoded);st.verified_parts.push(p);store(key+"StreamState",{...st,next:i+1});
 }
 if(st.next===cat.record_parts.length){
  const wire=F.finish(st.wire),raw=F.finish(st.raw);if(!same(wire,cat.row.record)||!same(raw,cat.row.raw))throw Error("full original streamed identity");const scan=S.finish(st.scan),compact=scan.compact_whitespace_only;delete scan.compact_whitespace_only;store(key+"CompactBody",compact);store(key+"CompactPins",H(compact));
  const summary={schema:"p196.original153.complete-streamed-imported-audit.v1",complete_verified:true,record:wire,raw,parts:st.verified_parts,header:st.header,scan,compact_whitespace_only:load(key+"CompactPins"),functions:{hash:H(load("RootStreamingIdentityFunction")),decoder:H(load("RootJSONDataChunkDecoderFunction")),scanner:H(load("RootStreamingAuditScannerFunction")),reader:H(load("RootStream153LargeAuditFunction"))},native_invocations:0,qualification:"Every original record byte and decoded UTF-8 audit byte was processed in order with bounded memory; both whole identities match the immutable original exporter. Compact text changes whitespace only for review and is never substituted for the original log identity."};
  store(key+"StreamSummary",summary);st.complete=true;st.scan.compact_parts=[];store(key+"StreamState",st);
  const rr={row:cat.row,record:{...st.header,data:undefined,data_omitted_after_complete_stream_verification:true},body:null,pin:cat.row.record,retrieval:"PRESERVED_ORIGINAL_ARTIFACT_RECORD_PARTS_FULL_WIRE_AND_RAW_HASH_VERIFIED",transport_pin:null,streamed_audit:summary};const all=load("Native153RecoveredRecords")||[];const at=all.findIndex(x=>x.row.path===cat.row.path);if(at>=0)all[at]=rr;else all.push(rr);store("Native153RecoveredRecords",all);return{complete:true,raw,wire,compact:load(key+"CompactPins"),scan};
 }
 store(key+"StreamState",st);return{complete:false,next:st.next,total:cat.record_parts.length,wire_bytes:st.wire.seen,raw_bytes:st.raw.seen,compact_chars:st.scan.compact_parts.reduce((n,s)=>n+s.length,0)};
}