"use strict";
// Fixed docs32 DATA transformer. No I/O, process, repository or authority access.
const H = (() => {
function utf8(s){const out=new Uint8Array(s.length*3);let p=0;for(const c of s){let n=c.codePointAt(0);if(n<128)out[p++]=n;else if(n<2048){out[p++]=192|(n>>6);out[p++]=128|(n&63);}else if(n<65536){out[p++]=224|(n>>12);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}else{out[p++]=240|(n>>18);out[p++]=128|((n>>12)&63);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}}return out.slice(0,p);}
function padded(s){const bits=s.length*8,a=new Uint8Array(Math.ceil((s.length+9)/64)*64);a.set(s);a[s.length]=128;const hi=Math.floor(bits/4294967296),lo=bits>>>0;for(let i=0;i<4;i++){a[a.length-8+i]=(hi>>>((3-i)*8))&255;a[a.length-4+i]=(lo>>>((3-i)*8))&255;}return a;}
function hex(x){return (x>>>0).toString(16).padStart(8,'0');}
function sha256(s){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(s);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<64;j++){let x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}let [aa,b,c,d,e,f,g,h]=H;for(let j=0;j<64;j++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[j]+w[j])|0,t2=((rr(aa,2)^rr(aa,13)^rr(aa,22))+((aa&b)^(aa&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=aa;aa=(t1+t2)|0;}const z=[aa,b,c,d,e,f,g,h];for(let j=0;j<8;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function sha1(s){const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],a=padded(s),rl=(x,n)=>(x<<n)|(x>>>(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<80;j++)w[j]=rl(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let [aa,b,c,d,e]=H;for(let j=0;j<80;j++){const f=j<20?((b&c)|(~b&d)):j<40?(b^c^d):j<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rl(aa,5)+f+e+k+w[j])|0;e=d;d=c;c=rl(b,30);b=aa;aa=t;}const z=[aa,b,c,d,e];for(let j=0;j<5;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function identity(s){const n=s.length,h=utf8('blob '+n+'\0'),full=new Uint8Array(h.length+n);full.set(h);full.set(s,h.length);return {bytes:n,sha256:sha256(s),git_blob:sha1(full)};}
function pin(s){return identity(utf8(s));}
return {utf8,sha256,sha1,identity,pin};
})();
const FIXED = {
  "docs": {
    "bytes": 964714,
    "sha256": "3a0fcd6919a5713a4652d8671ccb73e61efc404e9bc182d594b1b31901fc789c",
    "git_blob": "a1afcfb60f7c62edda2c54f20f2b457104fe3038"
  },
  "normalized": {
    "bytes": 81680,
    "sha256": "aa3c36ad3826dc84f7450e03271866a386e10d9939dde0d6797d17dba285cf1d",
    "git_blob": "687adc937576f48a72866bfb631e1f3f15a74307"
  },
  "contract": {
    "bytes": 11594,
    "sha256": "f40f7e0de567d4731c10af9699d9da120af4a7bfa8166ae09a3632e7f2ec3a0a",
    "git_blob": "3ca05111583315310b419a8baea78c8f2512f8d1"
  },
  "partition": {
    "bytes": 10622,
    "sha256": "558e9946fb1bed557b04ceccde00ce70802ac5673b00fa9797e258b0cca56a88",
    "git_blob": "5c4ac57e431b5392b3fd1f8dcd48c87b91b26615"
  }
};
const FIELDS = [
  "full_execution",
  "full_artifact_identity",
  "full_original_report_identity",
  "full_literal_audit_acceptance",
  "full_independent_acceptance",
  "incoming_full_type_audit_identity",
  "twelve_full_type_audit_identity",
  "fourteen_full_type_audit_identity",
  "one_low_full_type_audit_identity",
  "full22_full_type_audit_identity",
  "native_packaging_execution",
  "native_output_export_receipt",
  "composition_validation_identity",
  "current_native_identity_acceptance"
];
for (const identity of Object.values(FIXED)) Object.freeze(identity);
Object.freeze(FIXED);
Object.freeze(FIELDS);

const MIB = 1048576, MAX_DOCS = 3193554, ENVELOPE = 13583662, LIMIT = 16*MIB;
const INPUT_SCHEMA = "p196.docs32.fourteen-value-input.v2";
function need(ok, message) { if (!ok) throw new Error(message); }
function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
function pinEqual(a,b) { return a && b && a.bytes===b.bytes && a.sha256===b.sha256 && a.git_blob===b.git_blob; }
function encode(v) { return JSON.stringify(v,null,2)+"\n"; }
function copy(v) { return JSON.parse(JSON.stringify(v)); }
function exactKeys(v,names,message) {
  need(v && typeof v==="object" && !Array.isArray(v),message);
  need(Object.keys(v).length===names.length && names.every(k=>Object.hasOwn(v,k)),message);
}
function boundedString(raw,max,label) {
  need(typeof raw==="string" && raw.length<=max,label+": bounded string required");
  const p=H.pin(raw); need(p.bytes<=max,label+": UTF-8 byte bound exceeded"); return p;
}
function fixedJSON(raw,name) {
  const p=boundedString(raw,FIXED[name].bytes,name);
  need(pinEqual(p,FIXED[name]),name+": complete fixed input differs");
  const v=JSON.parse(raw); need(encode(v)===raw,name+": original serialization differs"); return v;
}
function finiteJSON(v,depth,state) {
  need(depth<=32 && ++state.nodes<=50000,"Value JSON depth/node bound exceeded");
  if (v===null || typeof v==="string" || typeof v==="boolean") return;
  if (typeof v==="number") { need(Number.isFinite(v),"Nonfinite value"); return; }
  need(typeof v==="object","JSON value required");
  if (Array.isArray(v)) for (const x of v) finiteJSON(x,depth+1,state);
  else {
    need(Object.getPrototypeOf(v)===Object.prototype,"Plain JSON object required");
    for (const k of Object.keys(v)) finiteJSON(v[k],depth+1,state);
  }
}
function readValues(raw) {
  boundedString(raw,MIB,"values"); const v=JSON.parse(raw); finiteJSON(v,0,{nodes:0});
  exactKeys(v,["schema","values"],"Exact fourteen-value input envelope required");
  need(v.schema===INPUT_SCHEMA,"Wrong value-input schema");
  exactKeys(v.values,FIELDS,"Exactly fourteen named values required");
  need(encode(v)===raw,"Canonical JSON input required; duplicates or lossy values are rejected");
  for (const f of FIELDS) need(v.values[f]!==null && typeof v.values[f]==="object" &&
    Object.keys(v.values[f]).length>0,"Each field requires a nonempty original object or descriptor: "+f);
  return v;
}
function decode(bytes) {
  let out="";
  for(let i=0;i<bytes.length;) {
    const c=bytes[i++]; let n;
    if(c<128)n=c;
    else if(c<224)n=((c&31)<<6)|(bytes[i++]&63);
    else if(c<240)n=((c&15)<<12)|((bytes[i++]&63)<<6)|(bytes[i++]&63);
    else n=((c&7)<<18)|((bytes[i++]&63)<<12)|((bytes[i++]&63)<<6)|(bytes[i++]&63);
    out+=String.fromCodePoint(n);
  }
  return out;
}
function splice(raw,spans) {
  const source=H.utf8(raw),pieces=[]; let cursor=0,total=0;
  for(const s of spans) {
    need(Number.isSafeInteger(s.offset) && s.offset>=cursor,"Ordered nonoverlapping byte spans required");
    const old=H.utf8(s.before),replacement=H.utf8(s.after);
    need(s.offset+old.length<=source.length &&
      decode(source.subarray(s.offset,s.offset+old.length))===s.before,"Complete UTF-8 span preimage differs");
    const unchanged=source.subarray(cursor,s.offset); pieces.push(unchanged,replacement);
    total+=unchanged.length+replacement.length; cursor=s.offset+old.length;
  }
  pieces.push(source.subarray(cursor)); total+=source.length-cursor;
  need(total<=4*MIB,"Small DATA transformation output bound exceeded");
  const result=new Uint8Array(total); let at=0;
  for(const p of pieces){result.set(p,at);at+=p.length;} return decode(result);
}
function inverse(spans) {
  let d=0;return spans.map(s=>{const r={offset:s.offset+d,before:s.after,after:s.before};
    d+=H.utf8(s.after).length-H.utf8(s.before).length;return r;});
}
function singleSpan(before,after) {
  if(before===after)return [];
  let p=0;while(p<before.length && p<after.length && before[p]===after[p])p++;
  if(p && p<before.length && before.charCodeAt(p)>=0xdc00 && before.charCodeAt(p)<=0xdfff)p--;
  let s=0;while(s<before.length-p && s<after.length-p &&
    before[before.length-1-s]===after[after.length-1-s])s++;
  if(s && before.charCodeAt(before.length-s)>=0xdc00 && before.charCodeAt(before.length-s)<=0xdfff)s--;
  return [{offset:H.utf8(before.slice(0,p)).length,
    before:before.slice(p,before.length-s),after:after.slice(p,after.length-s)}];
}
function record(raw){return {identity:H.pin(raw),complete_utf8:raw};}
function wholePair(path,before,after,forward) {
  const spans=forward||singleSpan(before,after),back=inverse(spans);
  need(splice(before,spans)===after && splice(after,back)===before,"Whole forward/inverse differs: "+path);
  return {path,before:record(before),after:record(after),forward:spans,inverse:back};
}
function hunkSpans(h){return h.map(x=>({offset:x.offset,before:x.old,after:x.new}));}
function toHunks(s){return s.map(x=>({offset:x.offset,old:x.before,new:x.after}));}
function pinObject(v) {
  exactKeys(v,["bytes","sha256","git_blob"],"Exact whole-carrier identity triple required");
  need(Number.isSafeInteger(v.bytes) && v.bytes>0 && v.bytes<=LIMIT &&
    typeof v.sha256==="string" && /^[0-9a-f]{64}$/.test(v.sha256) &&
    typeof v.git_blob==="string" && /^[0-9a-f]{40}$/.test(v.git_blob),"Invalid whole-carrier identity");
  return {bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob};
}
function inputTemplate() {
  const values={};for(const f of FIELDS)values[f]=null;return encode({schema:INPUT_SCHEMA,values});
}
function carrierPrefix(docs) {
  need(!Object.hasOwn(docs,"archive139_source_index"),"Combined carrier input is forbidden here");
  const v=copy(docs);v.archive139_source_index=null;
  const raw=encode(v),tail='  "archive139_source_index": null\n}\n';
  need(raw.endsWith(tail),"Exact last-property framing differs");
  return raw.slice(0,raw.length-tail.length)+'  "archive139_source_index": ';
}

function transform(request) {
  exactKeys(request,["docs","normalized","contract","partition","values","combined_carrier"],
    "Exact bounded transformation inputs required");
  const originalDocs=fixedJSON(request.docs,"docs"),originalNormalized=fixedJSON(request.normalized,"normalized");
  const contract=fixedJSON(request.contract,"contract"),partition=fixedJSON(request.partition,"partition");
  const supplied=readValues(request.values);
  need(partition.capacity.unchanged_C30_envelope_bytes===ENVELOPE &&
    partition.capacity.maximum_actual_docs32_correspondence_bytes===MAX_DOCS &&
    partition.source_assignment.C30==="docs32-correspondence" &&
    partition.source_assignment.docs32==="docs32-correspondence" &&
    partition.source_assignment.native31==="native31-correspondence","Fixed carrier partition differs");
  need(!Object.hasOwn(originalDocs,"archive139_source_index"),
    "This helper accepts only the small docs root, never the combined C30 carrier");
  need(originalDocs.files.length===16 && originalNormalized.components.length===1 &&
    originalNormalized.components[0].entries.length===16,"Exact document/normalized scope differs");
  const oldRow=originalDocs.files[3],oldEntry=originalNormalized.components[0].entries[3];
  need(oldRow.path==="docs/VERIFICATION.md" && oldEntry.path===oldRow.path &&
    oldEntry.source_pointer==="/files/3" && oldEntry.origin===null,"Fixed VERIFICATION row differs");
  need(pinEqual(H.pin(oldRow.after.complete_utf8),contract.template) &&
    same(oldEntry.source_change_spans,oldRow.source_change_spans) &&
    oldRow.source_to_current.length===28 && oldRow.inverse_content_edits.length===28 &&
    oldRow.source_change_spans.length===28,"Fixed document correspondence differs");
  const oldBefore=oldRow.before.complete_utf8,oldAfter=oldRow.after.complete_utf8;
  need(pinEqual(H.pin(oldBefore),oldRow.before) && pinEqual(H.pin(oldAfter),oldRow.after) &&
    splice(oldBefore,hunkSpans(oldRow.source_to_current))===oldAfter &&
    splice(oldAfter,hunkSpans(oldRow.inverse_content_edits))===oldBefore,
    "Original complete document correspondence failed");
  const fields=contract.allowed_value_substitutions;
  need(fields.length===14 && same(fields.map(x=>x.field),FIELDS),"Exact fourteen-field contract differs");
  const substitutions=fields.map(f=>{
    need(f.actual_value===null && f.template_literal==="null" && f.value_bytes===4,
      "A template field was already instantiated");
    return {offset:f.value_offset_utf8,before:"null",after:JSON.stringify(supplied.values[f.field],null,2)};
  });
  const newAfter=splice(oldAfter,substitutions),delta=H.utf8(newAfter).length-H.utf8(oldAfter).length;
  need(splice(newAfter,inverse(substitutions))===oldAfter,"Fourteen-value inverse differs");
  const oldPrefix=oldRow.source_to_current[0].new;
  need(oldRow.source_to_current[0].offset===0 && oldRow.source_change_spans[0].after_offset_utf8===0 &&
    oldPrefix===oldRow.inverse_content_edits[0].old &&
    oldPrefix===oldRow.source_change_spans[0].after && oldAfter.startsWith(oldPrefix),
    "Four original prefix representations differ");
  need(substitutions.every(s=>s.offset+4<=H.utf8(oldPrefix).length),
    "Substitution escapes the fixed first prefix");
  const newPrefix=splice(oldPrefix,substitutions);
  need(newAfter.startsWith(newPrefix),"Instantiated prefix differs from full document");
  const docs=copy(originalDocs),row=docs.files[3],forward=copy(oldRow.source_to_current);
  forward[0].new=newPrefix;const direct=hunkSpans(forward),back=inverse(direct);
  need(splice(oldBefore,direct)===newAfter && splice(newAfter,back)===oldBefore,
    "Instantiated whole document does not invert to the genuine preimage");
  row.after={...H.pin(newAfter),complete_utf8:newAfter};
  row.source_to_current=forward;row.inverse_content_edits=toHunks(back);
  row.source_change_spans=oldRow.source_change_spans.map((s,j)=>{
    const next=copy(s);
    if(j===0){next.after=newPrefix;next.after_bytes=H.utf8(newPrefix).length;}
    else next.after_offset_utf8+=delta;
    need(next.before_offset_utf8===direct[j].offset && next.after_offset_utf8===back[j].offset &&
      H.utf8(next.before).length===next.before_bytes && H.utf8(next.after).length===next.after_bytes &&
      next.before===direct[j].before && next.after===direct[j].after,
      "Instantiated span coordinates disagree");
    return next;
  });
  row.whole_forward_verified=true;row.whole_inverse_verified=true;
  need(row.actual_adoption===null,"No actual adoption is created by this transformer");
  for(let j=0;j<16;j++)if(j!==3)need(same(docs.files[j],originalDocs.files[j]),
    "An unrelated document row changed");
  const docsRaw=encode(docs),docsPin=H.pin(docsRaw);
  need(docsPin.bytes<=MAX_DOCS && docsPin.bytes+ENVELOPE<=LIMIT,
    "Actual docs32 plus fixed C30 envelope exceeds unchanged16MiB");
  let carrier=null;
  if(request.combined_carrier!==null) {
    carrier=pinObject(request.combined_carrier);
    need(carrier.bytes===docsPin.bytes+ENVELOPE,
      "Supplied whole carrier has the wrong exact serialized byte count");
    need(carrier.git_blob!==FIXED.docs.git_blob && carrier.git_blob!==docsPin.git_blob,
      "A small docs-only or old source object is not the combined carrier");
  }
  const normalized=copy(originalNormalized),component=normalized.components[0],entry=component.entries[3];
  component.source=carrier;
  entry.after={...H.pin(newAfter),mode:oldEntry.after.mode};
  entry.source_change_spans=copy(row.source_change_spans);
  entry.source_correspondence={direct_blob:carrier===null?null:carrier.git_blob,
    identity:carrier,complete_literal_readback:false};
  for(let j=0;j<16;j++)if(j!==3)need(same(component.entries[j],originalNormalized.components[0].entries[j]),
    "An unrelated normalized row changed");
  need(same(normalized.counts,originalNormalized.counts),"Document operation counts changed");
  const normalizedRaw=encode(normalized);
  need(H.pin(normalizedRaw).bytes<=LIMIT,"Normalized object exceeds unchanged input bound");
  const beforeCarrierPrefix=carrierPrefix(originalDocs),afterCarrierPrefix=carrierPrefix(docs);
  const baseCarrier=partition.combined_docs32_carrier_template;
  const suffixBytes=baseCarrier.bytes-H.utf8(beforeCarrierPrefix).length;
  need(suffixBytes>0 &&
    H.utf8(afterCarrierPrefix).length+suffixBytes===docsPin.bytes+ENVELOPE,
    "Small prefix patch does not preserve the exact full-carrier byte relation");

  const pairs=[
    wholePair("docs/VERIFICATION.md:template-to-instantiated",oldAfter,newAfter,substitutions),
    wholePair("docs/VERIFICATION.md:original-to-instantiated",oldBefore,newAfter,direct),
    wholePair("docs32-correspondence.json",request.docs,docsRaw),
    wholePair("docs32-normalized.json",request.normalized,normalizedRaw)
  ];
  need(pairs[2].forward.every(s=>s.offset+H.utf8(s.before).length<=H.utf8(beforeCarrierPrefix).length) &&
    splice(beforeCarrierPrefix,pairs[2].forward)===afterCarrierPrefix &&
    splice(afterCarrierPrefix,pairs[2].inverse)===beforeCarrierPrefix,
    "Small docs correspondence patch escapes or changes the preserved C30 suffix");
  const prefixPatch={
    base_whole_carrier:copy(baseCarrier),
    base_source_index:copy(partition.C30_index),
    before_prefix_identity:H.pin(beforeCarrierPrefix),
    after_prefix_identity:H.pin(afterCarrierPrefix),
    forward_from_evidence_pointer:"/whole_pairs/2/forward",
    inverse_from_evidence_pointer:"/whole_pairs/2/inverse",
    exact_retained_suffix:{source_whole_carrier:copy(baseCarrier),
      offset_utf8:H.utf8(beforeCarrierPrefix).length,bytes:suffixBytes,
      destination_offset_utf8:H.utf8(afterCarrierPrefix).length},
    required_result_bytes:docsPin.bytes+ENVELOPE,
    small_prefix_forward_inverse_verified:true,
    whole_carrier_read_or_reconstructed_here:false,
    original_source_rows_touched:false,
    actual_result_identity:carrier,
    requirement:"Apply only the referenced small UTF-8 patch to the authenticated complete base whole carrier. Preserve the suffix byte-for-byte, independently recompute and host/read back the resulting whole identity, then re-run this transformer with that exact combined_carrier triple. No computed descriptor supplies hosting or runtime acceptance."
  };
  const evidence={
    schema:"p196.docs32.fourteen-value-transformation-evidence.v1",
    status:"DETERMINISTIC_DATA_TRANSFORMATION_NOT_NATIVE_OR_PUBLICATION_ACCEPTANCE",
    fixed_inputs:copy(FIXED),values_input:H.pin(request.values),field_order:FIELDS.slice(),
    field_value_identities:FIELDS.map(field=>({field,
      identity:H.pin(JSON.stringify(supplied.values[field],null,2))})),
    byte_delta:delta,four_carrier_string_updates:true,normalized_prefix_updated:true,
    later_after_and_inverse_offsets_shifted:27,
    document_scope:{unchanged_rows:15,replacements:16,additions:0},
    source_root_metadata_and_historical_adoptions_preserved:true,
    actual_adoption:null,native_evidence_validated_here:false,
    supplied_combined_carrier:carrier,whole_combined_carrier_authenticated_here:false,
    carrier_prefix_patch:prefixPatch,whole_pairs:pairs,complete_forward_inverse_verified:true
  };
  const evidenceRaw=encode(evidence);
  need(H.pin(evidenceRaw).bytes<=16*MIB,"Bounded whole correspondence evidence exceeds16MiB");
  return {
    schema:"p196.docs32.fourteen-value-transformation-result.v1",
    status:carrier===null?"DATA_DERIVED_COMBINED_CARRIER_UNBOUND":"DATA_DERIVED_EXTERNAL_COMBINED_IDENTITY_ONLY",
    document:{path:"docs/VERIFICATION.md",mode:"100644",...record(newAfter)},
    docs32_correspondence:record(docsRaw),docs32_normalized:record(normalizedRaw),
    evidence:record(evidenceRaw),
    capacity:{docs32_bytes:docsPin.bytes,fixed_C30_envelope_bytes:ENVELOPE,
      required_combined_bytes:docsPin.bytes+ENVELOPE,limit_bytes:LIMIT,
      combined_headroom_bytes:LIMIT-docsPin.bytes-ENVELOPE,
      native31_correspondence_separate:true,actual_native31_bytes:null},
    binding_boundary:{
      real_native_acceptance_checked_here:false,
      whole_combined_carrier_constructed_or_hashed_here:false,
      whole_combined_carrier_readback_checked_here:false,supplied_combined_identity:carrier,
      actual_Root_approval:null,actual_authority:null,actual_adoption:null,
      actual_accounting:null,actual_Final11:null,
      requirement:"Root must supply accepted values under the existing contract, independently authenticate the final whole combined carrier, bind current C30/docs32 source triples and final plan/input identities, and attach genuine physical adoption metadata separately. The historical per-row correspondence descriptors of the other15 rows remain exact. No source-context alias is replaced."
    }
  };
}
return Object.freeze({inputTemplate,transform,policy:Object.freeze({
  fixed_inputs:FIXED,fields:FIELDS,values_max_bytes:MIB,docs_max_bytes:MAX_DOCS,
  fixed_C30_envelope_bytes:ENVELOPE,combined_max_bytes:LIMIT,
  executable_or_repository_access:false,acceptance_validation:false
})});
