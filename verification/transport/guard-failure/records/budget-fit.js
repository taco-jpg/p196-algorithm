return function(H,selectionRaw){
"use strict";
const S=JSON.parse(selectionRaw),L=S.limits,T=S.target,checks=[];
function need(v,label){checks.push({label,pass:!!v});if(!v)throw Error(label);}
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
function wire(v){return JSON.stringify(sort(v)).replaceAll('"#INT20#"',"99999999999999999999")+"\n";}
const bytes=s=>H.utf8(s).length,hex40="d".repeat(40),hex64="e".repeat(64);
const p=n=>({bytes:n,git_blob:hex40,sha256:hex64});
const rows=[],chunkLengths=[],requestLengths=[];let offset=0;
const count=Math.ceil(T.archive.bytes/L.raw_chunk_bytes);
need(count===43,"exact-current43");
for(let i=0;i<count;i++){
 const rawBytes=Math.min(L.raw_chunk_bytes,T.archive.bytes-offset);
 const b64="A".repeat(4*Math.ceil(rawBytes/3)-(rawBytes%3===0?0:3-rawBytes%3))+"=".repeat(rawBytes%3===0?0:3-rawBytes%3);
 const chunk={schema:"p196-python-evidence-archive-chunk-v1",artifact_id:T.artifact_id,source_run:T.run_id,source_attempt:T.run_attempt,source_head:T.head,archive:T.archive,index:i,count,offset,raw_identity:p(rawBytes),encoding:"base64",content:b64};
 const body=wire(chunk),n=bytes(body),req=bytes(wire({content:body,encoding:"utf-8"}));
 need(n<=L.encoded_chunk_bytes,"chunk-wire-fit:"+i);need(req<=L.blob_request_bytes,"post-wire-fit:"+i);
 chunkLengths.push(n);requestLengths.push(req);rows.push({index:i,count,offset,raw_identity:p(rawBytes),text_identity:p(n)});offset+=rawBytes;
}
need(offset===T.archive.bytes&&rows[42].raw_identity.bytes===373944,"whole-partition-and-last");
const counts={metadata_gets:2,archive_gets:1,signed_delivery_gets:1,blob_posts:43,requests:47,received_bytes:L.received_bytes,sent_bytes:L.sent_bytes};
const context={run_id:"#INT20#",attempt:1,head:"a".repeat(40),before:"b".repeat(40),source_review:{bytes:1048576,git_blob:hex40,sha256:hex64}};
const publication=rows.map(r=>({...r,acknowledged:true,returned_git_blob:r.text_identity.git_blob,outcome:"IMMUTABLE_BLOB_ACKNOWLEDGED"}));
const base={schema:"p196-python-evidence-archive-manifest-v1",complete:true,source:T,transfer_context:context,archive_identity:p(T.archive.bytes),chunks:rows,publication,failure:null,stage:"complete",counts,retry_performed:false,archive_members_executed:false,ref_tree_commit_tag_writes:false,source_comparison_rerun:false,native_verification_credit:null};
const plan={...base,complete:false,publication:[],stage:"blob_publication",counts:{...counts,blob_posts:0,requests:4,sent_bytes:0}};
const partial={...base,complete:false,stage:"blob_publication",failure:"A".repeat(96),publication:publication.map((p,i)=>i===42?{...p,acknowledged:false,returned_git_blob:null,outcome:"REQUEST_OUTCOME_UNKNOWN"}:p)};
const headers=Object.fromEntries(["x-ratelimit-limit","x-ratelimit-remaining","x-ratelimit-used","x-ratelimit-reset","retry-after"].map(k=>[k,"#INT20#"]));headers.request_id="A".repeat(128);
const categories=["metadata_gets","metadata_gets","archive_gets","signed_delivery_gets",...Array(43).fill("blob_posts")];
const http=categories.map((category,i)=>({sequence:i+1,category,method:category==="blob_posts"?"POST":"GET",authenticated:category!=="signed_delivery_gets",status:category==="archive_gets"?302:category==="blob_posts"?201:200,headers,outcome:"HTTP_RESPONSE_RECEIVED",body_identity:p(category==="signed_delivery_gets"?T.archive.bytes:category==="metadata_gets"?L.metadata_response_bytes:category==="archive_gets"?L.redirect_response_bytes:L.blob_response_bytes)}));
http[46]={...http[46],status:403,rejected_body_identity:p(L.error_response_bytes),rejected_body_complete:false};
const receipt={schema:"p196-python-evidence-transfer-receipt-v1",complete:false,stage:"blob_publication",failure:"A".repeat(96),counts,metadata:[{role:"source_run",identity:p(L.metadata_response_bytes),fixed_target_join:true},{role:"source_artifact",identity:p(L.metadata_response_bytes),fixed_target_join:true}],http,source:T,transfer_context:context,signed_urls_or_tokens_emitted:false,raw_archive_emitted_to_log:false,source_run_conclusion:"failure"};
const sizes={plan:bytes(wire(plan)),complete_manifest:bytes(wire(base)),partial_manifest:bytes(wire(partial)),receipt_with_maximal_allowlisted_headers:bytes(wire(receipt))};
for(const key of ["plan","complete_manifest","partial_manifest"])need(sizes[key]<=L.manifest_bytes,"terminal-fit:"+key);
need(sizes.receipt_with_maximal_allowlisted_headers<=L.receipt_bytes,"receipt-fit");
const responseMax=2*L.metadata_response_bytes+L.redirect_response_bytes+T.archive.bytes+43*L.blob_response_bytes;
need(responseMax<L.received_bytes,"all-response-cap-fit");
need(43*L.blob_request_bytes===L.sent_bytes,"all-request-cap-product");
need(requestLengths.reduce((a,b)=>a+b,0)<=L.sent_bytes,"actual-format-request-total");
need(sizes.complete_manifest<=L.file_bytes&&sizes.receipt_with_maximal_allowlisted_headers<=L.file_bytes,"file-size-limit-preserved");
need(L.requests===2+1+1+43&&L.blob_posts===count,"request-domain");
need(L.wall_seconds===300&&L.request_seconds===20&&L.cpu_seconds===120&&L.address_space_bytes===268435456&&L.file_bytes===16777216,"literal-resource-ceilings");
need(T.archive.bytes>6710886&&sizes.complete_manifest>24576,"prior-small-profile-insufficient");
return {schema:"p196.recovery3.finite-transport-fit.v1",status:"QUALIFIED_OWNED_FORMAT_MODEL",selection:H.pin(selectionRaw),conditions:checks.length,checks,chunk_count:count,raw_chunk_bytes:L.raw_chunk_bytes,last_raw_chunk_bytes:rows[42].raw_identity.bytes,max_chunk_wire_bytes:Math.max(...chunkLengths),max_POST_wire_bytes:Math.max(...requestLengths),all_POST_format_bytes:requestLengths.reduce((a,b)=>a+b,0),all_response_ceiling_bytes:responseMax,terminal_format_bytes:sizes,limits:L,qualification:"Exact serialization-size model using fixed-length placeholder identities and twenty-digit header/run values; not actual archive contents, Python execution, memory measurement, latency guarantee, or native acceptance. Actual Python case11 and runtime counters remain mandatory."};
};