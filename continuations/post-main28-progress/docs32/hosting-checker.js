return function closeDocs32(H,indexRaw,bodies,adoptionRaw,observations){
 const checks=[],ck=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(Error(check),{checks});};
 const same=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const indexPin=H.pin(indexRaw),D=JSON.parse(indexRaw),adoptionPin=H.pin(adoptionRaw),A=JSON.parse(adoptionRaw);
 ck("unchanged exact index",same(indexPin,{git_blob:"b17dbd0be4ac83482b95b94b3f83d8f290d0fb31",bytes:15303,sha256:"95fb2dd8541a1e123440f5260c4605b477f201fb4b5484f4b4a4d5cbc8b7d00b"}));
 ck("exact unchanged source selector",same(D.source,A.source)&&D.source.git_blob==="32bd3f83928ab9aac5bebcb70d178577cbeee774");
 ck("historical hosting flag preserved",D.remote_hosting_verified===false);
 ck("fifteen complete parts only",D.combined_template_parts.length===15&&bodies.length===15&&observations.length===15);
 ck("unique ordered part objects",new Set(D.combined_template_parts.map(p=>p.identity.git_blob)).size===15);
 let at=0;const pins=[];
 for(let i=0;i<15;i++){
  const d=D.combined_template_parts[i],body=bodies[i],actual=H.pin(body),o=observations[i];
  ck("part/"+i+"/exact-path",d.path==="combined-parts/part-"+String(i).padStart(2,"0")+".utf8");
  ck("part/"+i+"/contiguous-byte-offset",d.offset===at);
  ck("part/"+i+"/complete-three-field-identity",same(actual,d.identity));
  ck("part/"+i+"/fresh-read-observation",o.part===i&&o.complete_literal_readback===true&&same(o.observed,actual)&&same(o.expected,d.identity));
  ck("part/"+i+"/bounded-size",actual.bytes===(i<14?1000000:548376));
  pins.push(actual);at+=actual.bytes;
 }
 ck("exact summed UTF8 bytes",at===14548376&&at===D.combined_template.bytes);
 const wholeRaw=bodies.join(""),whole=H.pin(wholeRaw);
 ck("complete reconstructed whole identity",same(whole,D.combined_template));
 ck("exact expected whole object",same(whole,{git_blob:"0f7d6369b1f010b45f23f0ff7786090fa877613d",bytes:14548376,sha256:"86e38bab8f62b770969dbb891d1f0cf8704a2d24a45b66c03c39b9c43cfbe8f0"}));
 ck("Root source adoption exact",same(adoptionPin,{git_blob:"69be01b8568d4b51fef58d6c32530f62708fabd1",bytes:1632,sha256:"248fa02c16ef7290bc6c1e1bf1927f48a8c9fa79ead0412d2794149fb16724bf"}));
 ck("Root whole create observation selects same object",A.remote_carrier_git_identity_created===whole.git_blob);
 ck("Root prior part-readback pending is preserved history",A.complete_remote_part_readback_pending===true);
 ck("Root index join exact",same(A.index,indexPin));
 ck("reuse exact prior independent SOURCE decision",A.independent_review.git_blob==="0f5248bb1174cac8d06407de42e4e2ddf7449541"&&A.complete_evidence.git_blob==="c1fcbc74cf6ce35fc6638e3b75f8f33a3064a0bb"&&A.independent_static_checks===1661);
 ck("all14 actual values remain unbound",A.all14_actual_values_null===true&&D.actual_native_values_bound===0&&A.actual_instantiation===null&&A.actual_docs_adoption===null&&A.native_acceptance===false);
 return {schema:"p196.docs32.remote-parts-check-result.v1",status:"PASS_EXACT_FIFTEEN_PART_RECONSTRUCTION",index:indexPin,source:D.source,Root_source_adoption:adoptionPin,part_count:15,part_bytes:at,part_pins:pins,reconstructed_whole:whole,checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),whole_blob_GETs:0,worker_runs:0,native_runs:0,fixture_reruns:0,actual14_values_bound:0};
};