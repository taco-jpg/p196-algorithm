"use strict";
function reviewTwentiethFrozenSchemas(I,H) {
 const checks=[],add=(check,passed,detail)=>{const r={check,passed:!!passed};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const fp=H.fingerprint,delta=JSON.parse(I.delta),pins=JSON.parse(I.pins);
 add("current.verifier_identity",fp(I.verifier).bytes===21731&&fp(I.verifier).sha256==="28e888ceb6af3f4af525b2c77e9b3a8925abb9555c6171c97c48c071a626fb28");
 add("current.controller_identity",fp(I.controller).sha256===pins.files["run_gate.py"]);
 add("current.workflow_identity",fp(I.workflow).sha256===pins.files["WORKFLOW.yml"]);
 add("prior.verifier_identity",fp(I.prior).sha256===delta.baseline.sha256);
 let fw=I.prior;for(const o of delta.operations){add("inverse.forward_count:"+o.id,fw.split(o.before).length-1===o.occurrences);fw=fw.split(o.before).join(o.after);}
 add("inverse.whole_forward",fw===I.verifier);
 let bw=I.verifier;for(const o of [...delta.operations].reverse()){add("inverse.reverse_count:"+o.id,bw.split(o.after).length-1===o.occurrences);bw=bw.split(o.after).join(o.before);}
 add("inverse.whole_reverse",bw===I.prior);
 const schema=I.controller.match(/^SCHEMA = '([^']+)'$/m)?.[1],nativeExpected=I.verifier.match(/run\.schema==="([^"]+)"/)?.[1],exportActual=I.workflow.match(/manifest=\{'schema':'([^']+)'/)?.[1],exportExpected=I.verifier.match(/exported\.schema==="([^"]+)"/)?.[1];
 add("schema.controller_receipt_construction",I.controller.includes('record = {"schema": SCHEMA + "-receipt"'));
 add("schema.current_native_join",!!schema&&nativeExpected===schema+"-receipt",{verifier:nativeExpected,current:schema+"-receipt"});
 add("schema.current_export_join",!!exportActual&&exportExpected===exportActual,{verifier:exportExpected,current:exportActual});
 add("interface.codec_three_exports",H.canon([...new Set([...I.verifier.matchAll(/\bC\.([A-Za-z_]\w*)/g)].map(m=>m[1]))])===H.canon(["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 add("interface.log_acquisition_provenance",I.verifier.includes('A.original_log_binding.acquisition_owner==="root"&&A.original_log_binding.original_acquisitions===1'));
 add("interface.current_control_commit",I.verifier.includes('A.control_review_binding.review_commit===input.control_review_commit'));
 const failed=checks.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"BLOCKED_STATIC_TWENTIETH_ORIGINAL_SCHEMA_JOIN":"PASS_STATIC_TWENTIETH_ORIGINAL_SCHEMA_JOIN",check_count:checks.length,checks,failed,verifier_executed:false,compact_decoder_executed:false,controller_executed:false,old_author_or_original_suites_repeated:false};
}