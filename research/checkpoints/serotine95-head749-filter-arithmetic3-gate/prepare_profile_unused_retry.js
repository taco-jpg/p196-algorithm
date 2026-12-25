function buildProfile16UnusedRetry(input,utf8,sha,gitBlob){
 const clone=x=>JSON.parse(JSON.stringify(x)),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const s=clone(input.scope),rv=input.review;if(!rv?.commit||!rv.content||!rv.pin)throw Error("Genuine source-review binding required.");
 const report=JSON.parse(rv.content),t=s.targets[0];
 if(report.reviewed_commit!==input.newPair||report.schema!=="p196-independent-source-api-review-v1"||report.status!=="SOURCE_API_PASS_NATIVE_PENDING"||report.checks_failed!==0||report.blockers.length!==0)throw Error("Source-review guard mismatch");
 t.source_origin_commit=input.newPair;t.source_origin_path=input.source.path;t.source_bytes=input.source.pin.bytes;t.source_sha256=input.source.pin.sha256;t.source_git_blob=input.source.pin.git_blob;
 t.audit_origin_commit=input.newPair;t.audit_origin_path=input.audit.path;t.audit_bytes=input.audit.pin.bytes;t.audit_sha256=input.audit.pin.sha256;t.audit_git_blob=input.audit.pin.git_blob;
 t.original_source_review={commit:rv.commit,path:rv.path,local_file:"reviews/NineEightSix.COMBINED_REVIEW.json",bytes:rv.pin.bytes,sha256:rv.pin.sha256,git_blob:rv.pin.git_blob};
 s.status="UNFROZEN";s.source_commit=null;s.activation_base=null;s.root_control_review=null;s.independent_control_review=null;
 const descriptor=sha(utf8(JSON.stringify(canon(s.targets)))),before=input.controller.match(/^TARGET_DESCRIPTOR_SHA="[0-9a-f]{64}"$/m)?.[0];
 if(!before||input.controller.indexOf(before)!==input.controller.lastIndexOf(before))throw Error("Descriptor literal not unique.");
 const after='TARGET_DESCRIPTOR_SHA="'+descriptor+'"',at=input.controller.indexOf(before),controller=input.controller.slice(0,at)+after+input.controller.slice(at+before.length),bytes=utf8(controller);
 return{scope:s,controller,controllerPin:{bytes:bytes.length,sha256:sha(bytes),git_blob:gitBlob(bytes)},target_descriptor_sha256:descriptor,patch:{label:"genuine repaired-profile target descriptor only",sequential_offset:at,sequential_offset_utf8:utf8(input.controller.slice(0,at)).length,old:before,new:after},source:input.source.content,audit:input.audit.content,review:rv.content};
}
