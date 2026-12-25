function buildLower3Retry(input,utility,gitBlob){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canonical=x=>JSON.stringify((function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;})(x));
 const pin=t=>{const b=utility.utf8encode(t);return{bytes:b.length,sha256:utility.sha256(b),git_blob:gitBlob(b,utility)};};
 const fmt=x=>JSON.stringify(x,null,2)+"\n";
 const scope=clone(input.scope),oldTarget=scope.targets[0],review=input.repair.review;
 if(scope.targets.length!==3||scope.new_endpoint_count!==4||scope.new_native_stages!==9||scope.old_module_count!==7)throw Error("Scope cardinality");
 const oldDescriptor=utility.sha256(utility.utf8encode(canonical(scope.targets)));
 const oldLiteral='TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"';
 if(input.controller.split(oldLiteral).length!==2)throw Error("Original target descriptor");
 const target=clone(oldTarget);
 for(const role of ["source","audit"]){
  const item=input.repair[role];
  target[role+"_origin_commit"]=item.commit;
  target[role+"_origin_path"]=item.path;
  target[role+"_bytes"]=item.pin.bytes;
  target[role+"_sha256"]=item.pin.sha256;
  target[role+"_git_blob"]=item.pin.git_blob;
 }
 target.original_source_review={commit:review.commit,path:review.path,local_file:oldTarget.original_source_review.local_file,...review.pin};
 if(target.module!==review.parsed.module||JSON.stringify(target.endpoints)!==JSON.stringify(review.parsed.endpoints))throw Error("Source review endpoint identity");
 scope.targets[0]=target;
 for(const key of ["source_commit","activation_base","root_control_review","independent_control_review"])scope[key]=null;
 scope.status="UNFROZEN";
 const descriptor=utility.sha256(utility.utf8encode(canonical(scope.targets)));
 const offset=input.controller.indexOf(oldLiteral)+'TARGET_DESCRIPTOR_SHA="'.length;
 const before=oldDescriptor,after=descriptor;
 const controller=input.controller.slice(0,offset)+after+input.controller.slice(offset+before.length);
 if(controller.slice(0,offset)+before+controller.slice(offset+after.length)!==input.controller)throw Error("Controller inverse");
 if(input.audit_old_sha256!==target.audit_sha256)throw Error("Expanded audit must stay byte-identical");
 return{scope,scopeText:fmt(scope),target,descriptor,controller,controllerPin:pin(controller),scopePin:pin(fmt(scope)),patch:{offset,old:before,new:after},oldDescriptor,unchangedTargetCount:2};
}
