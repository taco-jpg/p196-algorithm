function buildAcceptedFiveTransport(plan,bases,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const replaceLine=(s,k,v)=>{const re=new RegExp("^"+k+" = .*$","gm"),m=[...s.matchAll(re)];if(m.length!==1)throw Error("constant "+k);return s.replace(re,k+" = "+JSON.stringify(v));};
 return plan.map(row=>{
  const basis=bases[row.mode],bm=JSON.parse(basis.manifest),old=basis.controller;
  let source=old;
  const values={PREFIX:row.prefix,WORKFLOW:row.workflow_path,ORIGINAL_RUN:row.original_run,ORIGINAL_HEAD:row.original_head,ARTIFACT_ID:row.artifact_id,ARTIFACT_NAME:row.artifact_name,OUTER:row.outer_archive,PACKAGE:row.package,OBJECT:row.object,SOURCE:row.source,ORIGINAL_RECEIPT:row.receipt,ROOT_ADOPTION:row.adoption,PACKAGE_MEMBER:row.package_member,OBJECT_MEMBER:row.object_member,SOURCE_MEMBER:row.source_member};
  if(row.mode==="zlib")values.OUTPUT_TRANSPORT={...bm.output_transport,maximum_decoded_bytes:row.object.bytes+1};
  for(const [k,v]of Object.entries(values))source=replaceLine(source,k,v);
  const start=old.indexOf("PREFIX = "),end=old.indexOf("FRAME_PREFIX = "),afterEnd=source.indexOf("FRAME_PREFIX = ");
  const before=old.slice(start,end),after=source.slice(start,afterEnd);
  if(old.slice(0,start)+after+old.slice(end)!==source)throw Error("outside constant block");
  if(source.slice(0,start)+before+source.slice(afterEnd)!==old)throw Error("inverse");
  const oldStem=bm.prefix.split("/").pop(),short=row.module.split(".").pop(),oldShort=bm.object_member.split("/").pop().replace(".olean","");
  const workflow=basis.workflow.replaceAll(oldStem,row.stem).replaceAll(oldShort,short);
  const m=clone(bm);Object.assign(m,{status:"PREPARED_NO_TRANSPORT_AUTHORITY",prefix:row.prefix,workflow_path:row.workflow_path,controller:H(source),workflow:H(workflow),original_run:row.original_run,original_head:row.original_head,artifact_id:row.artifact_id,artifact_name:row.artifact_name,outer_archive:row.outer_archive,package:row.package,package_member:row.package_member,object:row.object,object_member:row.object_member,source:row.source,original_receipt:row.receipt,root_adoption:row.adoption,allowed_members:[row.source_member,"compile_receipt.json","compile.stdout.txt","compile.stderr.txt",row.object_member].sort(),distinct_root_review:null});
  if(row.mode==="zlib")m.output_transport=values.OUTPUT_TRANSPORT;
  const activation={schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_ACTIVATE_V1",repository:"taco-jpg/p196-algorithm",branch:"main",static_parent:"ROOT_FILL_EXACT_STATIC_COMMIT_AFTER_PUBLICATION",manifest:"ROOT_FILL_EXACT_FROZEN_MANIFEST_IDENTITY",max_attempts:1,read_original_artifact_once:true,object:row.object};
  const delta={schema:"P196_EXACT_SINGLE_CONSTANT_BLOCK_TRANSPORT_DELTA_V1",basis:H(old),current:H(source),spans:[{before_start:start,before_end:end,after_start:start,after_end:afterEnd,before,after}],changed_constant_names:Object.keys(values),all_functions_and_classes_byte_literal:true,limits_byte_literal:true,forward_inverse_exact:true};
  return{row,controller:source,workflow,manifest:JSON.stringify(m,null,2)+"\n",activation:JSON.stringify(activation,null,2)+"\n",delta:JSON.stringify(delta,null,2)+"\n"};
 });
}
