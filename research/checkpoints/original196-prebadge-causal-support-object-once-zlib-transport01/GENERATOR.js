(function makeCausalSupportTransport(basisController,basisWorkflow,target) {
 const first=basisController.indexOf("PREFIX = "),last=basisController.indexOf("FRAME_PREFIX = ");
 if(first<0||last<=first)throw Error("Missing unique constant block");
 const block=basisController.slice(first,last);
 const values={
  PREFIX:target.prefix,WORKFLOW:target.workflow_path,ORIGINAL_RUN:target.original_run,ORIGINAL_HEAD:target.original_head,
  ARTIFACT_ID:target.artifact_id,ARTIFACT_NAME:target.artifact_name,OUTER:target.outer_archive,PACKAGE:target.package,
  OBJECT:target.object,SOURCE:target.source,ORIGINAL_RECEIPT:target.receipt,ROOT_ADOPTION:target.adoption,
  PACKAGE_MEMBER:target.package_member,OBJECT_MEMBER:target.object_member,SOURCE_MEMBER:target.source_member,
  OUTPUT_TRANSPORT:target.output_transport};
 let next=block, changed=[];
 for(const [name,value] of Object.entries(values)){
  const re=new RegExp("^"+name+" = [^\\n]*\\n","gm"),matches=[...next.matchAll(re)];
  if(matches.length!==1)throw Error("Nonunique constant "+name);
  const line=name+" = "+JSON.stringify(value)+"\n";
  if(matches[0][0]!==line)changed.push(name);
  next=next.replace(re,line);
 }
 const controller=basisController.slice(0,first)+next+basisController.slice(last);
 const oldPrefix="research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01";
 const workflow=basisWorkflow.replaceAll(oldPrefix,target.prefix)
  .replaceAll("original196-stage33-compact-machine-object-once-zlib-transport01",target.prefix.split("/").at(-1))
  .replaceAll("StageThirtyThreeCompactMachine","PrebadgeCausalSupport");
 return{controller,workflow,changed_constants:changed,controller_delta:{start:first,end:last,before:block,after:next},
  qualification:"Only the exact constant block and workflow display/path values are changed; all Python function, class, main, request, archive and resource bodies remain literal."};
})
