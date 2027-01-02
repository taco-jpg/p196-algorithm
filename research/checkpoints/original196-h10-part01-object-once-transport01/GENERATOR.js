(function makeH10Part01Transport(basisController,basisWorkflow,target){
 const start=basisController.indexOf("PREFIX = "),end=basisController.indexOf("FRAME_PREFIX = ");if(start<0||end<=start)throw Error("Missing exact constant block");
 const before=basisController.slice(start,end),values={PREFIX:target.prefix,WORKFLOW:target.workflow_path,ORIGINAL_RUN:target.original_run,ORIGINAL_HEAD:target.original_head,ARTIFACT_ID:target.artifact_id,ARTIFACT_NAME:target.artifact_name,OUTER:target.outer_archive,PACKAGE:target.package,OBJECT:target.object,SOURCE:target.source,ORIGINAL_RECEIPT:target.receipt,ROOT_ADOPTION:target.adoption,PACKAGE_MEMBER:target.package_member,OBJECT_MEMBER:target.object_member,SOURCE_MEMBER:target.source_member};
 let after=before;const changed=[],spans=[];
 for(const [name,value]of Object.entries(values)){const re=new RegExp("^"+name+" = [^\\n]*\\n","gm"),ms=[...before.matchAll(re)];if(ms.length!==1)throw Error(name);const line=name+" = "+JSON.stringify(value)+"\n";if(ms[0][0]!==line){changed.push(name);spans.push({name,start:start+ms[0].index,end:start+ms[0].index+ms[0][0].length,before:ms[0][0],after:line});}after=after.replace(re,line);}
 const oldSlug="original196-stage33-certificate-support-object-once-transport01";
 const workflow=basisWorkflow.replaceAll(oldSlug,target.prefix.split("/").at(-1)).replaceAll("StageThirtyThreeCertificateSupport","ThirdModElevenFibreThirtyNinePart01");
 return {controller:basisController.slice(0,start)+after+basisController.slice(end),workflow,changed_constants:changed,span:{start,end,before,after},line_spans:spans};
})
