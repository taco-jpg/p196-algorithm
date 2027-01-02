function specializeObservationObjectTransport(controller,workflow,manifest,row,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)), changes=[];
 let code=controller;
 const values={PREFIX:row.prefix,WORKFLOW:row.workflow_path,ORIGINAL_RUN:row.original_run,
 ORIGINAL_HEAD:row.original_head,ARTIFACT_ID:row.artifact_id,ARTIFACT_NAME:row.artifact_name,
 OUTER:row.outer_archive,PACKAGE:row.package,OBJECT:row.object,SOURCE:row.source,
 ORIGINAL_RECEIPT:row.receipt,ROOT_ADOPTION:row.adoption,PACKAGE_MEMBER:row.package_member,
 OBJECT_MEMBER:row.object_member,SOURCE_MEMBER:row.source_member};
 if(row.mode==="BOUNDED_ZLIB_GIT")values.OUTPUT_TRANSPORT=row.output_transport;
 for(const [name,value]of Object.entries(values)){
   const re=new RegExp("^"+name+" = .*?$","m"),old=code.match(re);
   if(!old)throw Error("missing constant "+name);
   const next=name+" = "+JSON.stringify(value);
   if(old[0]!==next){code=code.replace(re,()=>next);changes.push({name,before:old[0],after:next});}
 }
 const stem=manifest.prefix.split("/").at(-1),nextStem=row.prefix.split("/").at(-1);
 const display=manifest.object_member.split("/").at(-1).replace(/\.olean$/,"");
 const nextDisplay=row.object_member.split("/").at(-1).replace(/\.olean$/,"");
 const wf=workflow.replaceAll(stem,nextStem).replaceAll(display,nextDisplay);
 const m=clone(manifest);
 Object.assign(m,{status:"PREPARED_PENDING_DISTINCT_ROOT_TRANSPORT_REVIEW",prefix:row.prefix,
 workflow_path:row.workflow_path,controller:H(code),workflow:H(wf),original_run:row.original_run,
 original_head:row.original_head,artifact_id:row.artifact_id,artifact_name:row.artifact_name,
 outer_archive:row.outer_archive,package:row.package,package_member:row.package_member,
 object:row.object,object_member:row.object_member,source:row.source,original_receipt:row.receipt,
 root_adoption:row.adoption,allowed_members:[row.source_member,"compile_receipt.json","compile.stdout.txt","compile.stderr.txt",row.object_member].sort(),
 distinct_root_review:null,no_proof_execution:true});
 if(row.mode==="BOUNDED_ZLIB_GIT")m.output_transport=row.output_transport;
 const begin=controller.indexOf("PREFIX = "),end=controller.indexOf("FRAME_PREFIX = ");
 const nextBegin=code.indexOf("PREFIX = "),nextEnd=code.indexOf("FRAME_PREFIX = ");
 const delta={schema:"P196_OBSERVATION_EXACT_OBJECT_TRANSPORT_CONSTANT_DELTA_V1",
 basis_controller:H(controller),current_controller:H(code),basis_workflow:H(workflow),current_workflow:H(wf),
 controller_spans:[{before:controller.slice(begin,end),after:code.slice(nextBegin,nextEnd),start_utf16:begin}],
 changed_constant_lines:changes,workflow_substitutions:[{before:stem,after:nextStem},{before:display,after:nextDisplay}],
 qualification:"Only exact target constants and workflow namespace/display substitutions. All function bodies, imports, request and denial policy, resource caps and archive checks remain literal."};
 return {controller:code,workflow:wf,manifest:m,delta};
}
