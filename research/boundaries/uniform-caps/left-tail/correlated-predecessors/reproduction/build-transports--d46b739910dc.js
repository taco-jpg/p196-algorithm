function buildWeightedObjectTransport(x,id){
 const r=x.receipt,base=x.baseManifest,py=v=>v&&typeof v==="object"?"{"+Object.entries(v).map(([k,w])=>JSON.stringify(k)+": "+py(w)).join(", ")+"}":JSON.stringify(v);
 const prefix="research/checkpoints/"+x.slug,workflowPath=".github/workflows/"+x.slug+".yml";
 const values={
 PREFIX:prefix,WORKFLOW:workflowPath,ORIGINAL_RUN:Number(r.compile_carrier.run),ORIGINAL_HEAD:r.compile_carrier.head,
 ARTIFACT_ID:r.compile_carrier.artifact_id,ARTIFACT_NAME:r.compile_carrier.artifact_name,OUTER:r.compile_carrier.outer_archive,
 PACKAGE:r.compile_carrier.package,OBJECT:r.object,SOURCE:r.source,ORIGINAL_RECEIPT:x.receiptIdentity,ROOT_ADOPTION:x.adoptionIdentity,
 PACKAGE_MEMBER:r.compile_carrier.package_member,OBJECT_MEMBER:"object/"+r.module.split(".").join("/")+".olean",SOURCE_MEMBER:"source/"+r.module.split(".").join("/")+".lean"
 };
 let script=x.baseScript;const spans=[];
 for(const [key,value] of Object.entries(values)){
   const re=new RegExp("^"+key+" = .*$","gm"),matches=[...script.matchAll(re)];
   if(matches.length!==1)throw Error("Unique constant "+key);
   const before=matches[0][0],after=key+" = "+py(value);
   if(before!==after){if(script.split(before).length!==2)throw Error("Constant span ambiguous "+key);spans.push({constant:key,before,after});script=script.replace(before,after);}
 }
 let inverse=script;for(const span of [...spans].reverse()){if(inverse.split(span.after).length!==2)throw Error("Inverse constant ambiguous");inverse=inverse.replace(span.after,span.before);}
 if(inverse!==x.baseScript)throw Error("Transport inverse mismatch");
 const split=x.baseScript.indexOf("class Stop(Exception):");if(split<0||script.slice(script.indexOf("class Stop(Exception):"))!==x.baseScript.slice(split))throw Error("Any executable body changed");
 let workflow=x.baseWorkflow.replaceAll(base.prefix,prefix).replaceAll(base.workflow_path,workflowPath).replaceAll("original196-history-domain-object-once-transport01",x.slug);
 workflow=workflow.replace("Original196 exact history-domain object transport once",x.workflowName).replace("Recover one exact original history-domain object",x.jobName);
 const m=JSON.parse(JSON.stringify(base));
 Object.assign(m,{prefix,workflow_path:workflowPath,controller:id(script),workflow:id(workflow),original_run:values.ORIGINAL_RUN,original_head:values.ORIGINAL_HEAD,artifact_id:values.ARTIFACT_ID,artifact_name:values.ARTIFACT_NAME,outer_archive:values.OUTER,package:values.PACKAGE,package_member:values.PACKAGE_MEMBER,object:values.OBJECT,object_member:values.OBJECT_MEMBER,source:values.SOURCE,original_receipt:values.ORIGINAL_RECEIPT,root_adoption:values.ROOT_ADOPTION,allowed_members:["compile.stderr.txt","compile.stdout.txt","compile_receipt.json",values.OBJECT_MEMBER,values.SOURCE_MEMBER].sort()});
 const embedded=/  const BASE = .*;\n/.exec(x.baseRenderer);
 if(!embedded)throw Error("Renderer BASE missing");
 const renderer=x.baseRenderer.replace(embedded[0],"  const BASE = "+JSON.stringify(m)+";\n");
 const rendererTail=x.baseRenderer.slice(x.baseRenderer.indexOf("  const stable"));
 if(renderer.slice(renderer.indexOf("  const stable"))!==rendererTail)throw Error("Renderer logic changed");
 return {prefix,slug:x.slug,workflowPath,script,workflow,manifest:m,renderer,delta:{schema:"WEIGHTED_ACCEPTED_OBJECT_TRANSPORT_CONSTANT_DELTA_V1",basis:id(x.baseScript),current:id(script),span_count:spans.length,spans,exact_forward_inverse:true,executable_body_suffix_literal:true,scope:"Only fixed namespace and original source/artifact/object/evidence constants. All request, redirect, archive, process prohibition, resource, activation and frame bodies remain literal."}};
}