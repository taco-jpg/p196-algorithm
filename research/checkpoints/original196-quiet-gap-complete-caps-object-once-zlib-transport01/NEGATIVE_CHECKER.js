function checkCapZlibNegativeFixtures(B,H,U,check){
 const cases=[
 ["artifact",["artifact_id"],18478210712,"exact artifact"],
 ["object",["object","git_blob"],"0".repeat(40),"fixed exact object"],
 ["source",["source","git_blob"],"0".repeat(40),"fixed cap source"],
 ["adoption",["adoption","git_blob"],"0".repeat(40),"Root adoption pin"],
 ["output cap",["output_transport","maximum_payload_bytes"],4194305,"bounded ZLIB output"],
 ["member",["object_member"],"object/other.olean","exact source/object members"],
 ["codec",["output_transport","kind"],"RAW_GIT_BLOB","bounded ZLIB output"],
 ["false payload",["qualification","compressed_payload_identity"],{},"payload status honest"]];
 const gen=Function(B.generator.text+";return specializeObservationObjectTransport;")(),results=[];
 for(const[name,path,value,gate]of cases){
  const row=JSON.parse(B.row.text);let x=row;for(const p of path.slice(0,-1))x=x[p];x[path.at(-1)]=value;
  const current=gen(B.basis_controller.text,B.basis_workflow.text,JSON.parse(B.basis_manifest.text),row,H),bank={...B};
  const add=(k,s)=>{bank[k]={identity:H(s),text:s};};add("row",JSON.stringify(row,null,2)+"\n");
  add("controller",current.controller);add("workflow",current.workflow);add("manifest",JSON.stringify(current.manifest,null,2)+"\n");add("delta",JSON.stringify(current.delta,null,2)+"\n");
  let error="";try{check(bank,H,U);}catch(e){error=e.message;}
  if(!error.includes(gate))throw Error("Fixture "+name+" missed gate "+gate+": "+error);
  results.push({name,coherent_constants_manifest_delta_regenerated:true,rejected:true,gate:error});
 }
 return {schema:"P196_CAP_ZLIB_COHERENT_NEGATIVES_V1",count:results.length,rejected:results.length,cases:results};
}