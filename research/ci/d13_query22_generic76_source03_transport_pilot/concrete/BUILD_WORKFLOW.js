function buildTransportWorkflow(manifestPin) {
  const H=eval("("+load("packet:LOW_MEMORY_SHA256_SOURCE")+")");
  const G=eval("("+load("packet:LOW_MEMORY_GIT_SHA1_SOURCE")+")");
  const config=load("g76s3:CONFIG"), controls=load("g76s3:PLAN_DRAFT").controls;
  const gateDelta=load("g76s3:PLAN_DRAFT").deltas.gate;
  const baseline=load("hc3:BASE_WORKFLOW_text");
  let current=baseline; const regions=[];
  function once(oldText,newText,label){
    const index=current.indexOf(oldText);
    if(index<0 || current.indexOf(oldText,index+oldText.length)>=0) throw Error("Expected one region: "+label);
    current=current.slice(0,index)+newText+current.slice(index+oldText.length);
    regions.push({index,old:oldText,new:newText,label});
  }
  function all(oldText,newText,label){
    let count=0;
    while(current.includes(oldText)){
      const index=current.indexOf(oldText);
      current=current.slice(0,index)+newText+current.slice(index+oldText.length);
      regions.push({index,old:oldText,new:newText,label:label+" "+(++count)});
      if(count>100) throw Error("Replacement count");
    }
    if(!count) throw Error("Absent region: "+label);
  }
  const indent=s=>s.replace(/\n$/,"").split("\n").map(x=>"          "+x).join("\n");
  once(indent(load("hc3:BASE_CHECKOUT_text")),indent(load("g76s3:CHECKOUT_text")),"whole embedded exact checkout");
  once(indent(load("g76s3:BASE_PREFLIGHT_text")),indent(load("g76s3:RECOVERED_PROGRAM:publication_preflight_text")),"whole embedded exact publication preflight");
  all("research/ci/d13_query22_second_placement_half_cycle_source02_pilot",config.package,"current package");
  all("d13-query22-second-placement-half-cycle-source02-pilot",config.output_prefix,"current branch/output identity");
  once("f55ee730476cf986459ec9e0e72ce6481a882e05e704864d3cf2a843e9277e17",load("g76s3:CALLER_pin").sha256,"current caller SHA256");
  once("223223a1a9862c30c2f425e87554fdad2052544fa256e52a05cce9213b270e96",load("g76s3:ENVELOPE_pin").sha256,"current envelope SHA256");
  once("33bfd0d88425204412805091acda75252c13dda2c0c4b62e183834eb7accc6e8",manifestPin.sha256,"current sparse manifest SHA256");
  once("90d327562137ec7a4150a2fb37b1682ae77cb7a7167b04f1c2618fd28d6cdbd8",load("g76s3:CHECKOUT_pin").sha256,"current checkout SHA256");
  once("af378990586ecefe1214c9c34c3f91bf5978bcd287fc6efcb28556154048b7a3",controls.report.sha256,"current report helper SHA256");
  once("12bfe967c96ca14b13d7faca6fa083fec766a85d0e59cf3583b122fe705d88b4",controls.publisher.sha256,"current publisher SHA256");
  const oldGate='assert digest(root/"deltas/gate.json")=="1a1d3d210a5ce0e0484a55f6ed0df855d728f74bf79a1095dc78081990488cc9"';
  const relativeGate=gateDelta.path.slice(config.package.length+1);
  once(oldGate,'assert digest(root/'+JSON.stringify(relativeGate)+')=='+JSON.stringify(gateDelta.sha256),"current gate identity-successor delta path and hash");
  let forward=baseline;
  for(const r of regions){
    if(forward.slice(r.index,r.index+r.old.length)!==r.old)throw Error("Forward region mismatch");
    forward=forward.slice(0,r.index)+r.new+forward.slice(r.index+r.old.length);
  }
  if(forward!==current)throw Error("Whole forward mismatch");
  let inverse=current;
  for(const r of [...regions].reverse()){
    if(inverse.slice(r.index,r.index+r.new.length)!==r.new)throw Error("Inverse region mismatch");
    inverse=inverse.slice(0,r.index)+r.old+inverse.slice(r.index+r.new.length);
  }
  if(inverse!==baseline)throw Error("Whole inverse mismatch");
  if(!current.includes(indent(load("g76s3:CHECKOUT_text")))||!current.includes(indent(load("g76s3:RECOVERED_PROGRAM:publication_preflight_text"))))throw Error("Embedded script mismatch");
  const baselinePin=load("hc3:BASE_WORKFLOW_pin")||{blob:G(baseline),...H(baseline),path:".github/workflows/research-d13-query22-second-placement-half-cycle-source02-pilot-ci.yml"};
  const currentPin={blob:G(current),...H(current),path:config.workflow};
  return {raw:current,pin:currentPin,delta:{schema:"p196.complete-program-sequential-regions.v1",role:"workflow",index_unit:"UTF16_CODE_UNIT_SEQUENTIAL_FORWARD",baseline:baselinePin,current:currentPin,regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,body_execution:false}};
}
