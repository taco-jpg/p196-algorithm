function verifyMetadataBindings(input,metadata,result) {
 const checks=[];
 const check=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const original=JSON.parse(input.inputs["baseline_ORIGINAL_GIT_BINDINGS.json"].content);
 check("old tree complete",metadata.old_original_members_tree.truncated===false);
 for(const g of original.grafts){
  const e=g.path.startsWith("original-members/")?metadata.old_original_members_tree.tree.find(x=>x.path===g.path.slice("original-members/".length)):metadata.base_directory.find(x=>x.name===g.path);
  check("old inherited Git metadata "+g.path,!!e&&e.sha===g.git_blob&&e.size===g.bytes);
 }
 check("new original metadata complete",metadata.ninefour_members_tree.truncated===false);
 const spec=result.additional.modules[result.additional.modules.length-1];
 for(const g of spec.members){
  const e=metadata.ninefour_members_tree.tree.find(x=>x.path===g.member);
  check("new original Git metadata "+g.member,!!e&&e.type==="blob"&&e.sha===g.git_blob&&e.size===g.bytes);
 }
 for(const role of ["file_manifest","transport_receipt"]){
  const g=spec[role],name=g.path.split("/").pop(),e=metadata.ninefour_carrier_directory.find(x=>x.name===name);
  check("carrier evidence metadata "+name,!!e&&e.sha===g.git_blob&&e.size===g.bytes);
 }
 const expectedBaseFiles={"prepare_affine_nine_consumers_gate.py":"controller","research-serotine95-affine-nine-consumers.yml.txt":"workflow","restore_original_members.py":"restorer","ADDITIONAL_ORIGINAL_IMPORTS.json":"additional","ORIGINAL_GIT_BINDINGS.json":"baseline_ORIGINAL_GIT_BINDINGS.json","original_provider.py":"baseline_original_provider.py","INTAKE.json":"baseline_INTAKE.json"};
 for(const [name,key] of Object.entries(expectedBaseFiles)){
  const e=metadata.base_directory.find(x=>x.name===name),p=input.inputs[key].pin;
  check("inactive base retains executed input "+name,!!e&&e.sha===p.git_blob&&e.size===p.bytes);
 }
 return checks;
}
