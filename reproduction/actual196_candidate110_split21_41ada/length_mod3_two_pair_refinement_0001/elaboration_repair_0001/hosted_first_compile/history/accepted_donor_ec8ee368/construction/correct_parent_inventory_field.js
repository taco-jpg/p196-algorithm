function correctGenericLengthParentInventory(s,H){
 const out=JSON.parse(JSON.stringify(s)),f=out.files,o=out.objects,c=out.config,rows=[];
 const put=(path,value)=>{const raw=JSON.stringify(value,null,2)+"\n";o[path]=value;f[path]={raw,pin:H.pinText(raw)};};
 const inventory=JSON.parse(f["history/parent_source_inventory.json"].raw);inventory.commit=inventory.source_commit;
 put("history/parent_source_inventory.json",inventory);
 const plan=JSON.parse(f["plan.json"].raw),oldPlanPin=f["plan.json"].pin;
 plan.parent_source_inventory_sha256=f["history/parent_source_inventory.json"].pin.sha256;put("plan.json",plan);
 let text=f["run_first_compile.py"].raw,ops=[];
 for(const[label,from,to]of[["parent inventory dependent plan digest",oldPlanPin.sha256,f["plan.json"].pin.sha256],["nine parent-source description","Eleven exact published current mathematical-source custody inputs","Nine exact published current mathematical-source custody inputs"]]){
  const count=text.split(from).length-1;if(count!==1)throw Error("narrow parent inventory correction "+label);
  const before=H.pinText(text),at=text.indexOf(from),next=text.replace(from,to);if(next.slice(0,at)+from+next.slice(at+to.length)!==text)throw Error("inverse");
  ops.push({label,from,to,count,result_offsets:[at],before,after:H.pinText(next)});text=next;
 }
 f["run_first_compile.py"]={raw:text,pin:H.pinText(text)};
 out.derivations.find(x=>x.path==="run_first_compile.py").operations.push(...ops);
 const r=out.derivations.find(x=>x.path==="run_first_compile.py");Object.assign(r,{result:f["run_first_compile.py"].pin,operation_count:r.operations.length,substitutions:r.operations.reduce((n,x)=>n+x.count,0)});
 out.required_operations_fields.plan_sha256=f["plan.json"].pin.sha256;out.required_operations_fields.coordinator_sha256=f["run_first_compile.py"].pin.sha256;out.required_decoder_fields.plan_sha256=f["plan.json"].pin.sha256;
 const named=JSON.parse(f["metadata/named_dispatch_fields.json"].raw);for(const row of named.bindings)if(["plan.json","run_first_compile.py"].includes(row.path))row.identity=f[row.path].pin;put("metadata/named_dispatch_fields.json",named);
 const dispatch=JSON.parse(f["activation_dispatch_contract.json"].raw);dispatch.bindings=named.bindings;put("activation_dispatch_contract.json",dispatch);
 out.parent_inventory_correction={schema:"p196.generic_length.parent_inventory_field_correction.v1",one_metadata_commit_alias:true,genuine_commit:c.source_commit,coordinator_operations:ops,no_proof_or_validator_replay:true};
 return out;
}
return correctGenericLengthParentInventory;
