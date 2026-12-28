function prepareThirdDistinctPayloadCorrection(old,finding,H){
 const p=JSON.parse(JSON.stringify(old)),f=p.files,changed=[];
 const put=(path,raw)=>{f[path]={raw,pin:H.pinText(raw)};return f[path].pin;};
 const json=(path,data)=>put(path,JSON.stringify(data,null,2)+"\n");
 const once=(raw,from,to)=>{const count=raw.split(from).length-1;if(count!==1)throw Error("Expected exact single occurrence "+from);return raw.replace(from,to);};
 const mutate=(path,raw)=>{const before=old.files[path];f["history/THIRD156-OPS-C01/before/"+path]={pin:before.pin,existing_blob:true};const after=put(path,raw);changed.push({path,before:before.pin,after});return after;};
 f["history/THIRD156-OPS-C01/finding.json"]={raw:finding.raw,pin:finding.pin,existing_blob:true};
 const oldPlan=old.files["plan.json"],oldCoord=old.files["run_first_compile.py"];
 const planRaw=once(oldPlan.raw,'"distinct_payloads": 35','"distinct_payloads": 34');
 const planPin=mutate("plan.json",planRaw);
 const coordRaw=once(oldCoord.raw,oldPlan.pin.sha256,planPin.sha256);
 const coordPin=mutate("run_first_compile.py",coordRaw);
 for(const path of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){
  let raw=old.files[path].raw;
  for(const [a,b]of [[oldPlan.pin.sha256,planPin.sha256],[oldPlan.pin.git_blob,planPin.git_blob],[oldCoord.pin.sha256,coordPin.sha256],[oldCoord.pin.git_blob,coordPin.git_blob]])raw=once(raw,a,b);
  mutate(path,raw);
 }
 const ds=JSON.parse(old.files["derivation/programs/run_first_compile.py.json"].raw);
 const op={label:"THIRD156-OPS-C01 exact corrected plan identity",from:oldPlan.pin.sha256,to:planPin.sha256,count:1,result_offsets:[coordRaw.indexOf(planPin.sha256)],before:oldCoord.pin,after:coordPin};
 ds.operations.push(op);ds.result=coordPin;ds.correction_of_prior_current_packet={commit:"1436d0c955b4ceccc0b02a619cff94c626371424",finding:finding.pin,old_derivatives_adopted_without_replay:true};
 mutate("derivation/programs/run_first_compile.py.json",JSON.stringify(ds,null,2)+"\n");
 const all=JSON.parse(old.files["derivation/current_program_derivatives.json"].raw);
 all.programs=all.programs.map(x=>x.path==="run_first_compile.py"?ds:x);
 all.operations+=1;all.substitutions+=1;
 all.current_metadata_correction={id:"THIRD156-OPS-C01",previous_commit:"1436d0c955b4ceccc0b02a619cff94c626371424",new_operative_literal_changes:1,metadata_count_changes:1};
 mutate("derivation/current_program_derivatives.json",JSON.stringify(all,null,2)+"\n");
 for(const path of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])f["history/THIRD156-OPS-C01/before/"+path]={pin:old.files[path].pin,existing_blob:true};
 return{packet:p,changed,operation:op,plan:JSON.parse(planRaw),planPin,coordPin,source_and_other_programs_unchanged:true,subject_calls:0};
}
return prepareThirdDistinctPayloadCorrection;
