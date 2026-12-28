function deriveSeventhExecutables(input,G){
 const inv={schema:"p196.e8.seventh-carry625-native01.executable-derivation.v1",status:"SOURCE_ONLY_NOT_EXECUTED",files:{}};
 function replace(role,oldText,groups,expected){
  let text=oldText;const changes=[];
  for(const g of groups){const offsets=[];for(let i=text.indexOf(g.old);i>=0;i=text.indexOf(g.old,i+g.old.length))offsets.push(i);
   if(!g.old||!offsets.length||(g.count!==undefined&&offsets.length!==g.count))throw Error("literal count "+role+" "+g.name+" "+offsets.length);
   const before=G.textPin(text);text=text.split(g.old).join(g.new);
   changes.push({name:g.name,old:g.old,new:g.new,occurrences:offsets.length,offsets_utf16:offsets,before,after:G.textPin(text),reason:g.reason||"Exact current identity binding; no algorithm change."});
  }
  if(expected!==undefined&&text!==expected)throw Error("not exact selected helper "+role);
  inv.files[role]={before:G.textPin(oldText),after:G.textPin(text),groups:changes};return{text,pin:G.textPin(text)};
 }
 const b=input.base,c=input.current;
 const oldIntake=input.old_intake.sha256,newIntake=input.current_intake.sha256;
 const packer=replace("packer",b.packer.text,[{name:"required_current_result_controller",old:'RESULT_INTAKE = "'+oldIntake+'"',new:'RESULT_INTAKE = "'+newIntake+'"',count:1}]);
 const transport=replace("transport",b.transport.text,[{name:"selected_exact625_validator",old:oldIntake,new:newIntake,count:1}],c.transport.text);
 const ag=[];
 for(const k of ["ZIP_SHA","ZIP_BYTES","ZIP_GIT_BLOB","MANIFEST_SHA","MANIFEST_BYTES","PARTS_DIR","ARCHIVE_REL"]){
  const rx=new RegExp("^"+k+"=.*$","m");ag.push({name:k,old:b.assembler.text.match(rx)[0],new:c.assembler.text.match(rx)[0],count:1});
 }
 for(const [name,rx]of [["artifact_id",/assert m\['artifact_id'\]==\d+/],["original_crc32",/m\['original_crc32'\]==\d+/],["part_count",/assert len\(m\['parts'\]\)==\d+/],["receipt_part_count",/original_parts=\d+/]])
  ag.push({name,old:b.assembler.text.match(rx)[0],new:c.assembler.text.match(rx)[0],count:1});
 const assembler=replace("assembler",b.assembler.text,ag,c.assembler.text);
 const contract=input.contract,oldBlock=b.wrapper.text.match(/CROP_INPUT = \{[\s\S]*?\n\}/)[0];
 const newBlock='CROP_INPUT = {\n    "pairs": 625,\n    "source_plan_sha256": "'+contract.source_plan_sha256+'",\n    "intake_receipt_sha256": "'+contract.intake_receipt_sha256+'",\n    "modules_sha256": "'+contract.modules_sha256+'"\n}';
 const wg=[
  {name:"current_target_purpose",old:'"""Native invocation for PhaseNineFifth and two endpoints from the exact admitted Carry-on-Tail624 forest; all accepted modules are input only."""',new:'"""Native invocation for PhaseNineSeventh and two endpoints from the exact admitted Sixth-on-Carry625 forest; all accepted modules are input only."""',count:1},
  {name:"exact625_validator",old:'INTAKE = "'+oldIntake+'"',new:'INTAKE = "'+newIntake+'"',count:1},
  {name:"exact625_contract",old:oldBlock,new:newBlock,count:1},
  {name:"single_Seventh_target",old:"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",new:"P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile",count:1},
  {name:"current_outer_schema",old:"e8-hosted-native-fixed-carry624-phase-nine-fifth-wrapper-plan-v1",new:"e8-hosted-native-fixed-carry625-phase-nine-seventh-wrapper-plan-v1",count:1},
  {name:"exact625_pair_guard",old:'p["proof"]["accepted_input_pairs"] == 624',new:'p["proof"]["accepted_input_pairs"] == 625',count:1},
  {name:"exact625_transport_guard",old:b.transport.pin.sha256,new:transport.pin.sha256,count:1},
  {name:"current_loaded_module_label",old:"fixed_carry624_parent_recovered",new:"fixed_sixth_carry625_parent_recovered",count:1},
  {name:"exact_admitted_parent_plan_status",old:"ORIGINAL_CARRY08_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN",new:input.current_input_plan_status,count:1},
  {name:"current_native_run_prefix",old:"e8-native-fixed-carry624-",new:"e8-native-fixed-carry625-",count:2},
  {name:"exact625_result_packer_guard",old:b.packer.pin.sha256,new:packer.pin.sha256,count:1}
 ];
 const wrapper=replace("wrapper",b.wrapper.text,wg);
 return{controls:{wrapper,packer,transport,assembler,diagnostic:b.diagnostic},inverse:inv};
}
