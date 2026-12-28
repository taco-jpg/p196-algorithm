"use strict";
module.exports=function buildZeroArmRestorer(base,args){
  let text=base;const frames=[];
  const change=(id,before,after,count=1)=>{const n=text.split(before).length-1;if(n!==count)throw Error(id+": expected "+count+", got "+n);text=text.split(before).join(after);frames.push({id,before,after,count});};
  const line=(name,value)=>{const before=text.split("\n").find(x=>x.startsWith(name+" = "));if(!before)throw Error("missing "+name);change(name,before,name+" = "+value);};
  change("description","Restore three received accepted upper/fourth providers after the exact129 pipeline.","Restore one received accepted zero-arm incoming provider after the exact132 pipeline.");
  line("MODULES",'("P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions",)');
  line("MAX_OBJECT_BYTES",String(args.objectBytes));
  line("PLAN_PIN",args.planPin?JSON.stringify(args.planPin):"None");
  line("BASE_UNION_PIN",JSON.stringify(args.baseUnionPin));
  line("COMPLETE_UNION_PIN",args.completeUnionPin?JSON.stringify(args.completeUnionPin):"None");
  line("CASE_ORDER",'("run-52385031878",)');
  line("CASE_PINS",JSON.stringify({"run-52385031878":args.casePin}));
  line("CASE_MODULES",JSON.stringify({"run-52385031878":["P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"]}));
  line("CASE_PURPOSES",JSON.stringify({"run-52385031878":args.purpose}));
  line("CASE_CONTEXT_COUNTS",JSON.stringify({"run-52385031878":132}));
  const terms=[
    ["EXTRA_RECEIVED_UPPER_FOURTH_THREE","EXTRA_RECEIVED_ZERO_ARM_INCOMING"],
    ["VERIFIED_RECEIVED_UPPER_FOURTH_THREE","VERIFIED_RECEIVED_ZERO_ARM_INCOMING"],
    ["received_upper_fourth_three","received_zero_arm_incoming"],
    ["upper_fourth_three_received_member_validator","zero_arm_incoming_received_member_validator"],
    ["received-upper-fourth-groups","received-zero-arm-incoming-groups"],
    ["p196-next-return-received-upper-fourth-three-restoration-plan-v1","p196-next-return-received-zero-arm-incoming-restoration-plan-v1"]
  ];
  for(const [before,after] of terms){const count=text.split(before).length-1;if(count)change("name:"+before,before,after,count);}
  change("pending-label","Actual received upper-fourth-three bindings pending","Actual received zero-arm incoming bindings pending");
  change("ready-label","Exact ready upper-fourth-three plan","Exact ready zero-arm incoming plan");
  change("selected-label","Fixed selected three and one group","Fixed selected one and one group");
  change("plan-counts",'plan["provider_count_before"] == 129 and plan["provider_count_after"] == 132 and\n        plan["source_object_files_before"] == 258 and plan["source_object_files_added"] == 6 and\n        plan["source_object_files_after"] == 264, "Exact129 plus3 restoration boundary"',
    'plan["provider_count_before"] == 132 and plan["provider_count_after"] == 133 and\n        plan["source_object_files_before"] == 264 and plan["source_object_files_added"] == 2 and\n        plan["source_object_files_after"] == 266, "Exact132 plus1 restoration boundary"');
  change("base-union-file",'union = read_pinned(here / "PROVIDER_UNION129.json", BASE_UNION_PIN)','union = read_pinned(here / "PROVIDER_UNION132.json", BASE_UNION_PIN)');
  change("complete-union-file",'complete = read_pinned(here / "PROVIDER_UNION132.json", COMPLETE_UNION_PIN)','complete = read_pinned(here / "PROVIDER_UNION133.json", COMPLETE_UNION_PIN)');
  change("base-union-counts",'union["provider_count"] == 129 and union["source_object_files"] == 258 and\n        len(union["providers"]) == 129, "Literal complete base129"',
    'union["provider_count"] == 132 and union["source_object_files"] == 264 and\n        len(union["providers"]) == 132, "Literal complete base132"');
  change("base-order-count",'len(by) == 129 and union["order"] == [row["module"] for row in union["providers"]], "Exact base129 order"',
    'len(by) == 132 and union["order"] == [row["module"] for row in union["providers"]], "Exact base132 order"');
  change("complete-counts",'complete["provider_count"] == 132 and complete["source_object_files"] == 264, "Complete132 counts"',
    'complete["provider_count"] == 133 and complete["source_object_files"] == 266, "Complete133 counts"');
  change("complete-unique-count",'len(complete_by) == len(complete["providers"]) == 132 and\n        complete["order"] == [row["module"] for row in complete["providers"]], "Unique complete132 rows"',
    'len(complete_by) == len(complete["providers"]) == 133 and\n        complete["order"] == [row["module"] for row in complete["providers"]], "Unique complete133 rows"');
  change("complete-membership-label","Exact complete129 membership","Exact complete133 membership");
  change("base-no-substitution-label","No base129 row substitution","No base132 row substitution");
  change("base-result-counts",'base_result["status"] == "VERIFIED" and base_result["provider_count"] == 129 and\n        base_result["source_object_files"] == 258, "Base129 not restored"',
    'base_result["status"] == "VERIFIED" and base_result["provider_count"] == 132 and\n        base_result["source_object_files"] == 264, "Base132 not restored"');
  change("base-process-label","Base129 process boundary","Base132 process boundary");
  change("base-membership-label","Exact current129 membership","Exact current132 membership");
  change("base-import-label","Base129 direct import substitution","Base132 direct import substitution");
  change("base-pair-label","Current base129 source/object substitution","Current base132 source/object substitution");
  change("complete-selection-count",'len(restored) == 3 and selected_members == 24, "Complete three provider selection"',
    'len(restored) == 1 and selected_members == 10, "Complete one provider selection"');
  change("complete-available-count",'len(available) == 132, "Complete132 available set"','len(available) == 133, "Complete133 available set"');
  change("result-provider-counts",'"base_provider_count": 129, "extra_provider_count": 3, "provider_count": 132',
    '"base_provider_count": 132, "extra_provider_count": 1, "provider_count": 133');
  change("result-pair-count",'"source_object_files": 6, "selected_member_bytes": total',
    '"source_object_files": 2, "selected_member_bytes": total');
  let inverse=text;for(const f of frames.slice().reverse()){if(inverse.split(f.after).length-1!==f.count)throw Error("inverse ambiguity "+f.id);inverse=inverse.split(f.after).join(f.before);}
  if(inverse!==base)throw Error("whole restorer inverse");
  return{text,frames};
};
