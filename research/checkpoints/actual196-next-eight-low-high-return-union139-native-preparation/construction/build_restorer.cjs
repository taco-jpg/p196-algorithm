"use strict";
module.exports=function buildReturnFrontierFiveRestorer(base,args){
 let text=base;const frames=[];
 const change=(id,before,after,count=1)=>{const n=text.split(before).length-1;if(n!==count)throw Error(id+": expected "+count+", got "+n);text=text.split(before).join(after);frames.push({id,before,after,count});};
 const line=(name,value)=>{const before=text.split("\n").find(x=>x.startsWith(name+" = "));if(!before)throw Error("missing "+name);change("header:"+name,before,name+" = "+value);};
 const modules=[
  "P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction",
  "P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming",
  "P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction",
  "P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier",
  "P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound"
 ];
 for(const key of ["planPin","baseUnionPin","completeUnionPin","casePin"])if(!args[key]&&!args.template)throw Error("Actual pin required: "+key);
 change("description","Restore one received accepted zero-arm incoming provider after the exact132 pipeline.","Restore five received accepted return-frontier providers after the exact133 pipeline.");
 line("MODULES","("+modules.map(JSON.stringify).join(", ")+")");
 line("MAX_OBJECT_BYTES",String(args.objectBytes));
 line("PLAN_PIN",args.planPin?JSON.stringify(args.planPin):"None");
 line("BASE_UNION_PIN",JSON.stringify(args.baseUnionPin));
 line("COMPLETE_UNION_PIN",args.completeUnionPin?JSON.stringify(args.completeUnionPin):"None");
 line("CASE_ORDER",'("run-52400079200",)');
 line("CASE_PINS",JSON.stringify({"run-52400079200":args.casePin}));
 line("CASE_MODULES",JSON.stringify({"run-52400079200":modules}));
 line("CASE_PURPOSES",JSON.stringify({"run-52400079200":args.purpose}));
 line("CASE_CONTEXT_COUNTS",JSON.stringify({"run-52400079200":133}));
 for(const [before,after]of [
  ["EXTRA_RECEIVED_ZERO_ARM_INCOMING","EXTRA_RECEIVED_RETURN_FRONTIER_FIVE"],
  ["VERIFIED_RECEIVED_ZERO_ARM_INCOMING","VERIFIED_RECEIVED_RETURN_FRONTIER_FIVE"],
  ["received_zero_arm_incoming","received_return_frontier_five"],
  ["zero_arm_incoming_received_member_validator","return_frontier_five_received_member_validator"],
  ["received-zero-arm-incoming-groups","received-return-frontier-five-groups"],
  ["p196-next-return-received-zero-arm-incoming-restoration-plan-v1","p196-next-return-received-return-frontier-five-restoration-plan-v1"]
 ]){const count=text.split(before).length-1;if(count)change("name:"+before,before,after,count);}
 change("pending-label","Actual received zero-arm incoming bindings pending","Actual received return-frontier five bindings pending");
 change("ready-label","Exact ready zero-arm incoming plan","Exact ready return-frontier five plan");
 change("selection-label","Fixed selected one and one group","Fixed selected five and one group");
 change("plan-counts",'plan["provider_count_before"] == 132 and plan["provider_count_after"] == 133 and\n        plan["source_object_files_before"] == 264 and plan["source_object_files_added"] == 2 and\n        plan["source_object_files_after"] == 266, "Exact132 plus1 restoration boundary"',
  'plan["provider_count_before"] == 133 and plan["provider_count_after"] == 138 and\n        plan["source_object_files_before"] == 266 and plan["source_object_files_added"] == 10 and\n        plan["source_object_files_after"] == 276, "Exact133 plus5 restoration boundary"');
 change("base-union-file",'union = read_pinned(here / "PROVIDER_UNION132.json", BASE_UNION_PIN)','union = read_pinned(here / "PROVIDER_UNION133.json", BASE_UNION_PIN)');
 change("complete-union-file",'complete = read_pinned(here / "PROVIDER_UNION133.json", COMPLETE_UNION_PIN)','complete = read_pinned(here / "PROVIDER_UNION138.json", COMPLETE_UNION_PIN)');
 change("base-counts",'union["provider_count"] == 132 and union["source_object_files"] == 264 and\n        len(union["providers"]) == 132, "Literal complete base132"',
  'union["provider_count"] == 133 and union["source_object_files"] == 266 and\n        len(union["providers"]) == 133, "Literal complete base133"');
 change("base-order",'len(by) == 132 and union["order"] == [row["module"] for row in union["providers"]], "Exact base132 order"',
  'len(by) == 133 and union["order"] == [row["module"] for row in union["providers"]], "Exact base133 order"');
 change("complete-counts",'complete["provider_count"] == 133 and complete["source_object_files"] == 266, "Complete133 counts"',
  'complete["provider_count"] == 138 and complete["source_object_files"] == 276, "Complete138 counts"');
 change("complete-unique-count",'len(complete_by) == len(complete["providers"]) == 133 and\n        complete["order"] == [row["module"] for row in complete["providers"]], "Unique complete133 rows"',
  'len(complete_by) == len(complete["providers"]) == 138 and\n        complete["order"] == [row["module"] for row in complete["providers"]], "Unique complete138 rows"');
 change("complete-membership","Exact complete133 membership","Exact complete138 membership");
 change("no-base-substitution","No base132 row substitution","No base133 row substitution");
 change("base-result",'base_result["status"] == "VERIFIED" and base_result["provider_count"] == 132 and\n        base_result["source_object_files"] == 264, "Base132 not restored"',
  'base_result["status"] == "VERIFIED" and base_result["provider_count"] == 133 and\n        base_result["source_object_files"] == 266, "Base133 not restored"');
 change("base-process-label","Base132 process boundary","Base133 process boundary");
 change("base-membership-label","Exact current132 membership","Exact current133 membership");
 change("base-import-label","Base132 direct import substitution","Base133 direct import substitution");
 change("base-pair-label","Current base132 source/object substitution","Current base133 source/object substitution");
 change("selected-count",'len(restored) == 1 and selected_members == 10, "Complete one provider selection"','len(restored) == 5 and selected_members == 38, "Complete five provider selection"');
 change("complete-available",'len(available) == 133, "Complete133 available set"','len(available) == 138, "Complete138 available set"');
 change("result-counts",'"base_provider_count": 132, "extra_provider_count": 1, "provider_count": 133','"base_provider_count": 133, "extra_provider_count": 5, "provider_count": 138');
 change("result-pair-count",'"source_object_files": 2, "selected_member_bytes": total','"source_object_files": 10, "selected_member_bytes": total');
 let inverse=text;for(const f of frames.slice().reverse()){const count=inverse.split(f.after).length-1;if(count!==f.count)throw Error("inverse ambiguity "+f.id);inverse=inverse.split(f.after).join(f.before);}
 if(inverse!==base)throw Error("whole restorer inverse");
 return{text,frames};
};
