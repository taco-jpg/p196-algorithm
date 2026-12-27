function transformCopy367(old, specSha){
 const changes=[];
 const replacements=[
 ["17998016122","18000213586"],["1297076255","1307091228"],["1d685d8845f19f739ae309a20fb246633896503ffedfd8c7a5b92817b1478ec2","010b76c9da22cde4309433da1e625353ae8859c83fb9b0e97581363eec94dd8b"],
 ["07540acc132a152ed388efd472e44956fcaef6e109df93e49ad7030b4e576503","4f3e5cf998df105e99a586de46b41a649bc4590d03549433625e3faef177b275"],
 ["bfcdb517f41ae45b40ea04bbe4ea07a876d1cf764c095ed96fc73857953e31b5",specSha],
 ["7b7c332aa371eb9c4b61ef61a83762655adf5d4d","37ff4eac1080b29101193253c20c4deff24bf802"],
 ["63d1cb75f7a59209511217af8b52538ecff2fa3d","6ac18329d0b6f77716dade4d2b4394381b0bb455"],
 ["cb7df3e4ea790f7da509721832cd58d9061cf16c","d92348828b2af3eeae2bf66fec21165aa24b6145"],
 ["52164235060","52171748365"],["161304017016","161328225335"],
 ["297440013","304191108"],["857856591","864607686"],["293945509","297440013"],
 ["Original651","Original652"],["ORIGINAL651","ORIGINAL652"],["original651","original652"],["copy651","copy652"],["native651","native652"],
 ["Original650","Original651"],["ORIGINAL650","ORIGINAL651"],["original650","original651"],
 ["SELECTED362","SELECTED367"],["selected362","selected367"],["accepted362","accepted367"],
 ["SELECTED360","SELECTED362"],["selected360","selected362"],["copy360","copy362"],
 ["core695","core700"],["current695","current700"],["accepted695","accepted700"],["Published695","Published700"],
 ["core693","core695"],["Root162","Root166"],["All693","All695"],["all360","all362"],
 ["stage360","stage362"],["staged360","staged362"],["staging360","staging362"],
 ["Exact362","Exact367"],["selected360","selected362"],["prior360","prior362"],["executed360","executed362"],
 ["PASS_TWO_SUCCESS_PREFIX_ONLY","PASS_FIVE_SUCCESS_PREFIX_ONLY"],["ACCEPTED_EXACT_TWO_ORIGINAL_PREFIX_MODULES_ONLY","ACCEPTED_EXACT_FIVE_ORIGINAL_PREFIX_MODULES_ONLY"]
 ];
 const unique=new Map(replacements);
 const escaped=[...unique.keys()].sort((a,b)=>b.length-a.length).map(s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"));
 let current=old.replace(new RegExp(escaped.join("|"),"g"),m=>unique.get(m));
 changes.push({kind:"simultaneous_literal_transport_tokens",replacements:[...unique.entries()],before:old,after:current});
 const numMap={"695":"700","693":"695","694":"696","696":"701","360":"362","362":"367","724":"734","725":"735","720":"724","50":"98","210":"195","29":"24"};
 let before=current;current=current.replace(/\b(?:695|693|694|696|360|362|724|725|720|50|210|29)\b/g,m=>numMap[m]);
 changes.push({kind:"simultaneous_exact_numeric_literals",replacements:numMap,before,after:current});
 function change(from,to,n=1){const count=current.split(from).length-1;if(count!==n)throw Error("expected "+n+" actual "+count+" for "+from);const b=current;current=current.split(from).join(to);changes.push({kind:"exact_schema_or_prefix_adapter",from,to,count:n,before_identity:null});}
 change('root_intake["admitted_count"] == 2','root_intake["admitted_count"] == 5');
 change('core["new_original_success_prefix_count"] == 2','core["new_original_success_prefix_count"] == 5');
 change('len(originals) == len(root_intake["admitted"]) == 2','len(originals) == len(root_intake["admitted"]) == 5');
 change('originals == batch["completed_targets"] and len(originals) == 2','originals == batch["completed_targets"] and len(originals) == 5');
 change('list(range(1, 3))','list(range(1, 6))');
 change('plan["targets"][:2]','plan["targets"][:5]');
 change('batch["builder_call_attempts"] == 3','batch["builder_call_attempts"] == 6');
 change('len(plan["targets"]) == 32','len(plan["targets"]) == 30');
 change('"Original32 plan, catalog and closure scope"','"Original30 plan, catalog and closure scope"');
 change('all362_and32_sources_tools_and_verified_prefix_unchanged','all362_and30_sources_tools_and_verified_prefix_unchanged');
 change('original652_failed3_builder_receipt.json','original652_failed6_builder_receipt.json');
 change('failed["position"] == 3','failed["position"] == 6');
 change('root_intake["failed"]["position"] == 3','root_intake["failed"]["position"] == 6');
 change('plan["targets"][2]','plan["targets"][5]',2);
 change('plan["targets"][:3]','plan["targets"][:6]');
 change('plan["targets"][3:]','plan["targets"][6:]');
 change('plan["targets"][2:]','plan["targets"][5:]');
 change('"Preserved failed third target and29 unattempted targets"','"Preserved failed sixth target and24 unattempted targets"');
 change('"Published two admitted original tuples"','"Published five admitted original tuples"');
 change('"Exact admitted two-prefix metadata"','"Exact admitted five-prefix metadata"');
 change('"ORIGINAL652_ACCEPTED_SUCCESS_PREFIX": 2','"ORIGINAL652_ACCEPTED_SUCCESS_PREFIX": 5');
 change('"p196-native652-current700-accepted-closure/v1"','"p196-current700-accepted-closure367/v1"');
 change('original_closure["schema"] == "P196_NATIVE651_ORIGINAL_CLOSED"','original_closure["schema"] == "p196-original652-closed-once/v1"');
 change('original_closure["status"] == "CLOSED_ONE_ORIGINAL_ACQUISITION_COMPLETE"','original_closure["status"] == "ORIGINAL_RETAINED_ENDPOINT_CLOSED_FOREVER"');
 change('original_closure["attempt"], original_closure["candidate"]','original_closure["run_attempt"], original_closure["candidate_commit"]');
 change('spec["input_pins"]["root_authority/original652_original_closure.json"]["git_blob"]','spec["input_pins"]["root_authority/original652_original_closure.json"]');
 change('artifact == acceptance["original_artifact"] == root_authority["artifact"] ==\n            original_closure["artifact"]','artifact == acceptance["original_artifact"] == root_authority["artifact"]');
 change('            "Accepted artifact metadata differs")','            "Accepted artifact metadata differs")\n    require(original_closure["original_tool_response"] == root_authority["original_tool_response"] and\n            original_closure["intent"] == spec["input_pins"]["root_authority/original652_intent.json"] and\n            original_closure["all_earlier_original_endpoints_closed"] is True,\n            "Saved652 closure and original identity, without adding an absent artifact field")');
 change('core["new_original_batch_receipt_scope"] == "SAVED_TERMINAL_CONSOLE_PROJECTION"','core["new_original_batch_receipt_scope"] == "EXACT_CONSOLE_PROJECTION_RAW_ARTIFACT_RESULT_DECLARED_HASH_RETAINED_SEPARATELY"');
 change('"Exact current362 closure"','"Exact current367 closure"');
 return {source:current,changes};
}
