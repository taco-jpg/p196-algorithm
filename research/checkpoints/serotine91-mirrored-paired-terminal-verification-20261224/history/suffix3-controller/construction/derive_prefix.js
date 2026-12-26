function derivePhysical4PrefixAdapter(original) {
 const P=pinText,recipes=[];let raw=original;
 function edit(before,after,label,count=1){const n=raw.split(before).length-1;if(n!==count)throw Error(label+": expected "+count+", got "+n);const old=raw;raw=raw.split(before).join(after);recipes.push({label,count,before,after,input:P(old),output:P(raw)});}
 const rootStart=raw.indexOf("def _root_admission("),rootEnd=raw.indexOf("\ndef required_files(",rootStart);
 if(rootStart<0||rootEnd<0)throw Error("Root admission boundary missing");
 edit(raw.slice(rootStart,rootEnd),"def _root_admission(spec, raw_by_path, original_rows, original_results):\n    raise ValueError(\"PENDING_ACTUAL_ROOT_PHYSICAL4_R2_PREFIX1_ADMISSION\")\n\n","Root admission deliberately unresolved");
 for(const [before,after,label,count]of[
  ["Native15","Physical4 R2","original cohort label",4],
  ["old43","old3","original old-context label",5],
  ['ORIGINAL_HEAD = "5f4d64d5b56c921a2e21beba0ed86e087d231f70"','ORIGINAL_HEAD = "884f6d51c1f106dbb0c8ba17a7096813020dd21c"',"genuine original head",1],
  ['ORIGINAL_RUN = "51948832002"','ORIGINAL_RUN = "51965751021"',"genuine original run",1],
  ["ORIGINAL_JOB = 160615882341","ORIGINAL_JOB = 160668996244","genuine original job",1],
  ['ORIGINAL_CONTROL_SHA256 = "642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627"','ORIGINAL_CONTROL_SHA256 = "5bf729f115f638c8c420ff99ed9321b52dbb5fa70cd75d8602dc481984b4798c"',"genuine original prepared control",1],
  ["p196-native15-accepted-prefix14-copy-binding-v1","p196-physical4-r2-accepted-prefix1-copy-binding-v1","prefix schema",1],
  ["READY_WITH_ACTUAL_ROOT_ACCEPTED_PREFIX14","READY_WITH_ACTUAL_ROOT_ACCEPTED_PREFIX1","prefix readiness",1],
  ["len(rows) == 15","len(rows) == 4","original module count",1],
  ['sum(len(row["endpoints"]) for row in rows) == 19','sum(len(row["endpoints"]) for row in rows) == 8',"original endpoint total",1],
  ["complete original15/full19","complete original4/full8","original scope message",1],
  ['len(base_spec["dependencies"]) == 43','len(base_spec["dependencies"]) == 3',"original old count",1],
  ['base_context["semantic_old_count"] == 43','base_context["semantic_old_count"] == 3',"base validation count",1],
  ['rows[14]','rows[1]',"original failed module index",5],
  ['root["native_processes"] == 43','root["native_processes"] == 4',"actual attempted native count",1],
  ['len(accepted) == 14','len(accepted) == 1',"accepted prefix count",1],
  ['sum(item["full_type_examples"] for item in accepted) == 18','sum(item["full_type_examples"] for item in accepted) == 2',"accepted endpoint total",1],
  ["prefix14/full18","prefix1/full2","prefix scope message",1],
  ["rows[:14]","rows[:1]","exact original prefix",1],
  ['len(set(prefix_names)) == 14','len(set(prefix_names)) == 1',"prefix distinct count",1],
  ["Exact distinct original-prefix14 material set required","Exact distinct original-prefix1 material set required","prefix membership message",1],
  ["admitted prefix14","admitted prefix1","prefix dependency message",1],
  ['len(spec["modules"]) == 14','len(spec["modules"]) == 1',"prefix item count",1],
  ["Exactly fourteen prefix module bindings","Exactly one prefix module binding","binding count message",1],
  ['whole_parent_fifteen_gate.py','physical_four_gate.py',"actual original driver",1],
  ["r91-q5-whole-parent-fifteen-run/work","r91-mirrored-physical-four-run/work","actual original work",1],
  ['"original_batch_module_count": 15','"original_batch_module_count": 4',"dependency original module count",1],
  ['"original_batch_full_endpoint_count": 19','"original_batch_full_endpoint_count": 8',"dependency original endpoints",1],
  ['"original_accepted_prefix_count": 14','"original_accepted_prefix_count": 1',"dependency original prefix count",1],
  ['"original_context_count": 43 + index','"original_context_count": 3 + index',"original input-context size",1],
  ['failure["native_processes_total"] == 43','failure["native_processes_total"] == 4',"failed attempt count",1],
  ["Original final-target failure","Original second-target failure","failure message",1],
  ["ABSENT_FROM_ORIGINAL_ARCHIVE","ABSENT_FROM_ORIGINAL_EXPORT","actual export absence label",1],
  ["Original missing final object/replay/audit","Original missing second-module object/replay/audit","absence message",1],
  ["p196-native15-original-prefix14-validation-v1","p196-physical4-r2-original-prefix1-validation-v1","validation schema",1],
  ["EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX14_VALIDATED_NO_NATIVE","EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX1_VALIDATED_NO_NATIVE","validation status",2],
  ['"original_module_count": 15, "original_full_endpoint_count": 19','"original_module_count": 4, "original_full_endpoint_count": 8',"receipt original scope",1],
  ['"original_attempted_stages": 43','"original_attempted_stages": 4',"receipt attempted stages",1],
  ['"semantic_prefix_count": 14, "full_endpoint_count": 18','"semantic_prefix_count": 1, "full_endpoint_count": 2',"receipt prefix scope",1],
  ['"original_successful_stage_count": 42','"original_successful_stage_count": 3',"receipt prefix stages",1],
  ['"base_old_context": {"count": 43','"base_old_context": {"count": 3',"receipt base context",1],
  ["len(files) == 28","len(files) == 2","exact copied file count",1],
  ["Exactly twenty-eight prefix source/object copies","Exactly two prefix source/object copies","copy count message",1],
  ["p196-native15-original-prefix14-copy-receipt-v1","p196-physical4-r2-original-prefix1-copy-receipt-v1","copy schema",1],
  ['"semantic_old_module_count": 14, "copied_file_count": 28','"semantic_old_module_count": 1, "copied_file_count": 2',"copy receipt count",1]
 ])edit(before,after,label,count);
 return{raw,recipes};
}
