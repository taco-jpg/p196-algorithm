
const H=(new Function(I.integrity))();const deltas={controller:[],tests:[],workflow:[]};
function adapt(key,s){
 function change(before,after,n){
  const count=s.split(before).length-1;if(count===0||(n!==undefined&&count!==n))throw Error(key+" missing/count "+before);
  s=s.split(before).join(after);deltas[key].push({before,after,count});
 }
 function optional(before,after){if(s.includes(before))change(before,after);}
 optional("45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e","e44680771ef84e9ac21ff60c273bb7a34bcef429");
 optional("BHighCarryShortBlock","EighthBoundaryTrace");
 change("45bbb6","e44680");optional("45BBB6","E44680");
 change("high_block_firstentry","trace_firstentry");
 if(key==="controller"){
  change("be9721c392b7c2d93644c5f4885b4d36d86fc38e",H.pin(I.mathPlan).git_blob,1);
  change(s.match(/^PLAN_PIN=.+$/m)[0],"PLAN_PIN=None",1);
  change("HIGH_BLOCK","TRACE");
  change("==[1,0,2,1]","==[6,0,12,6]",2);
  change("len(rows)==111","len(rows)==113",1);
  change('len(guard_preview["post_basis_entries"])==6','len(guard_preview["post_basis_entries"])==7',1);
  change('guard_preview["post_basis_entries"][2]["pin"]==P["preceding6f47"]["consumption"]["pin"],','guard_preview["post_basis_entries"][2]["pin"]==P["preceding6f47"]["consumption"]["pin"] and\n             guard_preview["post_basis_entries"][6]["pin"]==P["additional_actual_entries"][3]["consumption"]["pin"],',1);
 } else if(key==="tests"){
  change("high_block_hosted_under_test","trace_hosted_under_test",1);
  change("HIGH_BLOCK","TRACE");
  change("exact111","exact113",1);change('len(p["fresh"]["files"]),111','len(p["fresh"]["files"]),113',1);
  change("],[1,2,1])","],[6,12,6])",1);
  change("],[1,0,1])","],[4,2,6])",1);
  change("high_provider_input_validation","trace_provider_input_validation",1);
 } else if(key==="workflow"){
  change(s.match(/^\s+CONTROLLER_PIN=.+$/m)[0],"          CONTROLLER_PIN=None",1);
 }
 return s;
}
return {controller:adapt("controller",I.controller),tests:adapt("tests",I.tests),workflow:adapt("workflow",I.workflow),deltas};
