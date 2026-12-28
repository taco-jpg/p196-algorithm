function checkSevenMidpointCommonSetup433(I) {
 const get=r=>I.pool[I.roles[r]].body;
 const M=JSON.parse(get("map"));
 const observation={name:"generic common setup literal",pass:get("source").includes(M.generic_common_prefix)&&get("eight_source").includes(M.generic_common_prefix)};
 return {schema:"p196.zero-ten-seven-midpoint.independent433.focused-result.v1",status:observation.pass?"PASS":"FAIL",total:1,passed:observation.pass?1:0,failed:observation.pass?[]:[observation],observations:[observation],original_input:I.original_input,source:I.pool[I.roles.source].record,donor:I.pool[I.roles.eight_source].record,whole_checker_replay:0,selected_source_changes:0,native:0,author_or_ancestor_gate_replay:0};
}
