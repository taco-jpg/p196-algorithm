function checkActualRX9EAFPartCountMetadata433(I){
 const check={name:"author input is assembly-only",pass:I.author_input_transport.standalone_blob===false&&I.author_input_transport.parts===16,detail:{standalone_blob:I.author_input_transport.standalone_blob,part_count:I.author_input_transport.parts,part_count_type:typeof I.author_input_transport.parts}};
 return {schema:"p196-currentgaps433-actual-rx9-eaf-focused-metadata-check-v1",status:check.pass?"PASS_SINGLE_CORRECTED_METADATA_PREDICATE":"FAIL_SINGLE_CORRECTED_METADATA_PREDICATE",checks:[check],check_count:1,passed:check.pass?1:0,failed:check.pass?[]:[check],invocations:1,whole_comparison_replay:0,source_changes:0,operations:{lean:0,native:0,finite_search:0,ancestor_gate_replay:0}};
}
