function resolveGeneric16Repair1RoleSelector(state){
 const contract=JSON.parse(state.files['owned_decoder/binding_contract.json'].raw);
 const projection=JSON.parse(state.files['owned_decoder/role_projection.json'].raw);
 const actual=contract.roles,expected=projection.roles.map(r=>({role:r.role,javascript_path_expression:r.javascript_expression}));
 const check={id:'decoder.roles_current_same.project_actual_schema',pass:JSON.stringify(actual)===JSON.stringify(expected),actual,expected};
 return {schema:'p196.generic16.repair1.role_selector_resolution.v1',resolves:'decoder.roles_current_same',reason:'The contract uses a two-field role/path-expression projection; the richer role table also carries index, Python expression/root and expected path. The failed comparison compared unlike schemas. Compare the exact common role and JavaScript expression fields in order.',source_changes:0,passed_checks_replayed:0,checks:[check],passed:check.pass?1:0,failed:check.pass?[]:[check]};
}