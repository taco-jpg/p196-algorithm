function compareEndpointQualifiedNames(endpointPlan, expected) {
  const actual=endpointPlan.endpoints.map(row=>row.qualified_name);
  return {name:"endpoint_plan_qualified_names",pass:JSON.stringify(actual)===JSON.stringify(expected),actual,expected};
}
return {compareEndpointQualifiedNames};
