return async function assemble(getText,locators) {
 const A=JSON.parse(await getText(locators.first_api_input.git_blob));
 const B=JSON.parse(await getText(locators.fourth_contracts.git_blob));
 const fetch=async pin=>({body:await getText(pin.git_blob),pin});
 const first=A.modules.map(m=>({module:m.module,namespace:m.namespace,source:m.source,full:m.full,imported:m.imported,queries:m.ordered_queries,contracts:[...m.contracts.map(c=>({kind:"theorem",name:c.endpoint,short:c.name,header:c.header.replace(/^theorem\s+\S+\s*/,"")})),...m.predicates.map(c=>({kind:"definition",name:c.endpoint,short:c.name,header:c.header.replace(/^def\s+\S+\s*/,""),body:c.body}))]}));
 const second=[];for(const m of B.modules)second.push({module:m.module,namespace:m.module.slice(5),source:await fetch(m.source),full:await fetch(m.full),imported:await fetch(m.imported),queries:m.contracts.map(c=>c.name),contracts:m.contracts.map(c=>({...c,short:c.name.split(".").pop()}))});
 const plans=[];for(const p of locators.plans)plans.push({name:p.name,...await fetch(p.pin)});
 return{modules:first.concat(second),plans,apis:A.apis,oldR:A.old_r_source};
};