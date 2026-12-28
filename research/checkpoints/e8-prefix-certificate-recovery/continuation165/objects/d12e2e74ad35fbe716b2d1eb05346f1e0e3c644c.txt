(function ReproduceSeventhPrepare02(inputs,texts,H,G){
 function txt(p){const t=texts[p.git_blob];if(typeof t!=="string"||["git_blob","sha256","bytes"].some(k=>G.textPin(t)[k]!==p[k]))throw Error("Full input identity "+p.git_blob);return t;}
 const value=(k,json=true)=>json?JSON.parse(txt(inputs.roles[k])):txt(inputs.roles[k]);
 const b={};for(const n of ["driver","workflow","outer","static","proof_plan","descriptor"])b[n]=value("baseline_"+n,!["driver","workflow"].includes(n));
 const c=value("config"),P=eval(value("python_literal_helper",false))(),gen=eval(value("generator",false)),extract=eval(value("declaration_extractor",false)),verify=eval(value("verifier",false));
 const a=gen(b,c,H,G,P);for(const n of ["driver","workflow","outer","static","proof_plan","descriptor"])a[n]=value("current_"+n,!["driver","workflow"].includes(n));
 const bundle={};for(const [k,p]of Object.entries(inputs.bundle))bundle[k]=txt(p);
 const e={baseline:b,current:a,config:c,source:value("source",false),source_api:value("source_api"),source_packet:value("source_packet"),source_dependencies:value("source_dependencies"),required105:value("required105"),actual_map:value("actual_map"),bundle_bodies:bundle,peer:value("peer"),peer_checks:value("peer_checks"),peer_whole:value("peer_whole"),peer_detached:value("peer_detached"),peer_custody:value("peer_custody"),author_custody:value("author_custody"),checkout_paths:value("checkout").paths,baseline_checkout:value("baseline_checkout").paths};
 return verify(e,H,G,P,gen,extract);
})