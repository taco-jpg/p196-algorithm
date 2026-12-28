(function AssembleQ13Preparation(index,bodies,H,G){
const body=pin=>{const b=bodies[pin.git_blob];if(!b)throw Error("Missing ordinary body "+pin.git_blob);if(JSON.stringify(H.canon(G.textPin(b.text)))!==JSON.stringify(H.canon(pin)))throw Error("Body identity "+pin.git_blob);return b;};
const text=pin=>body(pin).text,obj=pin=>JSON.parse(text(pin));
const config=obj(index.config),sourceDocuments=Object.fromEntries(Object.entries(index.source_documents).map(([key,pin])=>[key,body(pin)]));
const E={documents:sourceDocuments,baseline_bindings:obj(index.baseline.bindings),target:config.target};
const evidence=eval(text(index.generators.evidence))(E,H,G);
const pins={source:sourceDocuments.source.pin,source_packet:sourceDocuments.source_packet.pin,source_api:sourceDocuments.source_api.pin,
source_dependencies:sourceDocuments.source_dependencies.pin,peer:sourceDocuments.peer.pin,source_checks:evidence.artifacts.source_checks.pin,
source_custody:sourceDocuments.source_custody.pin,complete105:sourceDocuments.complete105.pin,input_bindings:evidence.artifacts.input_bindings.pin,
source_manifest:sourceDocuments.manifest.pin,source_handoff:sourceDocuments.source_handoff.pin,source_adoption:sourceDocuments.adoption.pin};
const base={};
for(const [key,role]of [["descriptor","descriptor"],["outer","outer"],["plan","proof_plan"],["static","static"]])base[key]=obj(index.baseline[role]);
for(const key of ["driver","guard","workflow"])base[key]=text(index.baseline[key]);
const I={names:config.names,namespace_groups:config.namespace_groups,pins,target:config.target,required_names:config.required_names,
baseline:base,current_guard:text(index.current.guard),
baseline_pins:Object.fromEntries(["descriptor","outer","proof_plan","static","driver","guard","workflow"].map(key=>[key,index.baseline[key]]))};
const controls=eval(text(index.generators.control))(I,H,G,eval(text(index.utilities)));
return{config,evidence,controls,sourceDocuments};
})
