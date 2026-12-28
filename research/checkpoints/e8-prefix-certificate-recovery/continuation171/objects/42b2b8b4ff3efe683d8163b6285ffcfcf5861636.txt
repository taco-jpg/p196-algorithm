(function assembleUpperTailSource02Checks(index,blobs,H,G){
const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
for(const entry of index.ordinary_inputs){const x=blobs[entry.pin.git_blob];if(!x||!same(G.textPin(x.text),entry.pin))throw Error("Input identity "+entry.pin.git_blob);}
const b=pin=>blobs[pin.git_blob], j=pin=>JSON.parse(b(pin).text), p=index.selected_pins;
const D=j(p.generator_inputs), R=eval(b(p.generator).text)(D,H,G,eval(b(index.utilities).text));
const EI=j(p.evidence_inputs), E=eval(b(p.evidence_generator).text)(EI,H,G), rb=j(p.root_binding),ct=j(p.checkout);
return{derivation:D,current:R,api:j(p.api),source_api:E.artifacts.source_api.value,
source_packet:E.artifacts.source_packet.value,peer:j(D.pins.peer),peer_checks:E.artifacts.source_checks.value,
utilities:b(index.utilities).text,generator:b(p.generator).text,evidence_generator:b(p.evidence_generator).text,
evidence_inputs:EI,selected_pins:p,blobs,author_custody:j(D.pins.peer_custody),
dependencies:E.artifacts.source_dependencies.value,required105:j(index.required105),actual_map:j(index.actual_map),
actual_receipt:j(index.actual_receipt),admission:j(index.admission),checkout:ct,
root_binding:{root:rb.root,nodes:Object.values(rb.nodes)},
current_files:ct.paths.filter(x=>x.source==="candidate_addition").map(x=>({role:x.role,path:x.path,mode:"100644",type:"blob",kind:"ORDINARY_TEXT",pin:{git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes}}))};
})