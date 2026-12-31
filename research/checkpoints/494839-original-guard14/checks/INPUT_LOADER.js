async function loadGuard14StaticInputs(R,readText,H){
const cache=new Map();
async function raw(pin){const p={git_blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256};if(!cache.has(p.git_blob)){const t=await readText(p);if(!H.equal(H.textPin(t),p))throw Error("Exact input hash mismatch "+p.git_blob);cache.set(p.git_blob,t);}return cache.get(p.git_blob);}
async function json(pin){return JSON.parse(await raw(pin));}
const C={};for(const[k,p]of Object.entries(R.json))C[k]=await json(p);for(const[k,p]of Object.entries(R.raw))C[k]=await raw(p);
C.priorProviderRows=(await json(R.prior_graph)).providers;C.pins=R.pins;C.texts={};for(const p of R.texts)C.texts[p.git_blob]=await raw(p);
C.subjects=[];for(const s of R.subjects)C.subjects.push({source:await raw(s.source),driver:await raw(s.driver),api:await json(s.api),peer:await json(s.peer),driverPeer:await json(s.driverPeer)});
C.inverses={};for(const[k,p]of Object.entries(R.inverses))C.inverses[k]=await json(p);
const F={authorAuthority:await raw(R.json.authority),frozenAuthority:await raw(R.freeze.authority),authorController:await raw(R.raw.controller),frozenController:await raw(R.freeze.controller),authorWorkflow:await raw(R.raw.workflow),frozenWorkflow:await raw(R.freeze.workflow),inverse:await json(R.freeze.inverse),authorAuthorityPin:R.json.authority,authorControllerPin:R.raw.controller,authorWorkflowPin:R.raw.workflow,frozenAuthorityPin:R.freeze.authority,frozenControllerPin:R.freeze.controller,frozenWorkflowPin:R.freeze.workflow,manifestPin:R.json.manifest,selectionPin:R.json.selection,interfacePin:R.json.interface};
return{C,F,unique_text_inputs:cache.size};
}
