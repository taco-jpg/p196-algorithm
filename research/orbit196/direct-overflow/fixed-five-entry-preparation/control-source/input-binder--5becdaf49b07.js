return function bindWholeResult(A,D,H){
const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
function get(path){return path.split(".").reduce((v,k)=>v[k],A);}
if(D.schema!=="P196_QUEUE4_AUTHOR_ORIGINAL_RESULT_INPUT_JOIN_V1")throw Error("Original-result input join schema");
for(const[k,p]of Object.entries(D.before))if(!eq(H.pin(get(k).body),p))throw Error("Input join predecessor "+k);
if(!eq(H.pin(D.original_result.body),D.original_result.pin))throw Error("Original result whole identity");
const templates={stage:A.stage,activation:A.activation,review_contract:A.review_contract};
A.metadata_inputs.queue3_result=D.original_result;
const M=new Function(A.metadata_builder.body)()(A.metadata_inputs,H);
const B=new Function(A.hosted_builder.body)()(A.hosted_inputs,M,H,new Function(A.edit_helper.body)());
for(const k of ["provider_plan","selection","guard","config","input_map","overlays","specs"])A.metadata[k]=M[k];
for(const k of ["tests","tuple","plan","controller","workflow","delta"])A.hosted[k]=B[k];
if(!eq(H.pin(D.stage_builder.body),D.stage_builder.pin))throw Error("Stage builder identity");
Object.assign(A,new Function(D.stage_builder.body)()(M,B,templates,H));
for(const[k,p]of Object.entries(D.selected))if(!eq(H.pin(get(k).body),p))throw Error("Input join selected "+k);
return A;
};