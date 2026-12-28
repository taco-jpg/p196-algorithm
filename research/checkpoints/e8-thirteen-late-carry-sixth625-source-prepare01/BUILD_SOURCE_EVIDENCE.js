(function buildThirteenLateCarryEvidence(I,H,G){
const clone=v=>JSON.parse(JSON.stringify(v)), same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
for(const [key,item]of Object.entries(I.documents))if(!same(G.textPin(item.text),item.pin))throw Error("Document identity "+key);
const d=k=>JSON.parse(I.documents[k].text),p=k=>I.documents[k].pin;
const api=d("source_api"),peer=d("peer"),author=d("author"),custody=d("source_custody"),required=d("complete105");
if(!same(api.source,p("source"))||!same(peer.source,p("source"))||!same(peer.API,p("source_api"))||
peer.passed!==544||peer.failed!==0||!same(author.source,p("source"))||custody.source_status!=="SOURCE_ONLY_UNCOMPILED")throw Error("Current exact source authority");
if(!I.documents.adoption)throw Error("Final source adoption is required");
const adoption=d("adoption");
if(adoption.schema!=="p196.e8-thirteen-late-carry-root-source-adoption.v1"||
adoption.status!=="FULL_SOURCE_AUTHOR_AND_INDEPENDENT_REVIEW_CLOSED_UNCOMPILED"||
!same(adoption.source,p("source"))||!same(adoption.api,p("source_api"))||
!same(adoption.packet,p("source_packet"))||!same(adoption.dependencies,p("source_dependencies"))||
!same(adoption.required105,p("complete105"))||!same(adoption.author,p("author"))||
!same(adoption.custody,p("source_custody"))||!same(adoption.manifest,p("manifest"))||
!same(adoption.readbacks,p("readbacks"))||!same(adoption.author_handoff,p("source_handoff"))||
!same(adoption.independent_source_review,p("peer"))||adoption.passed!==74||adoption.failed!==0||
adoption.root_bindings.length!==74||!adoption.root_bindings.every(x=>x.pass===true)||
adoption.new_accepted_endpoints!==0||adoption.new_accepted_modules!==0||
adoption.source_freeze!==null||adoption.native_acceptance!==null)throw Error("Exact final root source adoption");
const docs={};
for(const key of ["adoption","root_checks","root_interface","author","manifest","readbacks",
"author_static_checks","author_canonical_checks","source_handoff","metadata_correction"])docs[key]=clone(I.documents[key]);
const capsule={schema:"p196.e8-thirteen-late-carry-exact-source-review-evidence.v1",
status:"ROOT_REVIEW_AND_FULL_SOURCE_AUTHOR_CUSTODY_BOUND_UNCOMPILED",
source:p("source"),review:p("peer"),documents:docs,independent_checks:544,author_static_checks:1966,
author_canonical_checks:1612,author_identity_checks:138,root_author_binding_checks:74,
compiler_calls:0,accepted_proof_replay:0,original_requests:0,opaque_body_reads:0,LOCAL_GET:0,refs:0,runtime:0,
qualification:"Independent mathematical/interface checks and complete source author checks remain separate counts. Historical pending-author status is qualified only by the final root adoption. No compiler acceptance is implied."};
const bindings=clone(I.baseline_bindings);
Object.assign(bindings,{schema:"p196.e8-thirteen-late-carry-actual-sixth625-input-bindings.v1",
complete105:p("complete105"),source_author_custody:p("source_custody"),source_author_manifest:p("manifest"),
source_review:p("peer"),source_root_adoption:p("adoption"),source_author_handoff:p("source_handoff"),
new_target:api.module,target:api.module,
source_author_qualification:"Full current source author custody is distinct from the independent root mathematical/interface review and final source-author adoption."});
delete bindings.source_peer_custody_locator;delete bindings.source_peer_custody_qualification;
const target=clone(I.target);
if(!same(target.imports,api.imports)||!same(target.endpoints,api.public_endpoint_names)||!same(target.options,api.options)||
!same(target.required_project_dependency_names,required.order.slice().sort()))throw Error("Target schema");
const artifacts={};for(const [key,value]of Object.entries({source_checks:capsule,input_bindings:bindings})){
const text=JSON.stringify(value,null,2)+"\n";artifacts[key]={text,pin:G.textPin(text),value};}
return{artifacts,target};
})
