return function(H,rawTree,U,INPUTraw,rawByRole){
"use strict";
const INPUT_PIN={"bytes":14590,"sha256":"9f91e7a3c6b93ef68ac81346dd3ac5404e03ed0949fdfd7be2e0e9d9cb987079","git_blob":"1ac595da9598d9cfb5521d97521609260bed38a6"};
const MAX=100663296,AGGREGATE=2147483648;
function need(v,label){if(!v)throw Error("current-origin53-caller: "+label);}
function same(a,b){return U.equal(a,b);}
function obj(v){return v!==null&&typeof v==="object"&&!Array.isArray(v);}
function keys(v,a){return obj(v)&&same(Object.keys(v).sort(),a.slice().sort());}
function exactPin(v){return keys(v,["bytes","sha256","git_blob"])&&Number.isSafeInteger(v.bytes)&&v.bytes>0&&v.bytes<=MAX&&/^[0-9a-f]{64}$/.test(v.sha256)&&/^[0-9a-f]{40}$/.test(v.git_blob);}
function whole(raw,p,label){need(typeof raw==="string"&&exactPin(p)&&same(H.pin(raw),p),label);return raw;}
function canonical(v){if(Array.isArray(v))return v.map(canonical);if(obj(v))return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
function encode(v){return JSON.stringify(canonical(v),null,2)+"\n";}
function parse(raw,max=MAX){need(typeof raw==="string"&&H.pin(raw).bytes<=max,"bounded JSON");return U.strictJSON(raw,max);}
function path(p){need(typeof p==="string"&&p&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(x=>x&&x!=="."&&x!==".."),"safe repository path");return p;}
function split(p){const i=p.lastIndexOf("/");return i<0?["",p]:[p.slice(0,i),p.slice(i+1)];}
function build(rows){
 const dirs=new Map([["",new Map()]]);
 for(const [p,r]of Object.entries(rows)){
  path(p);need(keys(r,["mode","type","git_blob","bytes"])&&r.type==="blob"&&["100644","100755","120000"].includes(r.mode)&&/^[0-9a-f]{40}$/.test(r.git_blob)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0,"complete typed sized leaf "+p);
  let[d,n]=split(p);if(!dirs.has(d))dirs.set(d,new Map());need(!dirs.get(d).has(n),"unique leaf "+p);
  dirs.get(d).set(n,{path:n,mode:r.mode,type:r.type,sha:r.git_blob,size:r.bytes});
  while(d){const[parent,child]=split(d);if(!dirs.has(parent))dirs.set(parent,new Map());const prior=dirs.get(parent).get(child);need(!prior||prior.type==="tree","leaf/directory collision");dirs.get(parent).set(child,{path:child,mode:"040000",type:"tree",sha:null});d=parent;}
 }
 const ids={},providers={};
 const order=[...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length||(a<b?-1:a>b?1:0));
 for(const d of order){const tree=[...dirs.get(d).values()].map(r=>r.type==="tree"?{...r,sha:ids[d?d+"/"+r.path:r.path]}:r).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);const result=rawTree(H,tree);ids[d]=result.sha;providers[d]={sha:result.sha,tree,truncated:false};}
 return{files:Object.keys(rows).length,ids,providers};
}
whole(INPUTraw,INPUT_PIN,"complete frozen input");
const I=parse(INPUTraw);need(I.schema==="p196.current-origin53.additive-caller-input.v1"&&I.repository==="taco-jpg/p196-algorithm"&&I.branch==="organization/physical-reorganization-checkpoint-35","fixed repository and existing branch");
need(keys(rawByRole,Object.keys(I.roles))&&Object.keys(I.roles).length===11,"all11 complete static roles");
let staticBytes=H.pin(INPUTraw).bytes;for(const[r,p]of Object.entries(I.roles)){whole(rawByRole[r],p,"whole static "+r);staticBytes+=p.bytes;}
need(staticBytes<=AGGREGATE,"complete static aggregate");
need(same(I.operations,{A:5,M:0,D:0,R:0})&&I.current_source===null&&I.current_CI_basis===null&&I.workflow_counter===null&&I.genuine_source_selection===null&&I.genuine_native_Root===null&&I.original_Actions_endpoint_requests===0&&I.remote_ref_writes===false,"inert five-addition interface");
const C=new Function(rawByRole.CONSTRUCTOR)()(H);
need(same(C.contract_profile.source53_pins,I.source53_pins)&&Object.keys(I.source53_pins).length===53,"literal complete source53 profile");
const authorityFields=["Root_review","current_inventory_proof","expected_ci_review","native_execution_source_review","request_source_review","run_observation","source53_source_review","source_installation"];
const ARGUMENTS=["selectionRaw","selectionPin","nativeRootRaw","nativeRootPin","sourceMapRaw","basisRaw","basisPin","authorityRaw"];
function inspect(){return{schema:"p196.current-origin53.additive-inspection.v1",input:INPUT_PIN,static_roles:11,source_files:53,controlled_paths:I.paths,operations:I.operations,original32_cases_literal:true,all_original_process_caps_literal:true,current_source:null,genuine_selection:null,workflow_counter:null,remote_ref_writes:false,original_Actions_endpoint_requests:0};}
function render(args){
 need(keys(args,ARGUMENTS),"exact complete caller invocation");
 const selection=parse(whole(args.selectionRaw,args.selectionPin,"external current input selection"));
 const nativeRoot=parse(whole(args.nativeRootRaw,args.nativeRootPin,"external genuine native execution Root"));
 need(keys(args.authorityRaw,authorityFields),"complete selected source and counter evidence role domain");
 let bytes=staticBytes+H.pin(args.selectionRaw).bytes+H.pin(args.nativeRootRaw).bytes;
 for(const role of authorityFields){whole(args.authorityRaw[role],selection[role],"complete selected authority "+role);bytes+=selection[role].bytes;}
 whole(args.sourceMapRaw,selection.source53_map,"complete current source53 map");bytes+=H.pin(args.sourceMapRaw).bytes;
 whole(args.basisRaw,args.basisPin,"complete externally selected current CI basis");bytes+=args.basisPin.bytes;
 need(bytes<=AGGREGATE,"all complete input bytes under original aggregate envelope");
 const b=parse(args.basisRaw);
 need(keys(b,["commit","tree","files","rows"])&&/^[0-9a-f]{40}$/.test(b.commit)&&/^[0-9a-f]{40}$/.test(b.tree)&&Number.isSafeInteger(b.files)&&b.files>0&&obj(b.rows)&&Object.keys(b.rows).length===b.files,"complete current CI tuple");
 need(same(selection.expected_ci_parents,[b.commit,selection.current_source.commit])&&b.commit!==selection.current_source.commit,"ordered exact current-CI and source parents");
 need(selection.expected_branch===I.branch&&nativeRoot.expected_branch===I.branch&&Number.isSafeInteger(selection.expected_run_number)&&selection.expected_run_number>0&&selection.expected_attempt===1,"external current counter and single attempt; no absence-derived default");
 const before=build(b.rows);need(before.ids[""]===b.tree&&before.files===b.files,"full current native before root");
 for(const p of I.paths)need(!Object.hasOwn(b.rows,p),"selected destination must be absent "+p);
 const made=C.workflow({oldContractRaw:rawByRole.PRIOR_CONTRACT,oldWorkflowRaw:rawByRole.PRIOR_WORKFLOW,oldRootRaw:rawByRole.PRIOR_ROOT,oldTestsRaw:rawByRole.PRIOR_TESTS_BEFORE,newTestsRaw:rawByRole.PRIOR_TESTS_AFTER,oldDriverRaw:rawByRole.PRIOR_DRIVER_BEFORE,newDriverRaw:rawByRole.DRIVER,selectionRaw:args.selectionRaw,selectionPin:args.selectionPin,sourceMapRaw:args.sourceMapRaw,nativeRootRaw:args.nativeRootRaw,nativeRootPin:args.nativeRootPin});
 need(same(Object.keys(made.files).sort(),I.paths.slice().sort())&&made.pairs.length===5,"only five complete approved constructor outputs");
 need(made.workflow_literal_substitutions===9&&made.all_other_driver_bytes_literal&&made.all_original32_method_bodies_literal&&made.all_other_workflow_execution_predicates_literal&&made.all_original_resource_caps_literal,"literal reviewed producer and workflow mechanisms");
 const files={},rows={...b.rows},operations=[];
 for(const p of I.paths.slice().sort()){const v=made.files[p];whole(v.utf8,v.identity,"whole constructor afterimage "+p);files[p]=v.utf8;const after={mode:"100644",type:"blob",git_blob:v.identity.git_blob,bytes:v.identity.bytes};rows[p]=after;operations.push({kind:"A",path:p,before:null,after});}
 const workflow=".github/workflows/p196-measured-historical-origins.yml";
 need(H.pin(files[workflow]).bytes<500000,"actual workflow below GitHub byte limit");
 const after=build(rows);need(after.files===b.files+5,"five-addition complete leaf count");
 const inverse={...rows};for(const op of operations.slice().reverse()){need(same(inverse[op.path],op.after),"inverse current whole after tuple");delete inverse[op.path];}
 need(same(inverse,b.rows)&&build(inverse).ids[""]===b.tree,"full native inverse and all old leaves");
 for(const[p,r]of Object.entries(b.rows))need(same(rows[p],r),"literal unrelated current leaf "+p);
 const dirs=[".github/public-p196-origin-derivation",".github/workflows",".github",""];
 const frames=dirs.map(p=>({path:p,before:before.providers[p]||null,after:after.providers[p]}));
 need(frames.every(x=>x.after&&x.after.truncated===false)&&frames[0].before===null,"exact four complete changed directories");
 return encode({schema:"p196.current-origin53.additive-render.v1",status:"ROOT_SELECTED_SOURCE_PROPOSAL_REQUIRES_ACTUAL_INSTALLATION",input:INPUT_PIN,source_selection:args.selectionPin,native_Root:args.nativeRootPin,CI_basis:args.basisPin,source:selection.current_source,current_source_map:selection.source53_map,run_observation:selection.run_observation,expected_branch:I.branch,expected_run_number:selection.expected_run_number,expected_attempt:1,before:{commit:b.commit,tree:b.tree,files:b.files},after:{tree:after.ids[""],files:after.files,parents:selection.expected_ci_parents},operations,full_afterimages:files,native_frames:frames,inverse_operations:operations.slice().reverse().map(x=>({kind:"D",path:x.path,before:x.after,after:null})),all_prior_leaves_literal:true,prior_literal_leaf_count:b.files,full_inverse_verified:true,historical_control_pairs:made.pairs,historical_pair_qualification:"These are source-control provenance only. Actual CI operations are five absent-path additions, never five modifications.",workflow_identity:H.pin(files[workflow]),static_source_bytes:staticBytes,complete_input_bytes:bytes,source_case454:I.roles.CASE454,current152_acceptance:I.roles.SOURCE53_ROOT,independent_producer_review:I.roles.INDEPENDENT,original32_cases_required:true,actual_native_origin:null,production_encoding_selection:null,format_grant:null,manifest_adoption:false,full39_acceptance:false,native_acceptance:false,original_Actions_endpoint_requests:0,remote_ref_writes:false});
}
return{inspect,render};
};
