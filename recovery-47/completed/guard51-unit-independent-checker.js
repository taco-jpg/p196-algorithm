return function reviewFixed51Actual(H,T,inputRaw) {
"use strict";
const expectedPins={"before-recursive":{"bytes":160601,"sha256":"9f369ef3b4adcb1768eca87074baf6186ec94fcd5963011cf557b77451381f5e","git_blob":"587ef3bbc111cdc416f03adc9cbafddcd1df9256"},"proposal":{"bytes":17647,"sha256":"58a74551271eee2e7602c37ec8b6b500b870185239ad67c6425f1fd599e885cc","git_blob":"931e14defd1c24de5667ba7b43ae5ff1f2808abe"},"Root-ACTUAL":{"bytes":53284,"sha256":"bfaf059751f960d1b34ca05094615808394692b13b127334569c826759ca22b9","git_blob":"8d93d30c18c19756ef2628c21369831405c190b7"},"Root-SOURCE":{"bytes":3632,"sha256":"910ab7d0bd88dd5239671f8d84ff41f02ac079c7e0b1364ec56d06cb11231553","git_blob":"9dcd187af5242d91650a7906972a9a2b47df253f"},"Root-PUB":{"bytes":1468,"sha256":"d734b8642b35d19e8c8cf147ea6717af08749979b9ce3b6f9cba734fbff3b8a0","git_blob":"dbd0ed28715c6e04e08d9dcf43f84958aa6e6385"},"fresh-commit":{"bytes":1711,"sha256":"24b0fe6a146965aa6b5f30ad877c53b3732e448ef2812a0d32219e87a0714d08","git_blob":"5baefd846eedc0b010e93345b282d9a0bddba3bd"},"fresh-tree:.github/workflows":{"bytes":5235,"sha256":"79881cc121dd3f306193c90eb6130bc6ba81be30b793e6469358f1385e4f9e3c","git_blob":"829b771e1e7265fbe609476aaebbca16bf5536f7"},"fresh-tree:.github/public-p196-unittests":{"bytes":892,"sha256":"1b68bd8ad917acdc8fb9d6eb6e9a4daf7b5f4ebbb1a87a278bc6ac86b8e6c48f","git_blob":"ab8359e8ad00b95c5159574ec3c1d0ff4daedf9f"},"fresh-tree:.github":{"bytes":4777,"sha256":"22504484f2e69d062e9cbba20a7b01808d6e4ca730d7465a126d5feb5b2d6803","git_blob":"7b1fdf2a138dac743110727306fdbf6de08e633d"},"fresh-tree:":{"bytes":8061,"sha256":"af05a8bb209f687261e7d70c4fe52a4afb76227a8051e6fef954a2a588eaf7ef","git_blob":"c676156664db8daf92e64f3773677ce26b60b245"}};

const I=JSON.parse(inputRaw),checks=[];
function need(ok,name,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("ACTUAL_REVIEW_REFUSAL:"+name);}
function typed(v){if(v===null)return"null";if(Array.isArray(v))return"["+v.map(typed).join(",")+"]";if(typeof v==="object")return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+typed(v[k])).join(",")+"}";return typeof v+":"+JSON.stringify(v);}
const equal=(a,b)=>typed(a)===typed(b);
need(I.schema==="p196.fixed51-unit-ci.independent-actual-input.v1","exact_input_schema");
need(equal(I.records.map(r=>r.role),Object.keys(expectedPins)),"complete_ten_record_domain");
const raw={},value={};
for(const r of I.records){
 need(typeof r.complete_utf8==="string"&&equal(H.pin(r.complete_utf8),r.identity)&&equal(r.identity,expectedPins[r.role]),"whole_record_identity:"+r.role);
 raw[r.role]=r.complete_utf8;value[r.role]=JSON.parse(r.complete_utf8);
}
const expectedBefore="3d255f82955180326c7e841e6c73c15055c1440b",expectedCommit="68b115975c35e38ad6fddb604bdff5f59875489e";
const expectedBeforeTree="08c4f90773d6f02e53cbac980224e379eccbf8ed",expectedTree="2218870f1e227a62d1c772acd789d4eba8bc0abc";
const B=value["before-recursive"],P=value.proposal,A=value["Root-ACTUAL"],S=value["Root-SOURCE"],U=value["Root-PUB"],C=value["fresh-commit"];
need(I.carried_source.git_blob==="3b2987383202cbc219dc0e4297f7e41df950def3"&&I.carried_source_replay.git_blob==="61b7a89f3d3176083dd3e30dd314ca862b6e1ec9"&&I.carried_source_checks===2529&&I.carried_source_models===28,"exact_source_replay_carried_not_repeated");
need(equal(S.author_SOURCE,I.carried_source)&&equal(S.Root_replay,I.carried_source_replay),"Root_source_adoption_join");
need(equal(A.SOURCE,expectedPins["Root-SOURCE"])&&equal(U.actual,expectedPins["Root-ACTUAL"]),"actual_adoption_publication_joins");
need(S.after.commit===expectedCommit&&S.after.tree===expectedTree&&S.after.files===560&&S.before.commit===expectedBefore&&S.before.tree===expectedBeforeTree&&S.before.files===558,"Root_exact_transition");
need(S.public_target.commit==="9d2ea7767e50b3f4494d81e620ed6aeb817bf767"&&S.public_target.tree==="b10ffcbab8ee555e9290c5d72f2ccc442722d888"&&S.owned_cases===106&&S.complete_unfiltered_discovery_required===true,"unchanged_runtime_target_and_scope");
need(C.sha===expectedCommit&&C.tree.sha===expectedTree&&equal(C.parents.map(p=>p.sha),[expectedBefore]),"fresh_actual_commit_tree_ordered_parent");
need(equal(A.ordered_parents,[expectedBefore])&&A.tree===expectedTree&&A.files===560&&A.whole_inverse===true,"actual_packet_exact_boundary");
need(A.commit.complete_provider_utf8===raw["fresh-commit"]&&equal(A.commit.identity,H.pin(raw["fresh-commit"]))&&equal(A.commit.parsed,C),"complete_commit_readback_matches");
need(B.sha===expectedBeforeTree&&B.truncated===false&&B.tree.filter(e=>e.type==="blob").length===558,"retained_complete_before_provider");
need(P.expected_parent===expectedBefore&&P.before_tree===expectedBeforeTree&&P.expected_after_tree===expectedTree&&equal(P.delta,{A:2,M:2,D:0})&&P.before_files===558&&P.after_files===560,"exact_sealed_four_file_proposal");
need(equal(S.operations,P.operations),"Root_operations_literal_to_author_proposal");
const deltaPaths=P.operations.map(o=>o.path),freshPaths=P.changed_directories.map(d=>d.path);
need(equal(freshPaths,[".github/workflows",".github/public-p196-unittests",".github",""])&&Object.keys(A.complete_changed_directories).length===4,"exact_four_changed_directories");
const beforeDirs=new Map([["",[]]]),beforeIds=new Map([["",expectedBeforeTree]]);
for(const e of B.tree){
 const parts=e.path.split("/"),name=parts.pop(),parent=parts.join("/");
 need(e.path&&!e.path.startsWith("/")&&parts.concat(name).every(p=>p&&p!=="."&&p!==".."),"retained_safe_path:"+e.path);
 if(!beforeDirs.has(parent))beforeDirs.set(parent,[]);
 beforeDirs.get(parent).push({...e,path:name});
 if(e.type==="tree"){if(!beforeDirs.has(e.path))beforeDirs.set(e.path,[]);beforeIds.set(e.path,e.sha);}
 else need(e.type==="blob"&&["100644","100755"].includes(e.mode)&&Number.isInteger(e.size),"retained_regular_leaf:"+e.path);
}
need(beforeDirs.size===67&&beforeIds.size===67,"complete_retained_directory_domain");
const actualDirs=new Map(beforeDirs),actualIds=new Map(beforeIds);
for(const d of P.changed_directories){
 const r=value["fresh-tree:"+d.path],held=A.complete_changed_directories[d.path];
 need(r.sha===d.after&&r.truncated!==true&&T(H,r.tree).sha===r.sha,"fresh_native_directory_hash:"+d.path);
 const tuples=xs=>xs.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 need(equal(tuples(r.tree),tuples(d.entries)),"complete_actual_entries_equal_proposal:"+d.path);
 need(held.complete_provider_utf8===raw["fresh-tree:"+d.path]&&equal(held.identity,H.pin(raw["fresh-tree:"+d.path]))&&equal(held.parsed,r),"whole_Root_provider_matches_fresh:"+d.path);
 need(beforeIds.get(d.path)===d.before,"exact_before_directory_boundary:"+d.path);
 actualDirs.set(d.path,r.tree);actualIds.set(d.path,r.sha);
}
const afterLeaves=[],visited=new Set();
function walk(path,sha){
 need(!visited.has(path)&&actualDirs.has(path)&&actualIds.get(path)===sha,"exact_reachable_directory:"+path);
 visited.add(path);
 const entries=actualDirs.get(path);
 need(new Set(entries.map(e=>e.path)).size===entries.length,"unique_direct_children:"+path);
 for(const e of entries){
  const full=path?path+"/"+e.path:e.path;
  if(e.type==="tree")walk(full,e.sha);
  else afterLeaves.push({path:full,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size});
 }
}
walk("",expectedTree);
need(visited.size===67&&afterLeaves.length===560&&new Set(afterLeaves.map(e=>e.path)).size===560,"complete_actual560_file_tree");
const beforeLeaves=B.tree.filter(e=>e.type==="blob").map(e=>({path:e.path,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size}));
const beforeMap=new Map(beforeLeaves.map(e=>[e.path,e])),afterMap=new Map(afterLeaves.map(e=>[e.path,e]));
const actualOps=[];
for(const p of [...new Set([...beforeMap.keys(),...afterMap.keys()])].sort()){
 const a=beforeMap.get(p),b=afterMap.get(p);
 if(!equal(a,b))actualOps.push({path:p,kind:a?(b?"M":"D"):"A",before:a?{mode:a.mode,type:a.type,git_blob:a.git_blob,bytes:a.bytes}:null,after:b?{mode:b.mode,type:b.type,git_blob:b.git_blob,bytes:b.bytes}:null});
}
need(equal(actualOps,P.operations.map(o=>({path:o.path,kind:o.kind,before:o.before,after:o.after})).sort((a,b)=>a.path.localeCompare(b.path))),"all_and_only_exact2A2M");
for(const e of beforeLeaves.filter(e=>!deltaPaths.includes(e.path)))need(equal(e,afterMap.get(e.path)),"literal_other_leaf:"+e.path);
need(beforeLeaves.filter(e=>!deltaPaths.includes(e.path)).length===556,"all556_other_prior_leaves_literal");

const inverse=new Map(afterMap);
for(const op of P.operations){
 const current=inverse.get(op.path);
 need(equal({mode:current.mode,type:current.type,git_blob:current.git_blob,bytes:current.bytes},op.after),"inverse_exact_after_tuple:"+op.path);
 if(op.before)inverse.set(op.path,{path:op.path,...op.before});else inverse.delete(op.path);
}
need(inverse.size===558&&equal([...inverse.values()].sort((a,b)=>a.path.localeCompare(b.path)),beforeLeaves.slice().sort((a,b)=>a.path.localeCompare(b.path))),"whole558_leaf_inverse");
function nativeForest(leaves){
 const dirs=new Map([["",[]]]),result={};
 for(const e of leaves){
  const parts=e.path.split("/"),name=parts.pop(),dir=parts.join("/");
  if(!dirs.has(dir))dirs.set(dir,[]);
  dirs.get(dir).push({path:name,mode:e.mode,type:e.type,sha:e.git_blob});
  for(let i=1;i<parts.length;i++){const parent=parts.slice(0,i).join("/");if(!dirs.has(parent))dirs.set(parent,[]);}
 }
 for(const path of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a))){
  const sha=T(H,dirs.get(path)).sha;result[path]=sha;
  if(path){const parts=path.split("/"),name=parts.pop(),parent=parts.join("/");dirs.get(parent).push({path:name,mode:"040000",type:"tree",sha});}
 }
 return result;
}
const inverseForest=nativeForest([...inverse.values()]),afterForest=nativeForest(afterLeaves);
need(Object.keys(inverseForest).length===67&&inverseForest[""]===expectedBeforeTree,"complete_native_before_root_inverse");
need(Object.keys(afterForest).length===67&&afterForest[""]===expectedTree,"complete_native_actual_after_root");
for(const [path,sha]of beforeIds)need(inverseForest[path]===sha,"every_original_directory_inverse:"+path);
for(const [path,sha]of actualIds)need(afterForest[path]===sha,"every_actual_directory_native_join:"+path);
need(U.before===expectedBefore&&U.after===expectedCommit&&U.tree===expectedTree&&U.expected_sha===expectedBefore&&U.force===false&&U.acknowledgment.success===true,"Root_normal_expected_head_publication_receipt");
need(equal(H.pin(U.whole_ref_readback.complete_utf8),U.whole_ref_readback.identity),"whole_retained_Root_ref_readback");
const publishedRef=JSON.parse(U.whole_ref_readback.complete_utf8);
need(publishedRef.ref==="refs/heads/organization/synthetic-migration-fixtures-01"&&publishedRef.object.type==="commit"&&publishedRef.object.sha===expectedCommit,"Root_publication_readback_target");
need(A.actual_Python===null&&U.actual_Python===null&&I.actual_Python===null&&I.original_endpoint_requests===0&&I.ref_writes===0,"no_runtime_or_endpoint_credit");
need(I.ownership.reviewer_source_author===true&&I.ownership.actual_materialization_author==="Root","review_authorship_disclosure");
const matrix=afterLeaves.slice().sort((a,b)=>a.path.localeCompare(b.path));
const matrixRaw=JSON.stringify(matrix)+"\n";
need(checks.every(c=>c.pass),"all_actual_review_conditions_pass");
return {schema:"p196.fixed51-unit-ci.independent-actual-review.v1",
 status:"PASS_ACTUAL_EXACT_2A2M_SOURCE_CARRIED",input:H.pin(inputRaw),conditions:checks.length,
 target:{commit:expectedCommit,tree:expectedTree,ordered_parents:[expectedBefore]},
 before:{tree:expectedBeforeTree,files:558},after:{files:560,directories:67},
 operations:actualOps,literal_other_leaves:556,fresh_complete_directories:4,
 complete_forward_inverse:true,complete_after_leaf_matrix:matrix,complete_after_leaf_matrix_identity:H.pin(matrixRaw),
 carried_source:I.carried_source,carried_source_replay:I.carried_source_replay,
 source_checks_reused:2529,source_models_reused:28,source_reexecutions:0,
 source_reviewer_authorship_disclosed:true,actual_materialization_author:"Root",
 checks,actual_Python:null,production_DATA:null,native_acceptance:null,original_endpoint_requests:0,ref_writes:0,
 qualifications:[
 "Fresh ordinary Git commit and all four changed directory providers match Root complete ACTUAL and the author's sealed four-file proposal.",
 "All560 actual path/mode/blob/size tuples and all556 untouched predecessor leaves close; the full inverse returns every original directory hash and exact08c4 root.",
 "Source2529/28 is carried from Root's completed exact reproduction; it was not repeated. This reviewer authored the CI source but did not author or materialize Root's actual commit.",
 "Root publication receipt is whole-authenticated. No original Actions endpoint, branch mutation, test/native execution or current runtime outcome is claimed."
 ]};
};