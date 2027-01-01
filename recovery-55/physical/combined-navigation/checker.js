return function(H,T,packetRaw,navigationActualRaw,navigationResultRaw,incomingRaw,forestRaw){
"use strict";
const checks=[];const need=(ok,label)=>{if(!ok)throw Error(label);checks.push(label);};
need(H.pin(forestRaw).git_blob==="7dbf39ae921f6e320b7dce048ad9c7163b8fbe89","Exact finite forest helper");
const F=new Function(forestRaw)()(H,T),same=F.same,A=JSON.parse(packetRaw),N=JSON.parse(navigationActualRaw),NR=JSON.parse(navigationResultRaw),O=JSON.parse(incomingRaw);
const decode=(record,label)=>{need(same(H.pin(record.complete_utf8),record.identity),"Whole record "+label);return JSON.parse(record.complete_utf8);};
need(A.schema==="p196.navigation-fixed176-composition.actual.v1","Composition schema");
need(H.pin(navigationActualRaw).git_blob==="5a8fec3e9675b75114d40fe1a04db7a1d5fb175c"&&same(H.pin(navigationActualRaw),A.source_scope.navigation_actual),"Exact previously reviewed navigation actual");
need(H.pin(navigationResultRaw).git_blob==="47d33b8dfc88b4d0b7ce267625a84a4c34567a61"&&same(H.pin(navigationResultRaw),A.source_scope.navigation_actual_result),"Exact navigation actual result");
need(NR.checks===205&&NR.status==="PASS_DETACHED_ACTUAL_TWO_STAGE_TREE_AND_INVERSES"&&same(NR.actual,H.pin(navigationActualRaw)),"Carry original actual scope only");
need(H.pin(incomingRaw).git_blob==="20c51444d6a6a6b92d20bf141a65a55bb0b3ba81"&&same(H.pin(incomingRaw),A.incoming_operations),"Exact fixed176 operation source");
need(same(A.operations,N.operations)&&A.operations[0].length===3&&A.operations[1].length===6,"Literal approved two-stage operations");
need(A.operations[0].every(o=>o.operation==="R")&&A.operations[1].every(o=>o.operation==="M"),"Three relocations then six modifications");
const tupleKeys=["bytes","git_blob","mode","type"];
for(const [si,ops]of A.operations.entries()){
 const seen=new Set();
 for(const op of ops){
  need(same(Object.keys(op.before).sort(),tupleKeys)&&same(Object.keys(op.after).sort(),tupleKeys),"Four-key tuples "+si+" "+op.path);
  need(!seen.has(op.path),"Unique stage source "+si+" "+op.path);seen.add(op.path);
  if(op.operation==="R"){need(!seen.has(op.destination)&&same(op.before,op.after),"Literal relocation "+op.path);seen.add(op.destination);}
  else need(!same(op.before,op.after),"Semantic modification "+op.path);
 }
}
const adopted=decode(A.parent_adoption,"Root fixed176 adoption");
need(A.parent_adoption.identity.git_blob==="91b099d4f168e9c8164c80005cd351c2f0594bc2"&&same(adopted.after,A.base),"Exact selected physical parent");
const oldReview=decode(A.parent_independent_actual,"Root fixed176 actual review");
need(A.parent_independent_actual.identity.git_blob==="e3a389e6648edb7247213dc1085c3c5db56b8d40","Exact independent parent receipt");
const navigationReview=decode(A.original_navigation_root_review,"Root original navigation review");
need(A.original_navigation_root_review.identity.git_blob==="de5aed8ceffe5f8d94b21110981c1cfbc6a1fe3f"&&navigationReview.source_conditions===370&&navigationReview.actual_conditions===205,"Carry exact Root source and actual review");
const overlap=decode(A.fixed176_alias_disjointness,"Fixed176 alias disjointness");
need(A.fixed176_alias_disjointness.identity.git_blob==="c613494367fa71aaca9ee60212f661bcbd714143"&&overlap.selected_aliases===241&&overlap.additions===2252&&overlap.affected_aliases.length===0&&overlap.overlapping_additions.length===0,"Exact selected alias domain is disjoint");
need(same(overlap.operations,H.pin(incomingRaw))&&same(overlap.navigation_source,A.source_scope.navigation_source),"Alias receipt source correspondence");
const currentCommit=decode(A.before.commit,"Adopted parent commit");
need(currentCommit.sha===A.base.commit&&currentCommit.tree.sha===A.base.tree,"Actual parent commit and root");
need(same(currentCommit.parents.map(p=>p.sha),["09ba20ed4e311a3aff58ee99c63c56d46b18230f","ce08eb9466dc1d27410cab103b4538002ee421b9"]),"Retain both fixed176 parent histories");
const base={},providerPaths=new Set();
for(const record of A.before.trees){
 need(!providerPaths.has(record.path),"Unique current before provider "+record.path);providerPaths.add(record.path);
 const p=decode(record,"Before "+record.path);
 need(!p.truncated&&T(H,p.tree).sha===p.sha,"Complete native before "+record.path);
 base[record.path]=F.clean(p.tree);
}
need(providerPaths.size===9&&T(H,base[""]).sha===A.base.tree,"Nine before providers at adopted root");
for(const path of providerPaths)if(path){
 const e=(base[F.parent(path)]||[]).find(e=>e.path===F.basename(path));
 need(e&&e.type==="tree"&&e.sha===T(H,base[path]).sha,"Before complete ancestry "+path);
}
const blocked=new Set(A.operations.flat().flatMap(o=>[o.path,...(o.destination?[o.destination]:[])]));
need(O.operations.length===2252&&O.counts.A===2252&&O.counts.M===0&&O.counts.D===0&&O.counts.R===0,"Exact incoming additive count");
const incomingPaths=new Set();
for(const op of O.operations){
 need(op.operation==="A"&&op.before===null&&!incomingPaths.has(op.path),"Incoming unique addition "+op.path);incomingPaths.add(op.path);
 need(!blocked.has(op.path),"Incoming path remains untouched "+op.path);
}
need(same([...blocked].sort(),overlap.navigation_paths.slice().sort()),"Independent disjointness uses complete navigation domain");
const oldCommits=N.stages.map(s=>JSON.parse(s.commit.complete_utf8).sha);
need(same(oldCommits,["8abb9cd120c1f9a5dbfc67f43d574fbf4c29256e","d64a6e012660eddb05f48b04ad2f197dbe056e40"]),"Original two-stage navigation histories");
let forest=F.cloneForest(base),previous=A.base.commit;
const actualCommits=[],actualRoots=[],stageDiffs=[],stageForests=[],templates=[],created=[];
for(let i=0;i<2;i++){
 const s=A.stages[i],before=F.cloneForest(forest),expected=F.applyStage(F.cloneForest(before),A.operations[i]);
 need(s.index===i+1,"Ordered composition stage "+i);
 const c=decode(s.commit,"Composed commit "+i);
 need(same(c.parents.map(p=>p.sha),[previous,oldCommits[i]]),"Both exact stage histories "+i);
 need(c.tree.sha===T(H,expected[""]).sha,"Actual stage root "+i);
 need(s.creation.attempts===1&&s.creation.state==="ACTUAL_COMPLETE_COMMIT_READBACK","Single immutable commit creation "+i);
 need(s.creation.request.parent_sha===previous&&same(s.creation.request.additional_parent_shas,[oldCommits[i]])&&s.creation.request.tree_sha===c.tree.sha,"Exact commit request "+i);
 const changed=Object.keys(expected).filter(path=>!before[path]||T(H,before[path]).sha!==T(H,expected[path]).sha).sort();
 need(same(s.tree_providers.map(r=>r.path).sort(),changed),"Complete changed-directory closure "+i);
 const actual=F.cloneForest(before);
 for(const path of Object.keys(actual))if(!Object.hasOwn(expected,path))delete actual[path];
 for(const record of s.tree_providers){
  const p=decode(record,"After "+i+" "+record.path);
  need(!p.truncated&&T(H,p.tree).sha===p.sha,"Native actual after "+i+" "+record.path);
  need(p.sha===T(H,expected[record.path]).sha&&same(F.clean(p.tree).sort((a,b)=>a.path.localeCompare(b.path)),expected[record.path].slice().sort((a,b)=>a.path.localeCompare(b.path))),"Whole actual directory equals exact forward "+i+" "+record.path);
  actual[record.path]=F.clean(p.tree);
  need(record.construction.state==="ACTUAL_COMPLETE_TREE_READBACK","Actual tree readback "+i+" "+record.path);
  if(record.construction.created_for_this_composition)created.push(p.sha);
 }
 for(const path of Object.keys(actual))if(path){
  const e=(actual[F.parent(path)]||[]).find(e=>e.path===F.basename(path));
  need(e&&e.type==="tree"&&e.sha===T(H,actual[path]).sha,"Actual connected ancestor "+i+" "+path);
 }
 const d=F.diff(before,actual);
 need(same(d,F.diff(before,expected)),"Exact physical delta "+i);
 const count=d.reduce((z,r)=>(z[r.operation]=(z[r.operation]||0)+1,z),{});
 need(same(count,i===0?{D:3,A:3}:{M:6}),"Exact finite path counts "+i);
 const inverseOps=A.operations[i].slice().reverse().map(op=>op.operation==="R"?{...op,path:op.destination,destination:op.path}:{...op,before:op.after,after:op.before});
 const restored=F.applyStage(F.cloneForest(actual),inverseOps);
 need(same(Object.keys(restored).sort(),Object.keys(before).sort()),"Whole inverse directory domain "+i);
 for(const path of Object.keys(before))need(T(H,restored[path]).sha===T(H,before[path]).sha,"Whole native inverse "+i+" "+path);
 templates.push({schema:"p196.public-manifest-binding-cli.v1.extension",selection_status:null,source:{commit:previous,tree:T(H,before[""]).sha},target:{commit:c.sha,tree:c.tree.sha},physical_adoption:null,operations:A.operations[i],provenance:{composition_actual:H.pin(packetRaw),navigation_source:A.source_scope.navigation_source,original_navigation_actual:A.source_scope.navigation_actual,root_parent_adoption:A.parent_adoption.identity}});
 actualCommits.push(c.sha);actualRoots.push(c.tree.sha);stageDiffs.push(d);stageForests.push(actual);forest=actual;previous=c.sha;
}
need(same(actualCommits,["756cc464fad1e7fd6cd240d0f7906bdb5f66dd34","446eaafa53a7ea7d1ad8b3bc267f35efa8eca72e"]),"Exact two actual composed commits");
need(same(actualRoots,["bcf784eb629c9bcee2bf92d908fc48be4b03536c","91185b9d720fd3124b5c359c635a75c2fc9d03db"]),"Exact two composed native roots");
need(A.actual_target.commit===previous&&A.actual_target.tree===actualRoots[1]&&A.actual_target.files===124126&&A.base.files===124126,"Exact count-neutral adopted-domain target");
const total=F.diff(base,forest),counts=total.reduce((z,r)=>(z[r.operation]=(z[r.operation]||0)+1,z),{});
need(same(counts,{M:4,D:3,A:3}),"Combined ordinary path diff is four M three D three A");
need(total.length===10&&A.preservation.unchanged_preexisting_leaves===124119,"All other preexisting leaves literal");
for(const name of A.preservation.root_subtrees_unchanged){
 const x=base[""].find(e=>e.path===name),y=forest[""].find(e=>e.path===name);
 need(x&&y&&same(x,y),"Whole root subtree literal "+name);
}
need(forest[""].find(e=>e.path==="lean").sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f"&&A.actual_target.lean===A.base.active_Lean,"Native identity is unchanged");
for(const op of A.operations[1])need(same(F.tuple(F.leaf(forest,op.path)),op.after),"Current exact afterimage "+op.path);
const mapPath="reproduction/verification/original-snapshots/d249-to-cb552/files.json";
need(F.leaf(forest,mapPath).sha===A.preservation.whole_original_resolver_map&&F.leaf(forest,mapPath).size===2151562,"Whole original resolver data retained");
need(F.leaf(forest,"docs/audit/documentation_language_exceptions.json").sha===A.preservation.language_manifest,"Language ownership manifest literal");
let inverse=F.cloneForest(forest);
for(let i=1;i>=0;i--){
 const ops=A.operations[i].slice().reverse().map(op=>op.operation==="R"?{...op,path:op.destination,destination:op.path}:{...op,before:op.after,after:op.before});
 inverse=F.applyStage(inverse,ops);
}
need(same(Object.keys(inverse).sort(),Object.keys(base).sort()),"Combined inverse complete provider domain");
for(const path of Object.keys(base))need(T(H,inverse[path]).sha===T(H,base[path]).sha,"Combined original native inverse "+path);
need(new Set(created).size===5,"Five newly constructed native tree identities");
need(A.authority.Root_composition_adoption===null&&A.authority.ref_update===null&&A.authority.main_update===null,"No manufactured final authority");
need(A.runtime.Python===null&&A.runtime.maintenance===null&&A.runtime.native===null,"No runtime or native acceptance");
return{schema:"p196.navigation-fixed176-composition.result.v1",status:"PASS_DETACHED_ACTUAL_COMPOSITION_AND_WHOLE_INVERSES",checks:checks.length,actual:H.pin(packetRaw),forest_helper:H.pin(forestRaw),base:A.base,target:A.actual_target,ordered_commits:actualCommits,ordered_roots:actualRoots,operations:{R:3,M:6},combined_path_counts:counts,complete_before_providers:A.before.trees.length,complete_after_providers:A.stages.reduce((n,s)=>n+s.tree_providers.length,0),new_tree_identities:created,unchanged_preexisting_leaves:124119,incoming_preservation:{additions:2252,selected_aliases:241,affected_additions:0,affected_aliases:0,current_membership_scope:"Original adopted fixed176 proof is carried; this checker independently proves all incoming paths outside the complete changed path domain and all unchanged native boundary subtrees."},original_source_carry:{source_checks:370,source_models:7,actual_checks:205,root_review:A.original_navigation_root_review.identity},extension_templates:templates,whole_inverse_root:T(H,inverse[""]).sha,native_acceptance:null,Root_composition_adoption:null,ref_updates:0,checks_log:checks};
};
