return function(H,T,inputRaw,rawByRole){
const I=JSON.parse(inputRaw);let own=0;const groups={};
function c(v,label,group="actual"){if(!v)throw Error(label);own++;groups[group]=(groups[group]||0)+1;}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ident=(raw,p)=>{const q=H.pin(raw);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
const pinResult=x=>H.pin(JSON.stringify(x,null,2)+"\n");
c(I.schema==="p196.fixed176.actual-tree-input.v1","input_schema","contract");
const roleNames=Object.keys(I.roles).sort();c(roleNames.length===13&&eq(Object.keys(rawByRole).sort(),roleNames),"exact_role_domain","contract");
for(const r of roleNames)c(typeof rawByRole[r]==="string"&&ident(rawByRole[r],I.roles[r]),"whole_role:"+r,"whole_inputs");
c(I.candidate.commit==="24b78295abf69e33ad9ac9c5fb5c139abab1cf0c"&&I.candidate.tree==="eef7ddcf44c88006afaf8547b35700ac0df862ac","exact_candidate","contract");
c(eq(I.candidate.parents,["09ba20ed4e311a3aff58ee99c63c56d46b18230f","ce08eb9466dc1d27410cab103b4538002ee421b9"]),"ordered_parent_roles","contract");
const O=JSON.parse(rawByRole["operations.json"]),B=JSON.parse(rawByRole["before-directories.json"]),P=JSON.parse(rawByRole["planned-tree.json"]),A=JSON.parse(rawByRole["actual-directories.json"]),C=JSON.parse(rawByRole["candidate-commit.json"]),BC=JSON.parse(rawByRole["base-commit.json"]);
const planned=new Function(rawByRole["planner.js"])()(H,T,rawByRole["operations.json"],rawByRole["before-directories.json"]);
c(eq(pinResult(planned),I.roles["planned-tree.json"])&&planned.conditions===45293,"exact_complete_planner_replay","replay");
c(C.sha===I.candidate.commit&&C.tree.sha===I.candidate.tree&&eq(C.parents.map(p=>p.sha),I.candidate.parents),"fresh_actual_commit_tree_parents","commit");
c(BC.sha===I.candidate.parents[0]&&BC.tree.sha===B.base.tree,"fresh_base_commit_tree","commit");
c(B.base.tree==="4786488432d04cc2d9b09577772a367b4ee2fea9"&&B.base.files===121874,"exact_predecessor_count_and_tree","commit");
c(P.target_tree===C.tree.sha&&P.complete_inverse_tree===BC.tree.sha,"planned_actual_inverse_roots","commit");
c(eq(A.candidate,I.candidate),"after_provider_candidate","commit");
const beforeTrees=new Map(),afterTrees=new Map(),recipes=new Map(P.recipes.map(r=>[r.path,r]));
for(const r of B.providers){const d=JSON.parse(r.complete_provider_utf8);c(ident(r.complete_provider_utf8,r.identity)&&d.sha===r.sha&&d.truncated===false&&T(H,d.tree).sha===r.sha,"native_before:"+r.sha,"native_providers");beforeTrees.set(r.sha,d);}
c(B.providers.length===58&&P.recipes.length===266&&recipes.size===266,"exact_native_recipe_domain","native_providers");
c(A.providers.length===266,"complete_after_provider_domain","native_providers");
const seenPaths=new Set();
for(const r of A.providers){const d=JSON.parse(r.complete_provider_utf8);c(!seenPaths.has(r.path)&&recipes.has(r.path),"unique_actual_path:"+r.path,"native_providers");seenPaths.add(r.path);c(ident(r.complete_provider_utf8,r.identity),"whole_actual_provider:"+r.path,"native_providers");c(d.sha===r.sha&&r.sha===recipes.get(r.path).after_sha&&d.truncated===false&&T(H,d.tree).sha===r.sha,"native_actual_hash:"+r.path,"native_providers");afterTrees.set(r.sha,d);}
const norm=e=>[e.path,e.mode,e.type,e.sha,...(e.type==="blob"?[e.size]:[])];
const directoryProof=[],unchangedBoundaries=[];
let literalImmediate=0,newLeaves=0;
for(const r of P.recipes){
 const actual=afterTrees.get(r.after_sha),am=new Map(actual.tree.map(e=>[e.path,e])),old=r.before_sha?beforeTrees.get(r.before_sha):null;
 c(am.size===actual.tree.length&&actual.tree.length===r.after_entries.length,"complete_after_entries:"+r.path,"directory_forward");
 for(const e of r.after_entries)c(!!am.get(e.path)&&eq(norm(am.get(e.path)),norm(e)),"actual_typed_entry:"+r.path+"/"+e.path,"directory_forward");
 const direct=new Set(r.direct_A.map(p=>p.slice(p.lastIndexOf("/")+1))),changed=new Set(r.changed_children.map(p=>p.slice(p.lastIndexOf("/")+1))),inverse=new Map(actual.tree.map(e=>[e.path,e]));
 for(const p of r.direct_A){const name=p.slice(p.lastIndexOf("/")+1);c(inverse.has(name)&&inverse.get(name).type==="blob","inverse_A_present:"+p,"directory_inverse");inverse.delete(name);newLeaves++;}
 for(const child of r.changed_children){const q=recipes.get(child),name=child.slice(child.lastIndexOf("/")+1);c(!!q&&am.get(name)?.sha===q.after_sha&&am.get(name)?.type==="tree","actual_changed_child:"+child,"directory_inverse");if(q.before_sha)inverse.set(name,{path:name,mode:"040000",type:"tree",sha:q.before_sha});else inverse.delete(name);}
 if(old){
  c(old.tree.length===inverse.size&&T(H,[...inverse.values()]).sha===r.before_sha,"complete_native_inverse:"+r.path,"directory_inverse");
  for(const e of old.tree){c(!!inverse.get(e.path)&&eq(norm(inverse.get(e.path)),norm(e)),"decoded_complete_inverse:"+r.path+"/"+e.path,"directory_inverse");if(!changed.has(e.path)){c(!direct.has(e.path)&&eq(norm(am.get(e.path)),norm(e)),"literal_prior_entry:"+r.path+"/"+e.path,"preservation");literalImmediate++;unchangedBoundaries.push({path:(r.path?r.path+"/":"")+e.path,mode:e.mode,type:e.type,git_blob:e.sha,...(e.type==="blob"?{bytes:e.size}:{})});}}
 }else c(inverse.size===0,"complete_empty_new_directory_inverse:"+r.path,"directory_inverse");
 directoryProof.push({path:r.path,before:r.before_sha,after:r.after_sha,before_entries:old?.tree.length||0,after_entries:actual.tree.length,A:r.direct_A.length,inverse_pass:true});
}
c(newLeaves===2252,"all_2252_A_direct_entries","counts");
const roleCounts={},additions=[];
for(const o of O.operations){
 c(o.operation==="A"&&o.before===null&&(o.path.startsWith("docs/")||o.path.startsWith("research/")),"only_historical_document_addition:"+o.path,"leaf_membership");
 let sha=C.tree.sha;const parts=o.path.split("/");let e;
 for(let j=0;j<parts.length;j++){const d=afterTrees.get(sha);c(!!d,"complete_actual_A_ancestor:"+o.path+":"+j,"leaf_membership");e=d.tree.find(x=>x.path===parts[j]);c(!!e,"actual_A_member:"+o.path+":"+j,"leaf_membership");if(j+1<parts.length){c(e.type==="tree"&&e.mode==="040000","actual_A_directory:"+o.path+":"+j,"leaf_membership");sha=e.sha;}}
 c(eq([e.mode,e.type,e.sha,e.size],[o.after.mode,o.after.type,o.after.git_blob,o.after.bytes]),"exact_actual_A_tuple:"+o.path,"leaf_membership");roleCounts[o.role]=(roleCounts[o.role]||0)+1;additions.push({path:o.path,tuple:[e.mode,e.type,e.sha,e.size],role:o.role});
}
c(roleCounts.original_payload===2237&&roleCounts.English_reading_copy===7&&roleCounts.preservation_support===8,"exact_role_counts","counts");
const oldRoot=beforeTrees.get(B.base.tree),newRoot=afterTrees.get(C.tree.sha),protectedRoots=[];
for(const e of oldRoot.tree)if(e.path!=="docs"&&e.path!=="research"){const f=newRoot.tree.find(x=>x.path===e.path);c(!!f&&eq(norm(e),norm(f)),"protected_root:"+e.path,"protected_roots");protectedRoots.push({path:e.path,mode:e.mode,type:e.type,git_blob:e.sha});}
c(protectedRoots.length===11&&oldRoot.tree.length===13&&newRoot.tree.length===13,"protected_root_domain","protected_roots");
const aliases=new Function(rawByRole["alias-checker.js"])()(H,T,rawByRole["alias-input.json"]);
c(eq(pinResult(aliases),I.roles["alias-result.json"])&&aliases.conditions===2052,"exact_complete_alias_replay","replay");
const AI=JSON.parse(rawByRole["alias-input.json"]),allTrees=new Map(afterTrees);
for(const p of AI.providers)if(!allTrees.has(p.sha))allTrees.set(p.sha,JSON.parse(p.complete_provider_utf8));
for(const a of aliases.selected){let sha=C.tree.sha,e;const parts=a.current_path.split("/");for(let j=0;j<parts.length;j++){const d=allTrees.get(sha);c(!!d,"alias_actual_ancestor:"+a.query_index+":"+j,"aliases");e=d.tree.find(x=>x.path===parts[j]);c(!!e,"alias_actual_member:"+a.query_index+":"+j,"aliases");if(j+1<parts.length){c(e.type==="tree","alias_actual_directory:"+a.query_index+":"+j,"aliases");sha=e.sha;}}c(eq([e.mode,e.type,e.sha,e.size],a.tuple),"alias_actual_tuple:"+a.query_index,"aliases");}
c(aliases.selected.length===241&&O.operations.length===2252&&121874+2252===124126,"complete_count_closure","counts");
const observation=JSON.parse(rawByRole["materialization-observations.json"]);c(observation.planned_tree===C.tree.sha&&observation.selected_operations.git_blob===I.roles["operations.json"].git_blob,"retained_materialization_observations","provenance");
return {schema:"p196.fixed176.actual-tree-result.v1",status:"PASS_ACTUAL_ADDITIVE_TREE",input:H.pin(inputRaw),candidate:I.candidate,base:B.base,conditions:{own,total:own+planned.conditions+aliases.conditions,planner:planned.conditions,prior_alias_membership:aliases.conditions,groups},counts:{A:2252,M:0,D:0,R:0,base_files:121874,target_files:124126,original_payloads:2237,English_copies:7,support:8,actual_changed_directories:266,existing_changed_directories:58,new_directories:208,selected_aliases:241,literal_immediate_boundaries:literalImmediate},complete_inverse_tree:BC.tree.sha,protected_roots:protectedRoots,directory_proof:directoryProof,unchanged_boundaries:unchangedBoundaries,actual_additions:additions,actual_aliases:aliases.selected,qualification:"All 121874 prior leaves are preserved through complete native changed-directory inverses and literal subtree boundaries; no global recursive census is repeated. Original mathematical bodies, status and workflow versions remain historical. No canonical/native/runtime/main acceptance, origin admission or capacity increase is inferred. Metadata successors are separate.",original_Actions_requests:0,ref_updates:0};
};