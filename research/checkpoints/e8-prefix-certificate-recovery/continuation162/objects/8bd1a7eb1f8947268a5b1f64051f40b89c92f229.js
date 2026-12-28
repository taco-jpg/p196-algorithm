function VerifyCollectorWhole(I,G){
 const checks=[];const ck=(id,ok,detail)=>checks.push({check:id,result:ok?"PASS":"FAIL",detail}),trees=new Map(I.trees.map(t=>[t.sha,t])),expected=new Map(I.expected_additions.map(r=>[r.path,r])),found=new Map(),paths=[];
 ck("sole_fixed_parent",I.candidate_commit.parents.length===1&&I.candidate_commit.parents[0].sha===I.parent_commit.sha,I.parent_commit.sha);
 ck("candidate_tree_binding",I.candidate_commit.tree.sha===I.candidate.tree,I.candidate.tree);
 ck("parent_tree_binding",I.parent_commit.tree.sha===I.candidate.parent_tree,I.candidate.parent_tree);
 for(const t of I.trees){ck("complete_canonical_node:"+t.sha,!t.truncated&&G.treeHash(t.tree)===t.sha,{entries:t.tree.length});ck("unique_node_children:"+t.sha,new Set(t.tree.map(x=>x.path)).size===t.tree.length,null);}
 function walk(oldsha,newsha,path){if(oldsha===newsha)return;const A=oldsha?trees.get(oldsha):{tree:[]},B=trees.get(newsha);ck("node_available:"+path,!!A&&!!B,{oldsha,newsha});if(!A||!B)return;paths.push(path);const m=new Map(A.tree.map(e=>[e.path,e])),n=new Map(B.tree.map(e=>[e.path,e]));
 for(const [name,e]of m){const y=n.get(name);ck("old_edge_preserved:"+path+name,!!y&&e.mode===y.mode&&e.type===y.type,{before:e,after:y});}
 for(const [name,e]of n){const x=m.get(name),p=path+name;if(x&&x.sha===e.sha&&x.type===e.type&&x.mode===e.mode){ck("unchanged_edge:"+p,true,{sha:e.sha,mode:e.mode,type:e.type});continue;}
 if(e.type==="tree"){ck("directory_mode:"+p,e.mode==="040000",e.mode);walk(x?.sha||null,e.sha,p+"/");}else{const wanted=expected.get(p);ck("new_regular_leaf:"+p,!x&&e.type==="blob"&&e.mode==="100644",e);ck("exact_listed_leaf:"+p,!!wanted&&wanted.git_blob===e.sha&&wanted.bytes===e.size,{actual:e,expected:wanted});found.set(p,e);}}
 }
 walk(I.parent_commit.tree.sha,I.candidate_commit.tree.sha,"");
 ck("exact_addition_count",found.size===expected.size,{actual:found.size,expected:expected.size});
 for(const p of expected.keys())ck("expected_path_present:"+p,found.has(p),p);
 for(const r of I.runtime_checkout){const e=found.get(r.path);ck("checkout_exact:"+r.path,!!e&&e.sha===r.git_blob&&e.size===r.bytes&&e.mode==="100644",r);}
 ck("workflow_present",found.has(I.workflow_path),I.workflow_path);
 const failed=checks.filter(x=>x.result!=="PASS");return{schema:"p196.e8.leading716-crop623-native02-first-result-collector-whole-checks.v1",status:failed.length?"FAIL":"PASS",check_count:checks.length,failed_count:failed.length,checks,summary:{changed_complete_nodes:paths.length,additions:found.size,overwrites:0,deletions:0,runtime_checkout_leaves:I.runtime_checkout.length},canonical_paths:paths,ref_writes:0,opaque_reads:0};
}
