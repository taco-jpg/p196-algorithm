return function(H,T,inputRaw){
const I=JSON.parse(inputRaw),checks=[];function c(ok,label){if(!ok)throw Error(label);checks.push(label);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
c(I.schema==="p196.fixed176.selected-current-alias-membership.input.v1","input_schema");
c(eq(H.pin(I.query_utf8),I.query_identity),"whole_query_identity");
const Q=JSON.parse(I.query_utf8),by=new Map(Q.tuples.map(q=>[q.index,q]));
c(Q.tuples.length===2478&&by.size===2478,"complete_typed_query_domain");
c(I.base.commit==="09ba20ed4e311a3aff58ee99c63c56d46b18230f"&&I.base.tree==="4786488432d04cc2d9b09577772a367b4ee2fea9"&&I.base.files===121874,"exact_current_base");
c(eq(H.pin(I.complete_commit.complete_provider_utf8),I.complete_commit.identity),"whole_commit_provider");
const C=JSON.parse(I.complete_commit.complete_provider_utf8);
c(C.sha===I.base.commit&&C.tree.sha===I.base.tree&&C.parents.length===1&&C.parents[0].sha===I.prior_base.commit,"actual_commit_parent_tree");
const trees=new Map();
for(const p of I.providers){
 c(eq(H.pin(p.complete_provider_utf8),p.identity),"whole_directory:"+p.sha);
 const D=JSON.parse(p.complete_provider_utf8);
 c(D.sha===p.sha&&D.truncated===false,"directory_provider_domain:"+p.sha);
 c(T(H,D.tree).sha===p.sha,"native_directory_hash:"+p.sha);
 c(!trees.has(p.sha),"unique_directory_provider:"+p.sha);trees.set(p.sha,D);
}
const paths=new Map();
for(const d of I.directories){c(!paths.has(d.path),"unique_directory_path:"+d.path);paths.set(d.path,d.sha);}
c(paths.get("")===I.base.tree,"current_root");
for(const d of I.directories){
 c(trees.has(d.sha),"whole_directory_present:"+d.path);
 if(d.path==="")continue;
 const slash=d.path.lastIndexOf("/"),parent=slash<0?"":d.path.slice(0,slash),name=d.path.slice(slash+1);
 const D=trees.get(paths.get(parent)),e=D?.tree.find(x=>x.path===name);
 c(e?.mode==="040000"&&e.type==="tree"&&e.sha===d.sha,"ancestor_membership:"+d.path);
}
const seen=new Set(),leaves=[];
for(const s of I.selected){
 c(!seen.has(s.query_index),"unique_selected_query:"+s.query_index);seen.add(s.query_index);
 c(by.has(s.query_index)&&eq(by.get(s.query_index).tuple,s.tuple),"original_query_tuple:"+s.query_index);
 c(s.current_path===s.locator.path&&eq(s.tuple,s.locator.tuple),"exact_selected_locator:"+s.query_index);
 const slash=s.current_path.lastIndexOf("/"),dir=slash<0?"":s.current_path.slice(0,slash),name=s.current_path.slice(slash+1);
 const D=trees.get(paths.get(dir)),e=D?.tree.find(x=>x.path===name);
 c(!!e&&eq([e.mode,e.type,e.sha,e.size],s.tuple),"current_typed_leaf:"+s.current_path);
 leaves.push({query_index:s.query_index,current_path:s.current_path,tuple:s.tuple});
}
c(I.selected.length===241,"selected241_domain");
c(Array.isArray(I.refused_locators)&&I.refused_locators.length===0,"no_refused_selected_locators");
c(I.providers.length===154&&I.directories.length===154,"provider154_domain");
const unresolved=Q.tuples.filter(q=>!seen.has(q.index)).map(q=>q.index);
c(unresolved.length===2237,"remaining_explicit_query_domain");
return {schema:"p196.fixed176.selected-current-alias-membership.result.v1",status:"PASS_SELECTED_MEMBERSHIP",input:H.pin(inputRaw),base:I.base,query:I.query_identity,conditions:checks.length,selected:leaves,unmatched_within_selected_locators:unresolved,counts:{selected:241,remaining_query_contents:2237,directories:154,providers:154},qualification:I.qualification,original_Actions_requests:0,ref_updates:0};
};