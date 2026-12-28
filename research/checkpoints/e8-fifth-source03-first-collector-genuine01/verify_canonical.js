function verifyFifthCollectorCanonical(h,whole,publication,bindings,fresh,G){
 const checks=[],c=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);},norm=a=>a.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parentOf=p=>p.split("/").slice(0,-1).join("/");
 for(const[id,t]of Object.entries(fresh.trees))c("full fresh canonical "+id,t.sha===id&&!t.truncated&&G.treeHash(t.tree)===id);
 function overlay(label,w){const cm=fresh.commits[w.subject.sha],pm=fresh.commits[w.parent.sha],ns=w.changed_nodes,selected=w.added_files,nodes=new Map(ns.map(n=>[n.path,n])),expected=new Map();
 c(label+" commit tree",cm.sha===w.subject.sha&&cm.tree.sha===w.subject.tree.sha&&cm.tree.sha===w.predicted_tree);
 c(label+" fixed sole parent",cm.parents.length===1&&cm.parents[0].sha===pm.sha&&pm.tree.sha===w.parent.tree.sha);
 c(label+" unique additive paths",selected.length===w.additions&&new Set(selected.map(x=>x.path)).size===selected.length);
 for(const n of [...ns].sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.length-a.path.length)){const before=n.before?fresh.trees[n.before].tree:[],after=fresh.trees[n.after].tree,out=new Map(before.map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
 c(label+" author complete current "+n.path,eq(norm(after),norm(w.complete_nodes[n.after].tree)));if(n.before)c(label+" author complete parent "+n.path,eq(norm(before),norm(w.complete_nodes[n.before].tree)));
 for(const f of selected.filter(f=>parentOf(f.path)===n.path)){const name=f.path.split("/").at(-1);c(label+" new regular file "+f.path,!out.has(name)&&f.type==="blob"&&f.mode==="100644");out.set(name,{path:name,type:f.type,mode:f.mode,sha:f.sha});}
 for(const child of ns.filter(x=>x.path!==""&&parentOf(x.path)===n.path)){const name=child.path.split("/").at(-1),old=out.get(name);c(label+" child original "+child.path,child.before?old?.sha===child.before&&old.type==="tree":!old);out.set(name,{path:name,type:"tree",mode:"040000",sha:expected.get(child.path)});}
 const entries=[...out.values()],sha=G.treeHash(entries);expected.set(n.path,sha);c(label+" independently complete overlay "+n.path,sha===n.after&&eq(norm(entries),norm(after)));
 for(const e of before){const q=n.path?n.path+"/"+e.path:e.path,child=nodes.get(q),a=after.find(x=>x.path===e.path);c(label+" preserve prior "+q,!!a&&a.mode===e.mode&&a.type===e.type&&a.sha===(child?expected.get(q):e.sha));}}
 c(label+" independently derived root",expected.get("")===cm.tree.sha);
 for(const f of selected){let id=cm.tree.sha,found=null;for(const part of f.path.split("/")){found=fresh.trees[id]?.tree.find(x=>x.path===part);if(!found)break;id=found.sha;}c(label+" final path "+f.path,!!found&&found.sha===f.sha&&found.type===f.type&&found.mode===f.mode);}
 c(label+" no undeclared replacement",w.overwrites===0&&w.deletions===0);
 return{commit:cm.sha,tree:cm.tree.sha,parent:pm.sha,additions:selected.length,changed_nodes:ns.length};}
 const current=overlay("candidate",whole),closure=overlay("author closure",publication);
 c("selected exact candidate",current.commit===h.candidate.commit&&current.tree===h.candidate.tree&&current.parent===h.candidate.sole_parent&&current.additions===34&&current.changed_nodes===11);
 c("selected exact closure",closure.commit===h.detached.commit&&closure.tree===h.detached.tree&&closure.parent===h.candidate.commit&&closure.additions===7&&closure.changed_nodes===5);
 const bc=fresh.commits[h.executed_baseline.commit];c("executed baseline tree",bc.tree.sha===h.executed_baseline.tree);
 const pc=fresh.commits[h.producer.head];c("producer known actual control commit",pc.sha===h.producer.head);
 for(const bind of bindings){c("source authority root "+bind.role,bind.root===(bind.role==="prepared_source_in_fixed_parent"?h.candidate.parent_tree:h.executed_baseline.tree));let id=bind.root,leaf;for(const part of bind.path.split("/")){leaf=fresh.trees[id]?.tree.find(x=>x.path===part);c("fresh deployed path "+bind.role+"/"+part,!!leaf);id=leaf.sha;}c("exact deployed leaf "+bind.role,leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===bind.pin.git_blob);}
 c("one runtime checkout leaf",whole.runtime_checkout_paths.length===1&&whole.runtime_checkout_paths[0]===h.publisher_path);
 return{schema:"p196.fifth-source03-collector.independent-canonical.v1",status:"PASS",passed:checks.length,failed:0,checks,candidate:current,author_closure:closure,full_fresh_trees:Object.keys(fresh.trees).length,full_fresh_commits:Object.keys(fresh.commits).length,original_requests:0,compiler_calls:0,ref_writes:0};
}