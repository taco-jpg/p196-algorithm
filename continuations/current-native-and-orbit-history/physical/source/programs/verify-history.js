return function verifyHistory(H,T,G){
 const checks=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,detail){checks.push([name,!!ok]);if(!ok)failures.push({name,detail});}
 const pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const entry=e=>e?{mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{bytes:e.bytes??e.size}:{})}:null;
 const rows=a=>a.map(e=>({path:e.path,...entry(e)})).sort((a,b)=>a.path.localeCompare(b.path,"en"));
 const trees=new Map(G.raw_trees.map(x=>[x.sha,x.entries]));
 check("257 complete original raw tree identities",trees.size===257&&trees.size===G.raw_trees.length);
 for(const x of G.raw_trees){check("raw tree "+x.sha,T(H,x.entries).sha===x.sha);check("unique raw entries "+x.sha,new Set(x.entries.map(e=>e.path)).size===x.entries.length);check("typed raw modes "+x.sha,x.entries.every(e=>e.type==="tree"?e.mode==="040000":e.type==="blob"&&["100644","100755"].includes(e.mode)&&Number.isSafeInteger(e.bytes??e.size)));}
 const commits=G.commits.map(x=>({pin:x.provider_body_pin,raw:x.complete_provider_utf8,doc:JSON.parse(x.complete_provider_utf8),sha:x.sha}));
 check("ten original commit providers",commits.length===10);
 for(let i=0;i<commits.length;i++){const c=commits[i];check("commit provider whole "+c.sha,pinEq(H.pin(c.raw),c.pin));check("commit selector "+c.sha,c.doc.sha===c.sha);check("commit tree held "+c.sha,trees.has(c.doc.tree.sha));if(i)check("sole chronological parent "+c.sha,c.doc.parents.length===1&&c.doc.parents[0].sha===commits[i-1].sha);}
 check("fixed original base",commits[0].sha===G.scope.original_base);
 check("fixed original head",commits.at(-1).sha===G.scope.original_head&&commits.at(-1).doc.tree.sha===G.scope.original_head_tree);
 const same=(a,b)=>eq(entry(a),entry(b));
 function compute(before,after,path=""){
  const old=before?trees.get(before):[],now=after?trees.get(after):[];
  if(!old||!now)throw Error("Missing changed raw tree at "+path);
  const pairs=[{path,before,after,before_entries:old,after_entries:now}],ops=[],boundaries=[];
  const bm=new Map(old.map(e=>[e.path,e])),am=new Map(now.map(e=>[e.path,e]));
  for(const n of [...new Set([...bm.keys(),...am.keys()])].sort()){
   const b=bm.get(n)||null,a=am.get(n)||null,p=path?path+"/"+n:n;
   if(same(a,b)){boundaries.push({path:p,entry:{path:n,...entry(b)}});continue;}
   if((!b||b.type==="tree")&&(!a||a.type==="tree")){
    const r=compute(b?.sha||null,a?.sha||null,p);pairs.push(...r.pairs);ops.push(...r.ops);boundaries.push(...r.boundaries);
   }else if((!b||b.type==="blob")&&(!a||a.type==="blob"))ops.push({path:p,kind:!b?"ADD":!a?"DELETE":"MODIFY",before:entry(b),after:entry(a)});
   else throw Error("Unselected file/directory replacement at "+p);
  }
  return {pairs,ops,boundaries};
 }
 const order=a=>a.slice().sort((x,y)=>x.path.localeCompare(y.path,"en"));
 const stages=[...G.chronological,G.net],counts=[[80,2,0],[48,2,0],[45,2,0],[613,8,0],[12,8,0],[43,2,0],[7,1,0],[106,8,0],[0,7,0],[954,15,0]];
 check("nine chronological stages",G.chronological.length===9);
 for(let i=0;i<stages.length;i++){
  const s=stages[i],r=compute(s.before_tree,s.after_tree),tag="stage "+s.name;
  const before=commits.find(c=>c.sha===s.before_commit),after=commits.find(c=>c.sha===s.after_commit);
  check(tag+" exact provider before",before?.doc.tree.sha===s.before_tree);
  check(tag+" exact provider after",after?.doc.tree.sha===s.after_tree);
  if(i<9)check(tag+" exact chronological selectors",s.before_commit===commits[i].sha&&s.after_commit===commits[i+1].sha);
  check(tag+" complete leaf delta",eq(order(r.ops),order(s.operations)));
  check(tag+" complete raw pair path domain",eq(r.pairs.map(p=>p.path).sort(),s.raw_pairs.map(p=>p.path).sort()));
  check(tag+" complete unchanged boundaries",eq(order(r.boundaries),order(s.unchanged_boundaries.map(b=>({path:b.path,entry:{path:b.entry.path,...entry(b.entry)}})))));
  check(tag+" typed counts",eq(["ADD","MODIFY","DELETE"].map(k=>r.ops.filter(o=>o.kind===k).length),counts[i]));
  const pm=new Map(s.raw_pairs.map(p=>[p.path,p]));
  for(const p of r.pairs){
   const q=pm.get(p.path);check(tag+" complete before "+p.path,!!q&&q.before===p.before&&eq(rows(q.before_entries),rows(p.before_entries)));check(tag+" complete after "+p.path,!!q&&q.after===p.after&&eq(rows(q.after_entries),rows(p.after_entries)));
   if(p.before)check(tag+" inverse root "+p.path,T(H,p.before_entries).sha===p.before);
   if(p.after)check(tag+" forward root "+p.path,T(H,p.after_entries).sha===p.after);
  }
  const reverse=compute(s.after_tree,s.before_tree);
  check(tag+" complete inverse leaves",eq(order(reverse.ops),order(s.operations.map(o=>({path:o.path,kind:o.kind==="ADD"?"DELETE":o.kind==="DELETE"?"ADD":"MODIFY",before:o.after,after:o.before})))));
 }
 check("994 chronological operations",G.chronological.reduce((n,s)=>n+s.operations.length,0)===994);
 check("969 net operations",G.net.operations.length===969);
 check("191 net changed raw directories",G.net.raw_pairs.length===191);
 check("453 net unchanged typed boundaries",G.net.unchanged_boundaries.length===453);
 const versions=new Map();
 for(const s of G.chronological)for(const o of s.operations){if(!o.after)continue;const k=o.path+"|"+o.after.mode+"|"+o.after.sha;if(!versions.has(k))versions.set(k,{path:o.path,identity:o.after,first_commit:s.after_commit,commits:[]});versions.get(k).commits.push(s.after_commit);}
 check("994 complete original path versions",versions.size===994&&G.original_versions.length===994);
 for(const v of G.original_versions){const x=versions.get(v.path+"|"+v.identity.mode+"|"+v.identity.sha);check("literal version chronology "+v.path+"@"+v.identity.sha,eq(x,v));}
 const generated=G.original_versions.filter(x=>x.path.startsWith("docs/")),nongenerated=G.original_versions.filter(x=>!x.path.startsWith("docs/"));
 check("seven generated original versions",generated.length===7&&G.generated_document_versions.length===7);
 check("987 nongenerated original versions",nongenerated.length===987);
 const unique=new Map();for(const v of nongenerated){const k=v.identity.mode+"|"+v.identity.sha;if(!unique.has(k))unique.set(k,{mode:v.identity.mode,sha:v.identity.sha,bytes:v.identity.bytes,roles:[]});unique.get(k).roles.push({path:v.path,first_commit:v.first_commit,commits:v.commits});}
 check("714 complete unique nongenerated identities",unique.size===714&&G.body_custody.length===714);
 for(const b of G.body_custody){const u=unique.get(b.mode+"|"+b.identity.git_blob);check("body role coverage "+b.identity.git_blob,!!u&&u.bytes===b.identity.bytes&&eq(u.roles,b.roles));check("body complete three-part pin "+b.identity.git_blob,/^[0-9a-f]{64}$/.test(b.identity.sha256)&&/^[0-9a-f]{40}$/.test(b.identity.git_blob));check("explicit body custody "+b.identity.git_blob,!!b.custody&&typeof b.custody.kind==="string");}
 check("646 new complete bodies",G.body_custody.filter(x=>x.custody.kind!=="accepted-Main34-complete-body-reuse").length===646);
 check("68 exact prior body reuses",G.body_custody.filter(x=>x.custody.kind==="accepted-Main34-complete-body-reuse").length===68);
 check("55,703,893 unique original bytes",G.body_custody.reduce((s,b)=>s+b.identity.bytes,0)===55703893);
 for(const v of G.generated_document_versions){check("generated history identity "+v.path,generated.some(x=>x.path===v.path&&eq(x.identity,v.identity)));check("generated new hash remains unclaimed "+v.path,v.whole_payload_sha256_here===null);}
 const b=trees.get(commits[0].doc.tree.sha),a=trees.get(commits.at(-1).doc.tree.sha);
 check("only original workflow docs research roots changed",eq(a.filter(e=>!same(e,b.find(x=>x.path===e.path))).map(e=>e.path).sort(),[".github","docs","research"]));
 check("no new canonical native claim",G.new_canonical_native_acceptance===null&&G.actual_candidate===null&&G.scope.actual_candidate===null&&G.scope.authority===null&&G.scope.runtime===null);
 return {schema:"p196.main35.history-checks.v1",checks,failures,total:checks.length,passed:checks.length-failures.length,actual_execution:"JavaScript static complete-source and raw-Git reconstruction only",python_or_native_executed:false};
}