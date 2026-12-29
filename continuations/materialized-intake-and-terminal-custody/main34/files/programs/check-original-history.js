return function(H,R,G,N,netIdentity){
 const checks=[];const check=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const entry=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}:null;
 function raw(delta,label,expectedBefore,expectedAfter){
  const by=new Map(delta.raw_pairs.map(r=>[r.path,r])),seen=new Set(),ops=[],bounds=[];
  check(label+"/unique-raw-paths",by.size===delta.raw_pairs.length);
  function visit(path,before,after){const p=by.get(path);check(label+"/raw-present/"+path,!!p);if(!p)return;seen.add(path);
   check(label+"/raw-selectors/"+path,p.before===before&&p.after===after);
   check(label+"/raw-before/"+path,before===null?p.before_entries.length===0:R.treeHash(p.before_entries)===before);
   check(label+"/raw-after/"+path,after===null?p.after_entries.length===0:R.treeHash(p.after_entries)===after);
   const A=new Map(p.before_entries.map(e=>[e.path,e])),B=new Map(p.after_entries.map(e=>[e.path,e]));
   check(label+"/unique-entries/"+path,A.size===p.before_entries.length&&B.size===p.after_entries.length);
   for(const name of [...new Set([...A.keys(),...B.keys()])].sort()){
    const a=A.get(name)||null,b=B.get(name)||null,q=path?path+"/"+name:name;
    if(a&&b&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha){bounds.push({path:q,entry:entry(a)});continue;}
    if(a?.type==="tree"||b?.type==="tree"){
     if(a&&a.type!=="tree")ops.push({path:q,kind:"DELETE",before:entry(a),after:null});
     visit(q,a?.type==="tree"?a.sha:null,b?.type==="tree"?b.sha:null);
     if(b&&b.type!=="tree")ops.push({path:q,kind:"ADD",before:null,after:entry(b)});
    }else ops.push({path:q,kind:!a?"ADD":!b?"DELETE":"MODIFY",before:entry(a),after:entry(b)});
   }
  }
  visit("",expectedBefore,expectedAfter);
  check(label+"/all-raw-records-used",seen.size===by.size);
  const sort=rs=>rs.slice().sort((a,b)=>a.path.localeCompare(b.path));
  check(label+"/complete-operations",eq(sort(ops),sort(delta.operations)));
  check(label+"/complete-boundaries",eq(sort(bounds),sort(delta.unchanged_boundaries)));
  return ops;
 }
 const providers=[G.base_complete_provider,...G.commit_provider_records];
 for(const p of providers){check("whole-provider/"+p.parsed.sha,eq(H.pin(p.complete_provider_utf8),p.identity)&&eq(JSON.parse(p.complete_provider_utf8),p.parsed));}
 const C=new Map(providers.map(r=>[r.parsed.sha,r.parsed]));
 check("fixed17-linear-domain",G.commits.length===17&&G.base_commit==="9b8209e865bf78c5108dc6fa548de3c27adde983"&&G.head_commit==="7f5b07e918a796f320152df49987aa22bf8cdeca");
 const initial=new Map(),current=new Map(),versions=new Map(),events=[];let parent=G.base_commit;
 for(const c of G.commits){
  const p=C.get(c.commit),before=C.get(c.parent);check("commit-parent/"+c.index,p&&c.parent===parent&&eq(p.parents.map(r=>r.sha),[parent])&&p.tree.sha===c.tree);
  const ops=raw(c.delta,"commit"+c.index,before.tree.sha,c.tree);
  const root=c.delta.raw_pairs.find(r=>r.path==="");
  for(const name of ["lean","tools"]){const a=root.before_entries.find(e=>e.path===name),b=root.after_entries.find(e=>e.path===name);check("literal-active-root/"+c.index+"/"+name,eq(a,b));}
  for(const op of ops){
   check("allowed-original-domain/"+c.index+"/"+op.path,/^(?:research\/checkpoints\/2fda-native-symbolic\/checkpoint162_(?:continuation|native)\/|\.github\/|docs\/)/.test(op.path));
   if(!initial.has(op.path)){initial.set(op.path,op.before);current.set(op.path,op.before);}
   check("chronological-preimage/"+c.index+"/"+op.path,eq(current.get(op.path),op.before));current.set(op.path,op.after);
   events.push({transition:c.index,commit:c.commit,parent:c.parent,...op});
   for(const [side,e,commit,tree] of [["before",op.before,c.parent,before.tree.sha],["after",op.after,c.commit,c.tree]]){
    if(!e)continue;check("regular-original/"+c.index+"/"+op.path+"/"+side,e.type==="blob"&&["100644","100755"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0);
    const key=op.path+"\0"+e.mode+"\0"+e.sha;let v=versions.get(key);if(!v){v={path:op.path,mode:e.mode,git_blob:e.sha,bytes:e.size,occurrences:[]};versions.set(key,v);}
    v.occurrences.push({transition:c.index,side,commit,tree});
   }
  }parent=c.commit;
 }
 check("fixed-chain-head",parent===G.head_commit);
 const derived=[...initial.keys()].filter(path=>!eq(initial.get(path),current.get(path))).map(path=>({path,kind:!initial.get(path)?"ADD":!current.get(path)?"DELETE":"MODIFY",before:initial.get(path),after:current.get(path)}));
 const net=raw(N.net_delta,"net",N.base_tree,N.head_tree),sort=rs=>rs.slice().sort((a,b)=>a.path.localeCompare(b.path));
 check("chronological-composition-equals-net",eq(sort(derived),sort(net)));
 check("history-net-identity",eq(G.net_delta,netIdentity));
 check("net-counts",net.length===821&&net.filter(x=>x.path.startsWith("research/")).length===810&&net.filter(x=>x.path.startsWith(".github/")).length===3&&net.filter(x=>x.path.startsWith("docs/")).length===8);
 check("operation-occurrences",events.length===933);
 const versionRows=[...versions.values()].sort((a,b)=>(a.path+"\0"+a.git_blob).localeCompare(b.path+"\0"+b.git_blob));
 const docRows=versionRows.filter(r=>r.path.startsWith("docs/")),nonDocs=versionRows.filter(r=>!r.path.startsWith("docs/"));
 const unique=new Map();for(const r of nonDocs){const k=r.mode+"\0"+r.git_blob;if(!unique.has(k))unique.set(k,{mode:r.mode,git_blob:r.git_blob,bytes:r.bytes,path_versions:[]});unique.get(k).path_versions.push(r);}
 check("nongenerated-unique611",unique.size===611);
 return {schema:"p196.Main34.complete-original-history-validation.v1",base:G.base_commit,head:G.head_commit,checks,total:checks.length,failed:checks.filter(x=>!x.pass),events,versions:versionRows,nongenerated_bodies:[...unique.values()],generated_document_versions:docRows,counts:{commits:17,operation_occurrences:events.length,net_paths:net.length,path_versions:versionRows.length,nongenerated_versions:nonDocs.length,nongenerated_bodies:unique.size,nongenerated_bytes:[...unique.values()].reduce((s,r)=>s+r.bytes,0),generated_document_versions:docRows.length},native_execution:0};
};