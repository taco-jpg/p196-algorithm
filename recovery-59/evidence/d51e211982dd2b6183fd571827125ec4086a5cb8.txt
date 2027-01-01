return function(H,T,IO,store,load){
 const K="ULI:A946:collection",MAX_PACK=650000;
 let S=load(K)||{schema:"p196.fixed-later-main-complete-tree-collection.v1",provider_index:{},provider_packs:[],pending:[],pending_bytes:0,stages:[],current:null,failures:[]};
 const local=new Map(),packCache=new Map(),flights=new Map();let writeChain=Promise.resolve();
 function save(){store(K,S);}
 async function flush(){if(!S.pending.length)return;const n=S.provider_packs.length+1,role="history/providers-"+String(n).padStart(3,"0")+".json";
 const raw=JSON.stringify({schema:"p196.complete-original-tree-providers.v1",records:S.pending},null,2)+"\n";
 const pin=await IO.publish(role,raw);S.provider_packs.push({role,identity:pin,records:S.pending.length});
 for(let i=0;i<S.pending.length;i++){const x=S.pending[i];S.provider_index[x.sha]={identity:x.identity,role,entry:i};}
 S.pending=[];S.pending_bytes=0;save();}
 async function tree(sha){if(!sha)return null;if(local.has(sha))return local.get(sha);if(flights.has(sha))return flights.get(sha);
 const work=(async()=>{let r;const found=S.provider_index[sha];
 if(found){if(found.role===null){r=S.pending[found.entry];}else{let raw=packCache.get(found.role);if(!raw){const q=S.provider_packs.find(x=>x.role===found.role);raw=await IO.blob(q.identity);if(packCache.size>=3)packCache.delete(packCache.keys().next().value);packCache.set(found.role,raw);}r=JSON.parse(raw).records[found.entry];}
 if(!r||r.sha!==sha||JSON.stringify(H.pin(r.complete_provider_utf8))!==JSON.stringify(found.identity))throw Error("PROVIDER_PACK_JOIN:"+sha);
 }else{const q=await IO.provider("trees",sha);r={sha,...q};const p=JSON.parse(r.complete_provider_utf8);if(p.truncated!==false||!Array.isArray(p.tree)||T(H,p.tree).sha!==sha)throw Error("COMPLETE_TYPED_RAW_TREE:"+sha);
 await(writeChain=writeChain.then(async()=>{const size=H.utf8(JSON.stringify(r)).length;if(S.pending_bytes+size>MAX_PACK&&S.pending.length)await flush();
 S.provider_index[sha]={identity:r.identity,role:null,entry:S.pending.length};S.pending.push(r);S.pending_bytes+=size;save();}));}
 local.set(sha,r);return r;})();flights.set(sha,work);
 try{return await work;}finally{flights.delete(sha);}}
 function eq(a,b){return JSON.stringify(a?{path:a.path,mode:a.mode,type:a.type,sha:a.sha}:null)===JSON.stringify(b?{path:b.path,mode:b.mode,type:b.type,sha:b.sha}:null);}
 async function begin(label,beforeRec,afterRec){if(S.current)throw Error("STAGE_ALREADY_ACTIVE");const b=JSON.parse(beforeRec.complete_provider_utf8),a=JSON.parse(afterRec.complete_provider_utf8);
 S.current={label,before:{commit:b.sha,tree:b.tree.sha},after:{commit:a.sha,tree:a.tree.sha},commit_providers:[beforeRec,afterRec],queue:[{path:"",before:b.tree.sha,after:a.tree.sha}],directories:[],changes:[],unchanged_boundaries:[]};save();}
 async function step(limit=40){const D=S.current;if(!D)throw Error("NO_STAGE");
 let n=0;while(D.queue.length&&n<limit){if(n%8===0){const pre=await Promise.allSettled(D.queue.slice(0,Math.min(8,limit-n)).flatMap(q=>[tree(q.before),tree(q.after)]));const fail=pre.filter(x=>x.status==="rejected");if(fail.length)throw Error("BOUNDED_PREFETCH:"+fail.map(x=>String(x.reason)).join("|"));}const q=D.queue[0],rr=await Promise.allSettled([tree(q.before),tree(q.after)]);if(rr.some(x=>x.status!=="fulfilled"))throw Error("TREE_PAIR:"+q.path+":"+rr.filter(x=>x.status==="rejected").map(x=>String(x.reason)).join("|"));
 const [br,ar]=rr.map(x=>x.value);const b=br?JSON.parse(br.complete_provider_utf8).tree:[],a=ar?JSON.parse(ar.complete_provider_utf8).tree:[],bm=new Map(b.map(x=>[x.path,x])),am=new Map(a.map(x=>[x.path,x]));
 const dir={...q,before_provider:br?br.identity:null,after_provider:ar?ar.identity:null};
 for(const name of [...new Set([...bm.keys(),...am.keys()])].sort()){const x=bm.get(name)||null,y=am.get(name)||null,path=q.path?q.path+"/"+name:name;
 if(eq(x,y)){D.unchanged_boundaries.push({path,entry:x});continue;}
 if(x?.type==="tree"||y?.type==="tree"){if(x&&x.type!=="tree"||y&&y.type!=="tree")throw Error("TYPE_REPLACEMENT_REQUIRES_EXPLICIT_REVIEW:"+path);D.queue.push({path,before:x?.sha||null,after:y?.sha||null});}
 else{for(const z of [x,y])if(z&&(!["100644","100755"].includes(z.mode)||z.type!=="blob"||!Number.isSafeInteger(z.size)||z.size<0))throw Error("TYPED_LEAF:"+path);D.changes.push({path,kind:x?(y?"M":"D"):"A",before:x,after:y});}}
 D.directories.push(dir);D.queue.shift();n++;save();}
 return{label:D.label,processed:n,directories:D.directories.length,remaining:D.queue.length,changes:D.changes.length,providers:Object.keys(S.provider_index).length};}
 async function finish(checker){const D=S.current;if(!D||D.queue.length)throw Error("INCOMPLETE_STAGE");const full={...D,directories:[]};for(const d of D.directories){const br=await tree(d.before),ar=await tree(d.after);full.directories.push({...d,before_provider:br?{identity:br.identity,complete_provider_utf8:br.complete_provider_utf8}:null,after_provider:ar?{identity:ar.identity,complete_provider_utf8:ar.complete_provider_utf8}:null});}
 const result=checker(H,T,full),role="history/stage-"+D.label+".json",resultRole="history/stage-"+D.label+"-result.json";await flush();const deltaPin=await IO.publish(role,JSON.stringify(D,null,2)+"\n"),resultPin=await IO.publish(resultRole,JSON.stringify(result,null,2)+"\n");const summary={label:D.label,before:D.before,after:D.after,delta:{role,identity:deltaPin},result:{role:resultRole,identity:resultPin},counts:result.counts,directories:result.directories,conditions:result.condition_count};S.stages.push(summary);S.current=null;save();return summary;}
 return{begin,step,finish,flush,state:()=>S};
};
