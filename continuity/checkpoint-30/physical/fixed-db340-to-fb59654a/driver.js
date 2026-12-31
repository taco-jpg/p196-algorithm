return async function(H,T,IO,G,store,load,config){
 const stem=config.stem;let D=load(stem+":state");
 if(!D){const before=await G.get("commit",config.before),after=await G.get("commit",config.after);D={schema:"p196.fixed-original-catchup-delta.v1",status:"READING_COMPLETE_IMMUTABLE_TREES",before:{commit:config.before,tree:before.parsed.tree.sha},after:{commit:config.after,tree:after.parsed.tree.sha},commit_providers:[before,after],queue:[{path:"",before:before.parsed.tree.sha,after:after.parsed.tree.sha}],directories:[],changes:[],unchanged_boundaries:[],provider_observations:0};store(stem+":state",D);}
 if(D.before.commit!==config.before||D.after.commit!==config.after)throw Error("FIXED_ORIGINAL_CUT");
 const same=(a,b)=>a&&b&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha;
 for(let batchNumber=0;D.queue.length&&batchNumber<12;batchNumber++){
  const queued=D.queue.slice(0,8);
  const rows=await Promise.allSettled(queued.map(async q=>({q,before:q.before?await G.get("tree",q.before):null,after:q.after?await G.get("tree",q.after):null})));
  if(rows.some(r=>r.status!=="fulfilled")){store(stem+":read-failures",rows.map((r,i)=>r.status==="rejected"?{path:queued[i].path,error:String(r.reason)}:{path:queued[i].path,ok:true}));throw Error("Incomplete original directory batch");}
  D.queue.splice(0,queued.length);
  for(const item of rows){const {q,before,after}=item.value;D.directories.push({path:q.path,before:q.before,after:q.after,before_provider:before,after_provider:after});D.provider_observations+=Number(!!before)+Number(!!after);
   const bm=new Map((before?.parsed.tree||[]).map(x=>[x.path,x])),am=new Map((after?.parsed.tree||[]).map(x=>[x.path,x]));
   for(const name of [...new Set([...bm.keys(),...am.keys()])].sort()){
    const b=bm.get(name)||null,a=am.get(name)||null,path=q.path?q.path+"/"+name:name;
    if(same(b,a)){if(b.type==="blob"&&b.size!==a.size)throw Error("SAME_GIT_BLOB_SIZE_DISAGREEMENT");D.unchanged_boundaries.push({path,entry:b});continue;}
    if(b?.type==="tree"||a?.type==="tree"){if(b&&b.type!=="tree"||a&&a.type!=="tree")throw Error("EXPLICIT_TREE_LEAF_TRANSITION_REQUIRED:"+path);D.queue.push({path,before:b?.sha||null,after:a?.sha||null});}
    else D.changes.push({path,kind:b?(a?"M":"D"):"A",before:b,after:a});
   }
  }store(stem+":state",D);
 }
 if(D.queue.length)return {status:"READING",complete_directories:D.directories.length,queued:D.queue.length,changes:D.changes.length};
 D.status="COMPLETE_EXACT_ORIGINAL_TREE_DELTA";D.counts=D.changes.reduce((a,c)=>(a[c.kind]++,a),{A:0,M:0,D:0});store(stem+":state",D);
 const memo=new Map();for(const p of D.commit_providers)memo.set(p.complete_provider_utf8,p.identity);for(const d of D.directories)for(const key of ["before_provider","after_provider"]){const p=d[key];if(p)memo.set(p.complete_provider_utf8,p.identity);}
 const MH={...H,pin:body=>memo.has(body)?memo.get(body):H.pin(body)},checker=load("original-delta:checker").body||load("original-delta:checker");
 const replay=new Function(checker)()(MH,T,D);
 const delta=await IO.host(JSON.stringify(D,null,2)+"\n",stem+"-delta"),result=await IO.host(JSON.stringify(replay,null,2)+"\n",stem+"-replay");
 const complete={delta:delta.identity,replay:result.identity,before:D.before,after:D.after,counts:D.counts,directories:D.directories.length,conditions:replay.condition_count};store(stem+":complete",complete);store(stem+":delta-body",delta);store(stem+":replay-body",result);return {status:"COMPLETE",...complete};
};