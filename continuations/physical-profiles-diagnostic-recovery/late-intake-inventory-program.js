
return async function inventoryLateHistory() {
  const repo = "taco-jpg/p196-algorithm";
  const H = new Function(load("root275BoundedHashHelperSource"))();
  const T = new Function("H","tools","store","load",load("cloudTreeSource"))(H,tools,store,load);
  const inFlight = new Map();
  let active=0; const waiters=[];
  async function slot(fn) {
    if(active<6) active++;
    else await new Promise(resolve=>waiters.push(resolve));
    try {return await fn();} finally {const next=waiters.shift(); if(next) next(); else active--;}
  }
  async function tree(sha) {
    if(sha===null) return [];
    const saved=load("late_intake_raw_tree_"+sha)||load("tree_"+sha);
    if(saved && saved.fresh_actual && saved.sha===sha && T.hashTree(saved.entries)===sha) return saved.entries;
    if(inFlight.has(sha)) return inFlight.get(sha);
    const promise=slot(async()=>{
      const n=(load("late_intake_raw_tree_HTTP_count")||0)+1;
      if(n>1200) throw Error("Finite original-tree inventory bound reached");
      store("late_intake_raw_tree_HTTP_count",n);
      const result=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/trees/"+sha});
      store("late_intake_raw_tree_provider_"+sha,result);
      if(result.isError) throw Error("Original tree provider failure; no automatic retry: "+sha);
      const d=JSON.parse(result.structuredContent.content);
      if(d.truncated||d.sha!==sha||T.hashTree(d.tree)!==sha) throw Error("Original tree identity mismatch: "+sha);
      const row={sha,entries:d.tree,fresh_actual:true};
      store("late_intake_raw_tree_"+sha,row);
      return d.tree;
    });
    inFlight.set(sha,promise);
    return promise;
  }
  async function diff(before,after,path,rows,raw) {
    if(before===after) return;
    const pair=await Promise.all([tree(before),tree(after)]);
    raw.push({path,before,after});
    const a=new Map(pair[0].map(e=>[e.path,e])),b=new Map(pair[1].map(e=>[e.path,e]));
    const names=Array.from(new Set([...a.keys(),...b.keys()])).sort();
    const children=[];
    for(const name of names) {
      const x=a.get(name)||null,y=b.get(name)||null,p=path?path+"/"+name:name;
      if(x&&y&&x.sha===y.sha&&x.mode===y.mode&&x.type===y.type) continue;
      if((!x||x.type==="tree")&&(!y||y.type==="tree")) {children.push([x?.sha||null,y?.sha||null,p]);continue;}
      if((x&&x.type!=="blob")||(y&&y.type!=="blob")) throw Error("Unsupported type transition at "+p);
      for(const e of [x,y])if(e&&!["100644","100755","120000"].includes(e.mode))throw Error("Unsupported mode at "+p);
      rows.push({path:p,before:x?{git_blob:x.sha,bytes:x.size,mode:x.mode}:null,after:y?{git_blob:y.sha,bytes:y.size,mode:y.mode}:null});
    }
    const results=await Promise.allSettled(children.map(c=>diff(c[0],c[1],c[2],rows,raw)));
    for(const r of results)if(r.status!=="fulfilled")throw r.reason;
  }
  const output=[];
  for(const lane of ["nongrowth","conditional"]) {
    const history=load("late_intake_history_"+lane).slice().reverse();
    let base=load("late_intake_"+lane+"_base_commit");
    for(const commit of history) {
      const key="late_intake_exact_delta_"+commit.sha;
      let saved=load(key);
      if(!saved) {
        const rows=[],raw=[];
        await diff(base.tree.sha,commit.tree.sha,"",rows,raw);
        rows.sort((a,b)=>a.path.localeCompare(b.path));
        raw.sort((a,b)=>a.path.localeCompare(b.path));
        saved={lane,commit:commit.sha,tree:commit.tree.sha,parent:base.sha,parent_tree:base.tree.sha,message:commit.message,rows,raw};
        store(key,saved);
      }
      output.push(saved);base=commit;
    }
  }
  store("late_intake_exact_deltas",output);
  return {commits:output.length,changed_path_versions:output.reduce((n,x)=>n+x.rows.length,0),HTTP_tree_reads:load("late_intake_raw_tree_HTTP_count"),lanes:["nongrowth","conditional"].map(lane=>({lane,commits:output.filter(x=>x.lane===lane).length,changed_path_versions:output.filter(x=>x.lane===lane).reduce((n,x)=>n+x.rows.length,0)}))};
};