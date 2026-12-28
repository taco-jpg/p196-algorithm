(function Q13Prep03IndependentPhysical(I,B,H,G){
 const checks=[],ck=(label,c)=>checks.push({label,pass:c===true}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),read=k=>JSON.parse(B[I.extra[k].git_blob]),ci=read("canonical_inputs"),rt=read("runtime"),manifest=read("manifest"),custody=read("custody"),handoff=read("handoff"),author=read("author"),rb=read("readbacks"),fresh=I.fresh,plan=ci.plan,norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),byPath=Object.fromEntries(plan.nodes.map(x=>[x.path,x])),nodes={},parents={};
 ck("selected candidate exact",fresh.commit.sha==="53650936a7327724b2ccde1d65920dbbff05a897"&&fresh.commit.tree.sha==="73d0d8388cafe559cc1713bf365af652df173c02"&&fresh.commit.parents.length===1&&fresh.commit.parents[0].sha==="e47d88f5d54af1cebb101148ddd052138a93bbd0");
 ck("fixed ROOT182 actual commit and complete tree",fresh.parent_commit.sha===plan.fixed_parent.commit&&fresh.parent_commit.tree.sha===plan.fixed_parent.tree);
 for(const[sha,r]of Object.entries(fresh.parent_nodes)){ck("fresh complete inherited canonical tree "+sha,r.body.sha===sha&&r.body.truncated===false&&G.treeHash(r.body.tree)===sha);parents[sha]=r.body.tree;nodes[sha]=r.body.tree;}
 ck("complete fresh21 candidate nodes",fresh.nodes.length===21&&new Set(fresh.nodes.map(x=>x.path)).size===21);
 for(const n of fresh.nodes){
  const intended=byPath[n.path];let entries;
  ck("fresh selected node identity "+n.path,n.expected_sha===intended.sha);
  if(n.kind==="contents"){
   ck("complete bounded Contents array "+n.path,Array.isArray(n.body)&&n.body.length<1000&&n.body.length===intended.entries.length&&new Set(n.body.map(x=>x.name)).size===n.body.length);
   ck("exact immutable Contents ref "+n.path,n.url.endsWith("?ref="+fresh.candidate));
   entries=n.body.map(e=>{const p=intended.entries.find(x=>x.path===e.name);ck("Contents physical name and type "+e.path,!!p&&e.path===n.path+"/"+e.name&&e.type===(p.type==="tree"?"dir":"file"));ck("Contents physical Git identity "+e.path,!!p&&e.sha===p.sha);if(p.type==="blob")ck("Contents physical bytes "+e.path,e.size===p.size);return{path:e.name,mode:p.mode,type:p.type,sha:e.sha,...(p.type==="blob"?{size:e.size}:{})};});
  }else{
   ck("fresh complete Git tree "+n.path,n.body.truncated===false&&Array.isArray(n.body.tree));
   ck("Git metadata exact reference "+n.path,n.body.sha===intended.sha||(n.path===""&&n.body.sha===fresh.candidate&&n.url.endsWith("/git/trees/"+fresh.candidate)));
   entries=n.body.tree;
  }
  ck("canonical hash binds complete names modes and identities "+n.path,G.treeHash(entries)===intended.sha);
  ck("complete selected node count "+n.path,entries.length===intended.entries.length);
  for(const e of intended.entries)ck("complete intended entry "+(n.path?n.path+"/":"")+e.path,eq(norm(entries.find(x=>x.path===e.path)||{}),norm(e)));
  nodes[intended.sha]=entries;
 }
 function resolve(root,path,table,optional=false){
  const ps=path.split("/");let sha=root,e;
  for(let i=0;i<ps.length;i++){const entries=table[sha];if(!entries)throw Error("missing complete tree for "+path+" at "+sha);e=entries.find(x=>x.path===ps[i]);if(!e){if(optional)return null;throw Error("missing path "+path);}if(i+1<ps.length){if(e.type!=="tree"||e.mode!=="040000")throw Error("non-directory ancestor "+path);sha=e.sha;}}
  return e;
 }
 const normSorted=xs=>xs.map(norm).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const n of plan.nodes){
  const before=n.before?parents[n.before.sha]:[];
  ck("complete original directory binding "+n.path,!n.before||(!!before&&G.treeHash(before)===n.before.sha));
  const expected=new Map((before||[]).map(x=>[x.path,norm(x)]));
  for(const sub of plan.nodes){const p=sub.path.lastIndexOf("/"),parent=p<0?"":sub.path.slice(0,p),name=p<0?sub.path:sub.path.slice(p+1);if(sub.path!==""&&parent===n.path)expected.set(name,{path:name,type:"tree",mode:"040000",sha:sub.sha});}
  for(const f of plan.files){const p=f.path.lastIndexOf("/");if(f.path.slice(0,p)===n.path)expected.set(f.path.slice(p+1),{path:f.path.slice(p+1),mode:f.mode,type:"blob",sha:f.pin.git_blob});}
  ck("only listed additive descendants "+n.path,eq(normSorted([...expected.values()]),normSorted(nodes[n.sha])));
 }
 ck("104 exact additive files",plan.files.length===104&&new Set(plan.files.map(x=>x.path)).size===104);
 for(const f of plan.files){
  const e=resolve(plan.tree,f.path,nodes);
  ck("exact selected physical additive leaf "+f.path,e.sha===f.pin.git_blob&&e.mode==="100644"&&e.type==="blob"&&e.size===f.pin.bytes);
  ck("old path absent before candidate "+f.path,resolve(plan.fixed_parent.tree,f.path,parents,true)===null);
 }
 ck("no reports or unlisted original graft change",plan.files.every(x=>!x.path.startsWith("reports/"))&&plan.nodes.every(x=>!x.path.startsWith("reports/")));
 ck("all135 runtime paths unique",rt.paths.length===135&&new Set(rt.paths.map(x=>x.path)).size===135);
 let ordinary=0,opaque=0,inherited=0;const runtimeResults=[];
 for(const r of rt.paths){
  const e=resolve(plan.tree,r.path,nodes);ck("exact actual runtime leaf "+r.path,e.sha===r.git_blob&&e.type==="blob"&&e.mode==="100644"&&e.size===r.bytes);
  if(r.inherited){inherited++;const old=resolve(plan.fixed_parent.tree,r.path,parents);ck("inherited runtime leaf unchanged "+r.path,eq(norm(old),norm(e))&&old.size===e.size);}
  else ck("new runtime alias is listed additive "+r.path,plan.files.some(x=>x.path===r.path&&x.pin.git_blob===r.git_blob));
  if(r.opaque){opaque++;ck("opaque runtime metadata only "+r.path,!Object.hasOwn(B,r.git_blob));}
  else{ordinary++;ck("ordinary runtime complete body "+r.path,typeof B[r.git_blob]==="string"&&eq(G.textPin(B[r.git_blob]),{git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes}));}
  runtimeResults.push({path:r.path,git_blob:r.git_blob,bytes:r.bytes,opaque:r.opaque,inherited:r.inherited,actual:e});
 }
 ck("exact runtime counts",ordinary===44&&opaque===91&&inherited===108);
 let bytes=0;const identities=[];
 ck("114 unique full primary ordinary bodies",manifest.files.length===114&&new Set(manifest.files.map(x=>x.pin.git_blob)).size===114);
 for(const f of manifest.files){
  const t=B[f.pin.git_blob],actual=typeof t==="string"?G.textPin(t):null;
  for(const k of ["git_blob","sha256","bytes"])ck("full ordinary primary identity "+f.role+" "+k,actual?.[k]===f.pin[k]);
  bytes+=actual?.bytes||0;identities.push({role:f.role,path:f.path,pin:f.pin,observed:actual,complete_text:true});
  if(f.physical_in_candidate){const e=resolve(plan.tree,f.path,nodes);ck("author primary physical path "+f.path,e.sha===f.pin.git_blob&&e.size===f.pin.bytes&&e.mode==="100644");}
 }
 ck("all full ordinary primary bytes",bytes===23003529&&manifest.total_bytes===bytes&&custody.full_ordinary_bytes===bytes&&custody.full_ordinary_files===114);
 ck("full author custody exact candidate",eq(manifest.candidate,custody.candidate)&&eq(manifest.candidate,author.candidate)&&eq(manifest.candidate,handoff.candidate));
 for(const[k,r]of[["packet","packet"],["author","author"],["manifest","manifest"],["readbacks","readbacks"]])ck("custody exact "+k,eq(custody[k],I.extra[r]));
 ck("closed author checks separated",custody.author_static_passed===2099&&custody.canonical_and_physical_passed===2175&&custody.metadata_representation_passed===2721&&custody.total_author_passed===6995&&custody.failed===0);
 ck("complete114 readback index",rb.files.length===114&&rb.passed===342&&rb.failed===0&&rb.files.every(x=>eq(x.expected,x.observed)&&x.git_blob_equal&&x.sha256_equal&&x.bytes_equal&&x.complete_UTF8));
 ck("actual future output remains null",custody.compiled_source===false&&custody.source_freeze===null&&custody.native_result===null&&custody.new_kernel_credit===0&&rt.future_candidate===null);
 ck("independent review authority not fabricated",custody.independent_control_review===null&&custody.root_owns_activation===true&&custody.no_detached_snapshot===true);
 ck("all ordinary closure pins fully supplied",Object.values(I.extra).every(p=>typeof B[p.git_blob]==="string"&&eq(G.textPin(B[p.git_blob]),p)));
 ck("all current custody prohibited actions zero",Object.values(custody.actions).every(x=>x===0));
 return{schema:"p196.q13.prepare03.independent-physical-and-custody.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,candidate:manifest.candidate,counts:{fresh_nodes:21,contents_arrays:fresh.nodes.filter(x=>x.kind==="contents").length,full_parent_nodes:Object.keys(parents).length,additions:104,runtime_paths:135,inherited,ordinary,opaque,primary_bodies:114,primary_bytes:bytes},full_primary_identities:identities,complete_runtime:runtimeResults,actions:{original:0,ownlog:0,opaque_body:0,LOCAL:0,ref:0,runtime:0,tree_or_commit:0,detached_snapshot:0}};
})
