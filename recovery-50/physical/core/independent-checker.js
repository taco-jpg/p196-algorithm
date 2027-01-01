return function reviewCombinedCore(H,T,inputRaw){
 const EXPECTED={
  "SOURCE": {
    "git_blob": "618dee8e303016bbde9467a3e047f12cb509b427",
    "bytes": 373889,
    "sha256": "c4df4fbf9b8e94ae3e79cea15dce5bed79aea48aeb573c19e811b0b4d1af0ecc"
  },
  "ACTUAL": {
    "git_blob": "8bb8e8294aa08e8e4d4b00e98a5adaa62b20543d",
    "bytes": 196307,
    "sha256": "1be734c885fe89c2a4f833ba8e4943792e39001b45fa6a4cea919fce055bd538"
  },
  "corrected33_actual": {
    "bytes": 88797,
    "sha256": "b11c6b453714688cd7c154c9859afedeb0cfd75a5fd1fefed26bcd5e9a5572b7",
    "git_blob": "fe028e66145480ec841045a07b1b481e09c52470"
  },
  "corrected33_review": {
    "bytes": 9323,
    "sha256": "01bdfa80f5110afdfcf715a9bd05ebd08d02f7cb50bb555aa6d95fdd921c0b65",
    "git_blob": "fcdc2d3707901191701faf516be60b4253ababa2"
  },
  "corrected33_prior_actual": {
    "bytes": 192680,
    "sha256": "275aeafafb15fe1bca9ce9952a227b176e3fb5cf9dc2e330b6f5c4f48870b064",
    "git_blob": "2d1051105394919cc34d5b7ec5b21a658a0c3c31"
  },
  "old_three_actual": {
    "bytes": 84972,
    "sha256": "551b5413e82086f05c5013e4f0bb54dfd909cf45cc7b417069ea7dd3704d1d69",
    "git_blob": "0737ac169972439266482f0721954b87e9200483"
  },
  "old_three_review": {
    "bytes": 2451,
    "sha256": "72d5dd58c9994a7c16ddce37bb716bacbdc300e2e88ad836897e89702a585074",
    "git_blob": "fc7418c6f87bd5ffd8d6a91341bb418c993800b7"
  },
  "catalog_three_actual": {
    "bytes": 236030,
    "sha256": "005e660f80c9d6aacb60aa6979a0f969c48b90df9aa93a231225542f553995f9",
    "git_blob": "0e5a5ab9eec352443b689df11fb979212dd531c8"
  },
  "catalog_three_review": {
    "bytes": 4398,
    "sha256": "e9d45278c8660c5da8e6ba0351d66603282ee26863fccd2d382752327a85f016",
    "git_blob": "88fcf2db014364a49db4b86e4b59bd024c7fdd59"
  },
  "catalog_prior_two": {
    "bytes": 235472,
    "sha256": "7a351a0d00eb78de8e907e580daba6fdbded817a25268210ce86159320fbe3d7",
    "git_blob": "23e4786472f9f00a446c46cbe34a99b5f6220c94"
  },
  "fresh_commit": {
    "bytes": 2043,
    "sha256": "5e537db8f001bebb43f610cc15e7d4c3fea5984d3602e0ec7c3649d4ba378d61",
    "git_blob": "86b0684e055b4d02503d26d065fbc882e9a2d934"
  },
  "fresh_root": {
    "bytes": 2981,
    "sha256": "eee79a1e1c1e6e032081c8001225a31bfbd50979950908d35a9321d71bf7d884",
    "git_blob": "8e01bcc0b54b20b836505126702af2a7b8c063c8"
  },
  "fixed99_adoption": {
    "bytes": 2858,
    "sha256": "0cc3ffc15ae6e2151b3877205c1d7840ff4c1569c0e68957c2d26bb21afb37f2",
    "git_blob": "57662cf1c8a95f5e8f3d8430adb898136460bc5b"
  }
};

 const I=JSON.parse(inputRaw),by={},checks=[],ok=(x,n)=>{if(!x)throw Error("C42_REVIEW:"+n);checks.push(n);},J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 ok(I.records.length===Object.keys(EXPECTED).length,"exact input count");for(const r of I.records){ok(EXPECTED[r.role]&&!by[r.role],"unique exact role");ok(pinEq(H.pin(r.complete_utf8),r.identity)&&pinEq(r.identity,EXPECTED[r.role]),"whole role "+r.role);by[r.role]=JSON.parse(r.complete_utf8);}
 const S=by.SOURCE,A=by.ACTUAL,C=by.corrected33_actual,P=by.corrected33_prior_actual,O=by.old_three_actual,G=by.catalog_three_actual,G2=by.catalog_prior_two,AD=by.fixed99_adoption;
 const tuple=x=>x===null?null:{mode:x.mode,type:x.type,git_blob:x.git_blob,bytes:x.bytes};
 const op=x=>({operation:x.operation,path:x.path,before:tuple(x.before),after:tuple(x.after)}),sortops=a=>a.map(op).sort((x,y)=>x.path.localeCompare(y.path));
 const ent=x=>{const v={path:x.path,mode:x.mode,type:x.type,sha:x.sha};if(x.size!==undefined)v.size=x.size;return v;},ents=a=>a.map(ent).sort((x,y)=>x.path.localeCompare(y.path));
 const fromTuple=(path,t)=>({path,mode:t.mode,type:t.type,sha:t.git_blob,size:t.bytes}),asTuple=e=>({mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size});
 function provider(q,label){ok(q&&typeof q.complete_provider_utf8==="string","whole provider "+label);ok(pinEq(H.pin(q.complete_provider_utf8),q.identity),"provider identity "+label);const p=JSON.parse(q.complete_provider_utf8);if(q.parsed)ok(eq(p,q.parsed),"provider parsed "+label);return p;}
 function directory(q,label){const p=provider(q,label);ok(p.truncated===false&&T(H,p.tree).sha===p.sha,"native raw tree "+label);return{sha:p.sha,entries:ents(p.tree)};}
 ok(pinEq(A.source,EXPECTED.SOURCE),"actual SOURCE binding");ok(eq(S.base,A.base)&&eq(S.changes,A.changes),"source actual base/counts");
 ok(A.base.commit===AD.after.commit&&A.base.tree===AD.after.tree&&A.base.files===AD.after.files,"genuine physical adoption");
 ok(A.base.commit==="5bfedef44424a3cfc098b5a94b81f62d37957d7e"&&A.base.files===116336,"fixed base");
 const parents=["5bfedef44424a3cfc098b5a94b81f62d37957d7e","e3ee4727e26457ad4082efc999cb1da0c04a7c98","6545bea5706f32225661da93caa4b82feffca26d","0d4fd0cc34071efcd228e320e540b9988a424251"];
 ok(eq(A.parents,parents)&&eq(by.fresh_commit.parents.map(p=>p.sha),parents),"fresh four ordered parents");
 ok(by.fresh_commit.sha==="470c16f015bd2d9589e85e4fb66defdfc9593395"&&by.fresh_commit.tree.sha===A.target.tree,"fresh candidate commit");
 const ac=provider(A.actual_commit,"submitted candidate commit");ok(eq(ac,by.fresh_commit),"submitted fresh commit match");
 ok(A.target.commit===by.fresh_commit.sha&&A.target.tree==="f05df5c93688288889fd090bfcf792ac2f66947e"&&A.target.files===116372,"exact target");
 ok(S.target.commit===null&&Object.entries(S.target).filter(([k])=>k!=="commit").every(([k,v])=>eq(A.target[k],v)),"prospective SOURCE target resolved");
 const component=C.operations.concat(O.operations,G2.operations,G.operations);ok(component.length===42&&new Set(component.map(x=>x.path)).size===42,"42 disjoint component paths");
 ok(C.operations.length===36&&O.operations.length===3&&G2.operations.length===2&&G.operations.length===1,"36 plus3 plus2 plus1 component domains");
 ok(eq(sortops(component),sortops(A.operations))&&eq(sortops(S.operations),sortops(A.operations)),"complete exact operation union");
 const ops=sortops(A.operations),seen=new Set();
 for(const o of ops){ok(["A","M"].includes(o.operation)&&o.after.mode==="100644"&&o.after.type==="blob","typed A/M scope");ok(o.operation==="A"?o.before===null:o.before&&o.before.mode==="100644"&&o.before.type==="blob","typed before scope");}
 ok(ops.filter(o=>o.operation==="A").length===36&&ops.filter(o=>o.operation==="M").length===6&&eq(A.changes,{A:36,M:6,D:0,R:0}),"exact36A6M");
 ok(ops.filter(o=>o.operation==="A"&&o.path.endsWith(".lean")).length===33&&ops.filter(o=>o.operation==="A"&&o.path.startsWith("lean/registry.d/")).length===3,"33 modules3 registries");
 ok(A.target.active_Lean_modules===7492+33&&A.target.registry_additions===3,"derived module count");
 ok(by.corrected33_review.decision==="PASS_ACTUAL_TREE_ANCESTRY_AND_SOURCE_BINDING_ONLY"&&by.corrected33_review.complete_reproduction.independent_conditions===4113,"closed corrected33 scope");
 ok(by.old_three_review.decision==="PASS_SOURCE_ONLY_FIVE_LOCAL_COMPATIBILITY_EDITS"&&by.old_three_review.scope.independent_conditions===105,"closed old-three source scope");
 ok(by.catalog_three_review.decision==="PASS_EXACT_ACCOUNTING_AND_CI_ACTUAL_TREES"&&by.catalog_three_review.conditions===10279,"closed catalog scope");
 for(const [key,role,review]of[["corrected33","corrected33_actual","corrected33_review"],["old_three","old_three_actual","old_three_review"],["catalog_three","catalog_three_actual","catalog_three_review"]])ok(pinEq(S.sources[key].actual,EXPECTED[role])&&pinEq(S.sources[key].independent,EXPECTED[review]),"exact reused component "+key);
 const cur=new Map();for(const d of P.actual_directory_providers)cur.set(d.path,directory(d.provider,"prior33 "+d.path));
 ok(cur.size===25,"prior25 directory cover");for(const[path,q]of Object.entries(C.directory_providers))cur.set(path,directory(q,"corrected33 "+path));
 ok(cur.get("").sha===C.after.tree&&cur.get("lean").sha===C.after.lean_tree,"corrected33 native anchors");
 for(const[path,q]of Object.entries(S.source_native_before_providers)){const d=directory(q,"source old-three before "+path);if(cur.has(path))ok(cur.get(path).sha===d.sha&&eq(cur.get(path).entries,d.entries),"literal shared before directory "+path);else cur.set(path,d);}
 const sourceBefore=new Map(cur);const baseRoot=directory(S.physical_base.root,"fixed99 base root"),baseCommit=provider(S.physical_base.commit,"fixed99 base commit");
 ok(baseRoot.sha===A.base.tree&&baseCommit.sha===A.base.commit&&baseCommit.tree.sha===baseRoot.sha,"physical base provider anchor");
 ok(baseRoot.entries.find(e=>e.path==="lean").sha===AD.after.active_Lean,"base Lean unchanged");
 const toolsBefore=directory(S.tools_before,"tools before"),toolsAfter=directory(S.tools_after,"tools after"),toolsActual=directory(A.selected_tools_provider,"actual selected tools");
 ok(eq(toolsAfter,toolsActual)&&toolsAfter.sha===A.target.tools,"actual tools binding");
 ok(baseRoot.entries.find(e=>e.path==="tools").sha===toolsBefore.sha,"base tools binding");cur.set("tools",toolsActual);
 ok(S.complete_changed_native_directories.length===12&&A.complete_changed_native_directories.length===12,"twelve new actual native directories");
 const recipes=new Map(S.complete_changed_native_directories.map(d=>[d.path,d]));ok(recipes.size===12,"unique SOURCE recipes");
 for(const d of A.complete_changed_native_directories){const p=directory(d.provider,"combined actual "+d.path),recipe=recipes.get(d.path);ok(recipe&&d.sha===p.sha&&recipe.sha===p.sha&&eq(ents(recipe.entries),p.entries),"actual recipe correspondence "+d.path);
  const before=d.path===""?baseRoot:sourceBefore.get(d.path);ok(before&&recipe.before_tree===before.sha&&eq(ents(recipe.before_entries),before.entries),"recipe exact before "+d.path);cur.set(d.path,p);}
 ok(by.fresh_root.truncated===false&&T(H,by.fresh_root.tree).sha===by.fresh_root.sha&&eq(ents(by.fresh_root.tree),cur.get("").entries),"fresh actual root matches complete cover");
 ok(cur.get("").sha===A.target.tree&&cur.get("lean").sha===A.target.lean&&cur.get("tools").sha===A.target.tools,"actual three subtree anchors");
 const expectedDirs=new Set([""]);for(const o of ops){let p=o.path.slice(0,o.path.lastIndexOf("/"));while(p){expectedDirs.add(p);const i=p.lastIndexOf("/");p=i<0?"":p.slice(0,i);}}
 ok(eq([...cur.keys()].sort(),[...expectedDirs].sort()),"complete operation ancestor cover");
 for(const[path,d]of cur){if(path==="")continue;const slash=path.lastIndexOf("/"),parent=slash<0?"":path.slice(0,slash),name=path.slice(slash+1),e=cur.get(parent).entries.find(x=>x.path===name);ok(e&&e.type==="tree"&&e.mode==="040000"&&e.sha===d.sha,"actual whole parent-child "+path);}
 const dirOrder=[...cur.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length),inverse=new Map(),forward=new Map();let newDirectories=0,literalLeaves=0;
 for(const path of dirOrder){const d=cur.get(path),m=new Map(d.entries.map(e=>[e.path,{...e}])),local=ops.filter(o=>o.path.slice(0,o.path.lastIndexOf("/"))===path);
  for(const o of local){const name=o.path.slice(o.path.lastIndexOf("/")+1),e=m.get(name);ok(e&&eq(asTuple(e),o.after),"actual exact selected after "+o.path);seen.add(o.path);if(o.operation==="A")m.delete(name);else m.set(name,fromTuple(name,o.before));}
  for(const e of d.entries){if(e.type!=="tree")continue;const child=path?path+"/"+e.path:e.path;if(!inverse.has(child))continue;const q=inverse.get(child);if(q===null)m.delete(e.path);else m.set(e.path,{...e,sha:q.sha});}
  const entries=ents([...m.values()]);if(path!==""&&entries.length===0){ok(ops.some(o=>o.operation==="A"&&o.path.startsWith(path+"/"))&&!ops.some(o=>o.operation==="M"&&o.path.startsWith(path+"/")),"only new additive empty directory");inverse.set(path,null);newDirectories++;}else inverse.set(path,{entries,sha:T(H,entries).sha});
  literalLeaves+=d.entries.filter(e=>e.type==="blob"&&!local.some(o=>o.path.endsWith("/"+e.path))).length;
 }
 ok(seen.size===42&&newDirectories===8,"complete42 operations and8 new-directory inverse");
 ok(inverse.get("").sha===A.base.tree&&inverse.get("lean").sha===AD.after.active_Lean&&inverse.get("tools").sha===toolsBefore.sha,"full physical Lean tools inverse");
 ok(eq(inverse.get("").entries,baseRoot.entries)&&eq(inverse.get("tools").entries,toolsBefore.entries),"whole base root/tools tuple equality");
 for(const path of dirOrder){const inv=inverse.get(path),m=new Map((inv?.entries||[]).map(e=>[e.path,{...e}])),local=ops.filter(o=>o.path.slice(0,o.path.lastIndexOf("/"))===path);
  for(const o of local){const name=o.path.slice(o.path.lastIndexOf("/")+1);ok(o.operation==="A"?!m.has(name):m.has(name)&&eq(asTuple(m.get(name)),o.before),"forward before "+o.path);m.set(name,fromTuple(name,o.after));}
  for(const[child,q]of forward){const slash=child.lastIndexOf("/"),parent=slash<0?"":child.slice(0,slash);if(parent!==path)continue;const name=child.slice(slash+1);m.set(name,{path:name,mode:"040000",type:"tree",sha:q.sha});}
  const entries=ents([...m.values()]),sha=T(H,entries).sha;ok(sha===cur.get(path).sha&&eq(entries,cur.get(path).entries),"complete forward directory "+path);forward.set(path,{sha,entries});
 }
 const literalRoot=baseRoot.entries.filter(e=>!["lean","tools"].includes(e.path));for(const e of literalRoot)ok(eq(cur.get("").entries.find(x=>x.path===e.path),e),"literal physical root "+e.path);
 ok(literalRoot.length===11&&A.unchanged_root_entries===11,"eleven protected root entries");
 ok(A.target.files===A.base.files+36&&A.whole_inverse===A.base.tree&&S.full_inverse===A.base.tree,"file count and declared full inverse");
 ok(A.native_acceptance===null&&A.main_publication===null&&A.ref_writes===0,"no new acceptance or publication");
 return{schema:"p196.combined-core-independent-actual-result.v1",status:"PASS_EXACT_DISJOINT42_AND_WHOLE_ACTUAL_INVERSE",inputs:EXPECTED,base:A.base,target:A.target,parents,changes:A.changes,complete_directory_cover:cur.size,new_actual_native_directories:12,new_directories:newDirectories,all42_operations:ops,unchanged_root_entries:literalRoot,full_inverse:{root:inverse.get("").sha,lean:inverse.get("lean").sha,tools:inverse.get("tools").sha},forward_root:forward.get("").sha,conditions:checks.length,checks,source_review_reuse:{corrected33:EXPECTED.corrected33_review,old_three:EXPECTED.old_three_review,catalog_three:EXPECTED.catalog_three_review,qualification:"Only prior closed source mechanisms are reused; the complete component union, raw actual directories, fresh current commit/root, every changed tuple and whole forward/inverse are independently checked here."},native_compilation_or_replay_performed:false,current_native_acceptance:null,original_endpoint_requests:0,ref_writes:0};
};
