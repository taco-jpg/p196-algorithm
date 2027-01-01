return function reviewCorrected52Actual(H,T,INPUTraw){
 const I=JSON.parse(INPUTraw),R={},checks=[],need=(ok,id)=>{if(ok!==true)throw Error("R33_REVIEW:"+id);checks.push(id);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const r of I.records){need(typeof r.complete_utf8==="string"&&pinEq(H.pin(r.complete_utf8),r.identity),"whole input:"+r.role);need(!R[r.role],"unique input:"+r.role);R[r.role]=r.complete_utf8;}
 const J=n=>JSON.parse(R[n]),S=J("source"),A=J("actual"),P=J("prior_actual"),PP=J("prior_proposal"),CS=J("CI_source"),CA=J("CI_actual"),RENDER=J("renderer_output"),AD=J("source_adoption"),RR=J("source_replay");
 const rec={};for(const r of S.records){need(!rec[r.role],"source role unique:"+r.role);rec[r.role]=r;if(typeof r.complete_utf8==="string")need(pinEq(H.pin(r.complete_utf8),r.pin),"complete inline:"+r.role);}
 const SR=n=>rec[n].complete_utf8,SO=n=>JSON.parse(SR(n));
 const normal=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha||e.git_blob,...((e.size??e.bytes)!==undefined?{size:e.size??e.bytes}:{})});
 const entries=a=>a.map(normal).sort((a,b)=>a.path.localeCompare(b.path));
 const tuple=e=>({mode:e.mode,type:e.type,git_blob:e.sha||e.git_blob,bytes:e.size??e.bytes});
 function provider(r,id,tree=false){
  need(r&&typeof r.complete_provider_utf8==="string"&&pinEq(H.pin(r.complete_provider_utf8),r.identity),"whole provider:"+id);
  const p=JSON.parse(r.complete_provider_utf8);if(r.parsed)need(same(p,r.parsed),"provider parsed literal:"+id);
  if(tree){need(p.truncated===false&&Array.isArray(p.tree),"complete directory:"+id);const names=new Set();for(const e of p.tree){need(typeof e.path==="string"&&e.path.length>0&&!e.path.includes("/")&&!names.has(e.path)&&/^[0-9a-f]{40}$/.test(e.sha),"immediate typed name:"+id+"/"+e.path);names.add(e.path);need(e.type==="tree"?e.mode==="040000":e.type==="blob"&&["100644","100755","120000"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0,"native typed tuple:"+id+"/"+e.path);}need(T(H,p.tree).sha===p.sha,"native directory hash:"+id);}
  return p;
 }
 function fresh(n,tree=false){return provider(J("fresh/"+n),n,tree);}
 const fp=fresh("physical_commit"),fr=fresh("physical_root",true),fb=fresh("physical_base_root",true),fc=fresh("CI_commit"),fcr=fresh("CI_root",true),fcb=fresh("CI_base_commit");
 need(fp.sha==="e3ee4727e26457ad4082efc999cb1da0c04a7c98"&&fp.tree.sha==="1e4cefc9adc7ba736ea4bba60b023c519441d20b"&&same(fp.parents.map(x=>x.sha),["9d2ea7767e50b3f4494d81e620ed6aeb817bf767"]),"fresh physical commit sole9d");
 need(fc.sha==="87f0c5be3046e35a4a7f202727fdaf91cff16d18"&&fc.tree.sha==="0b488f4285a6781f3c91e6de8d654d9066527551"&&same(fc.parents.map(x=>x.sha),["c5a97c2417192be6dad46bdbf64b956835f8b6e0"]),"fresh CI commit sole current parent");
 need(fcb.sha===CA.before.commit&&fcb.tree.sha===CA.before.tree&&CA.before.files===593,"fresh CI base commit");
 need(fr.sha===A.after.tree&&fb.sha===A.base.tree&&fcr.sha===CA.after.tree,"all fresh root bindings");
 need(pinEq(A.SOURCE,H.pin(R.source))&&pinEq(CA.source_gate,H.pin(R.source))&&pinEq(CA.SOURCE,H.pin(R.CI_source)),"current source/actual joins");
 need(pinEq(A.Root_source_adoption,H.pin(R.source_adoption))&&pinEq(CS.Root_source_adoption,A.Root_source_adoption)&&pinEq(CA.Root_source_adoption,A.Root_source_adoption)&&pinEq(AD.SOURCE,H.pin(R.source)),"genuine adopted source join");
 need(pinEq(A.Root_source_replay,H.pin(R.source_replay))&&pinEq(S.expected_result,H.pin(R.source_replay))&&RR.source_conditions===680,"Root complete680 replay reuse");
 need(pinEq(A.prior_complete36A_actual,H.pin(R.prior_actual))&&pinEq(rec["inputs/prior-proposal.json"].pin,H.pin(R.prior_proposal)),"prior exact physical/proposal inputs");
 const pairs=SO("pairs.json").pairs,projection=SO("projection.json"),proposal=SO("proposal.json");
 need(pairs.length===2&&A.operations.length===36&&P.operations.length===36&&PP.operations.length===36,"exact finite source operation domains");
 const pairBy=new Map(pairs.map(p=>[p.path,p])),oldOps=new Map(P.operations.map(o=>[o.path,o])),newOps=new Map(A.operations.map(o=>[o.path,o]));
 need(newOps.size===36&&oldOps.size===36&&A.operations.filter(o=>o.path.endsWith(".lean")).length===33&&A.operations.filter(o=>o.path.startsWith("lean/registry.d/")).length===3,"33 source and3 registry additions");
 let changed=0;
 for(const op of A.operations){const old=oldOps.get(op.path),p=pairBy.get(op.path);need(!!old&&op.operation==="A"&&op.before===null&&old.operation==="A"&&old.before===null,"same additive path:"+op.path);if(p){need(old.after.mode===op.after.mode&&old.after.type===op.after.type&&op.after.mode==="100644"&&op.after.type==="blob","pair literal source mode/type:"+op.path);need(old.after.git_blob===p.before.git_blob&&old.after.bytes===p.before.bytes&&op.after.git_blob===p.after.git_blob&&op.after.bytes===p.after.bytes,"two changed afterimages:"+op.path);changed++;}else need(same(tuple(op.after),tuple(old.after)),"34 literal prior additions:"+op.path);}
 need(changed===2,"exactly two compatibility afterimages");
 const currentBodies=new Map();for(const p of PP.pairs){need(pinEq(H.pin(p.before_complete_utf8),p.before)&&pinEq(H.pin(p.after_complete_utf8),p.after),"whole canonical antecedent pair:"+p.canonical_path);const q=pairBy.get(p.canonical_path),body=q?q.after_complete_utf8:p.after_complete_utf8;currentBodies.set(p.canonical_path,body);need(newOps.get(p.canonical_path).after.git_blob===H.pin(body).git_blob,"current canonical body:"+p.canonical_path);}
 for(const r of PP.registry){need(pinEq(H.pin(r.complete_utf8),r.pin),"whole literal registry:"+r.path);currentBodies.set(r.path,r.complete_utf8);need(newOps.get(r.path).after.git_blob===r.pin.git_blob,"registry actual tuple:"+r.path);}
 need(currentBodies.size===36,"complete36 actual body domain");
 const pairResult=new Function(SR("independent/checker.js"))()(H,SR("pairs.json"));
 need(pinEq(H.pin(JSON.stringify(pairResult,null,2)+"\n"),rec["independent/result.json"].pin)&&pairResult.checks===31,"exact independent31 two-token replay");
 const priorDirs=new Map();for(const d of P.actual_directory_providers){need(!priorDirs.has(d.path),"prior directory unique:"+d.path);priorDirs.set(d.path,provider(d.provider,"prior:"+d.path,true));}
 need(priorDirs.size===25&&priorDirs.get("").sha===P.snapshot.tree&&P.snapshot.commit==="65c44c4c8efc03545ac181d06e017a959db26262","whole25 prior actual provider cover");
 const dirs=new Map(priorDirs);for(const[path,r]of Object.entries(A.directory_providers))dirs.set(path,provider(r,"current:"+path,true));
 need(Object.keys(A.directory_providers).length===10&&dirs.size===25&&dirs.get("").sha===A.after.tree,"current10 plus15 literal providers");
 for(const[path,p]of dirs)for(const e of p.tree){const child=path?path+"/"+e.path:e.path;if(e.type==="tree"&&dirs.has(child))need(dirs.get(child).sha===e.sha,"current native child:"+child);}
 for(const d of projection.root_directories){need(priorDirs.get(d.path).sha===d.before_tree&&dirs.get(d.path).sha===d.after_tree&&same(entries(priorDirs.get(d.path).tree),entries(d.before_entries))&&same(entries(dirs.get(d.path).tree),entries(d.after_entries)),"exact two-leaf projected provider:"+d.path);}
 need(same(entries(dirs.get("").tree),entries(fr.tree)),"fresh physical full root");
 const inverse=new Map(),ordered=[...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a));let removed=0,newDirs=0;
 for(const path of ordered){const original=dirs.get(path),out=[];for(const e of original.tree){const full=path?path+"/"+e.path:e.path,op=newOps.get(full);if(op){need(e.type==="blob"&&same(tuple(e),op.after),"remove exact new leaf:"+full);removed++;continue;}if(e.type==="tree"&&inverse.has(full)){const child=inverse.get(full);if(child===null)continue;out.push({...normal(e),sha:child.sha});}else out.push(normal(e));}
  const r=out.length===0&&path!==""?null:{sha:T(H,out).sha,tree:out};inverse.set(path,r);if(r===null)newDirs++;}
 need(removed===36&&newDirs===8&&inverse.get("").sha===A.base.tree&&inverse.get("lean").sha===A.base.lean_tree,"complete36 addition inverse");
 need(same(entries(inverse.get("").tree),entries(fb.tree)),"fresh9d inverse full root");
 const untouched=[];for(const e of fb.tree)if(e.path!=="lean"){const now=fr.tree.find(x=>x.path===e.path);need(!!now&&same(normal(e),normal(now)),"all non-Lean root siblings literal:"+e.path);untouched.push(normal(e));}
 function treeFromMatrix(rows,label){
  const ds=new Map([["",[]]]),seen=new Set();
  for(const e of rows){need(e&&typeof e.path==="string"&&e.path.length>0&&e.path.split("/").every(x=>x&&x!=="."&&x!=="..")&&!seen.has(e.path),"safe complete matrix:"+label+":"+e.path);seen.add(e.path);need(e.type==="blob"&&["100644","100755","120000"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0&&/^[0-9a-f]{40}$/.test(e.sha),"typed complete matrix:"+label+":"+e.path);
   const ps=e.path.split("/"),name=ps.pop(),par=ps.join("/");for(let i=0;i<=ps.length;i++){const d=ps.slice(0,i).join("/");if(!ds.has(d))ds.set(d,[]);}ds.get(par).push({...normal(e),path:name});}
  for(const d of ds.keys())if(d){const k=d.lastIndexOf("/"),p=k<0?"":d.slice(0,k),name=d.slice(k+1);need(!ds.get(p).some(x=>x.path===name),"no prefix/leaf collision:"+label+":"+d);ds.get(p).push({path:name,mode:"040000",type:"tree",sha:null});}
  const hashes={};for(const d of [...ds.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a))){for(const e of ds.get(d))if(e.type==="tree")e.sha=hashes[d?d+"/"+e.path:e.path];hashes[d]=T(H,ds.get(d)).sha;}return{dirs:ds,hashes};
 }
 need(CA.whole_file_matrix.length===593&&CA.operations.length===7&&CS.operations.length===7,"CI593 and seven operations");
 const cm=new Map(CA.whole_file_matrix.map(r=>[r.path,r])),ops=new Map(CA.operations.map(r=>[r.path,r]));
 need(ops.size===7&&same(CA.operations,CS.operations)&&CA.literal_prior_leaves===586&&CS.unchanged_prior_leaves===586,"same seven actual/source operations");
 const before=CA.whole_file_matrix.map(e=>{const op=ops.get(e.path);if(!op)return{...e};need(op.operation==="M"&&same(tuple(e),op.after)&&op.before.type==="blob","CI exact changed after:"+e.path);return{path:e.path,mode:op.before.mode,type:op.before.type,sha:op.before.git_blob,size:op.before.bytes};});
 need(CA.whole_file_matrix.filter(e=>!ops.has(e.path)).length===586,"586 literal whole typed leaves");
 const afterTree=treeFromMatrix(CA.whole_file_matrix,"after"),beforeTree=treeFromMatrix(before,"before");
 need(afterTree.hashes[""]===CA.after.tree&&beforeTree.hashes[""]===CA.before.tree,"complete593 forward and inverse roots");
 need(same(entries(afterTree.dirs.get("")),entries(fcr.tree)),"fresh complete CI root/matrix join");
 need(Object.keys(CA.changed_directory_providers).length===4,"four actual CI native providers");
 for(const[path,r]of Object.entries(CA.changed_directory_providers)){const p=provider(r,"CI:"+path,true);need(afterTree.hashes[path]===p.sha&&same(entries(afterTree.dirs.get(path)),entries(p.tree)),"complete CI actual directory matrix:"+path);}
 const controls={};for(const [name,pin]of Object.entries(RENDER.fixed_source_inputs)){const text=R["control/"+name];need(typeof text==="string"&&pinEq(H.pin(text),pin),"whole renderer control:"+name);controls[name]=text;}
 const renderer=new Function(SR("renderer.js"))(),binding=JSON.parse(RENDER.binding),rendered=renderer(H,controls,binding,"render"),files=renderer(H,controls,binding,"files");
 need(pinEq(H.pin(JSON.stringify(rendered,null,2)+"\n"),H.pin(R.renderer_output)),"exact genuine renderer whole output");
 need(same(rendered.operations,CA.operations),"exact renderer seven operations");
 for(const[path,body]of Object.entries(files)){const p=H.pin(body),e=cm.get(path);need(!!e&&e.sha===p.git_blob&&e.size===p.bytes&&e.mode==="100644","every rendered file actual tuple:"+path);}
 need(binding.target.commit===A.after.commit&&binding.target.tree===A.after.tree&&binding.target.lean_tree===A.after.lean_tree&&binding.target.files===112046&&binding.baseline.commit===A.base.commit&&binding.baseline.tree===A.base.tree&&binding.baseline.lean_tree===A.base.lean_tree&&binding.baseline.files===112010,"genuine physical target/base binding");
 need(pinEq(binding.Root_source_adoption,H.pin(R.source_adoption))&&pinEq(binding.physical_actual,H.pin(R.actual)),"Root adoption and exact actual binding");
 need(binding.private_restore===false&&binding.remote_ref_writes===false&&binding.original_Actions_endpoint_requests===0&&binding.whole_repository_native_acceptance===null,"public no authority promotion");
 need(RENDER.workflow.includes("contents: read")&&RENDER.workflow.includes("persist-credentials: false")&&RENDER.workflow.includes("cancel-in-progress: false")&&RENDER.workflow.includes("ref: "+A.after.commit)&&RENDER.workflow.includes(".github/public-p196-canonical-delta/**"),"read-only exact workflow scope");
 need(CA.current_native_result===null&&CA.main_publication===false&&A.full_current_native_acceptance===null&&A.main_publication===false,"all current runtime/main claims pending");
 return{schema:"p196.independent.corrected52.actual-review.v1",status:"PASS_ACTUAL_TREE_ANCESTRY_AND_SOURCE_BINDING_ONLY",inputs:I.records.map(r=>({role:r.role,identity:r.identity})),physical:A.after,physical_operations:{A:36,M:0,D:0,source_modules:33,registry_fragments:3,two_compatibility_afterimages:2,all_other_new_bodies_literal:34},physical_inverse:{root:inverse.get("").sha,lean:inverse.get("lean").sha,new_directories:newDirs,actual_provider_cover:dirs.size,current_actual_providers:10,reused_literal_providers:15},unchanged_non_Lean_root_entries:untouched,CI:{before:CA.before,after:CA.after,A:0,M:7,D:0,files:593,literal:586,after_directories:afterTree.dirs.size,before_directories:beforeTree.dirs.size,full_inverse:beforeTree.hashes[""]},rendered:H.pin(R.renderer_output),Root_source_replay_reused:H.pin(R.source_replay),independent_pair_replay:{identity:rec["independent/result.json"].pin,conditions:31},source_inline_records:Object.values(rec).filter(r=>typeof r.complete_utf8==="string").length,source_external_reuse:"Root680/20 complete source replay is explicitly reused. This independent scope does not rerun the original native tests or claim all preceding source mechanisms were newly reviewed.",conditions:checks.length,checks,current_native_result:null,original_endpoint_requests:0,ref_writes:0};
};
