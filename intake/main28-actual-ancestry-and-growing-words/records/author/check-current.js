return function(H,T,I) {
 const checks=[],check=(name,ok,detail=null)=>checks.push({name,pass:!!ok,...(!ok?{detail}:{})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=I.map,Ov=I.overlay,orig=I.original,trees=new Map(orig.trees.map(t=>[t.sha,t.entries]));
 const get=(root,path)=>{let es=trees.get(root);for(const [i,s] of path.split("/").entries()){if(!es)return null;const e=es.find(e=>e.path===s);if(!e)return null;if(i===path.split("/").length-1)return e;es=trees.get(e.sha);}return null;};
 const tuple=t=>t?{mode:t.mode,type:t.type,sha:t.sha??t.git_blob,bytes:t.size??t.bytes}:null;
 const pinCheck=(name,raw,p)=>{const a=H.pin(raw);check(name,a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===(p.git_blob||p.blob));};
 check("fixed base",M.scope.canonical_base.commit==="519f1ffb5a9a4868c71b824c4a32bb43157fd259"&&M.scope.canonical_base.tree==="018c02a9838fca4323db63120d76270a2e1e3cdc");
 check("fixed original tip",M.scope.original_tip.commit==="24312e308a8bac32b6d3105f1531c98e688690c3");
 check("no actual/native acceptance",M.canonical_actual===null&&M.current_native_acceptance===null&&Ov.actual_commit===null&&Ov.actual_tree===null);
 check("original contexts exact",eq(M.original_contexts.map(c=>c.commit),orig.transitions.filter(t=>t.id.startsWith("chronological-")).map(t=>t.after.commit)));
 check("merge context retained",M.original_contexts.some(c=>c.commit==="04ef3caeddd8faa9e1f9418788a97ca734d1640c"));
 const kinds=orig.ops.filter(o=>o.transition==="complete-net");
 check("complete original net",kinds.length===931&&kinds.filter(x=>x.kind==="A").length===924&&kinds.filter(x=>x.kind==="M").length===7&&!kinds.some(x=>x.kind==="D"));
 const sourceOps=orig.ops.filter(o=>o.transition.startsWith("chronological-")&&(/^research\/checkpoints\/2fda-native-symbolic\/checkpoint15[5-8]_continuation\//.test(o.path)||/^\.github\/(?:scripts|workflows)\/.*checkpoint15[5-8]/.test(o.path)));
 const bodyDomain=new Map();
 for(const o of sourceOps)for(const side of ["before","after"]){const t=o[side];if(t)bodyDomain.set(t.mode+":"+t.sha,t);}
 check("selected source identity domain",bodyDomain.size===923&&M.rows.length===923&&new Set(M.rows.map(r=>r.mode+":"+r.identity.git_blob)).size===923);
 const whole=new Map(I.own_records.map(r=>[r.identity.git_blob,r])),meta=new Map(I.metadata_records.map(r=>[r.path,r]));
 for(const r of I.own_records)pinCheck("whole selected body "+r.identity.git_blob,r.complete_utf8,r.identity);
 check("68 own selected bodies",whole.size===68&&I.own_records.reduce((n,r)=>n+r.identity.bytes,0)===3290480);
 const cat=new Map();
 for(const r of I.metadata_records){
  pinCheck("complete publisher metadata "+r.path,r.complete_utf8,r.identity);
  if(/\/(?:catalog|physical-artifacts)\.json$/.test(r.path)){
   for(const x of JSON.parse(r.complete_utf8).physical_artifacts){
    const old=cat.get(x.pin.blob);check("catalog identity agreement "+r.identity.git_blob+":"+x.pin.blob,!old||(old.sha256===x.pin.sha256&&old.bytes===x.pin.bytes));cat.set(x.pin.blob,x.pin);
    const e=get(M.scope.original_tip.tree,x.repository_path);
    check("catalog original path "+r.identity.git_blob+":"+x.repository_path,e?.sha===x.pin.blob&&e.size===x.pin.bytes&&e.mode==="100644",e);
   }
  }
  if(r.path.endsWith("/MANIFEST.json")){
   const d=JSON.parse(r.complete_utf8),prefix=r.path.slice(0,-"MANIFEST.json".length),xs=Object.entries(d.files);
   check("manifest exact file count "+r.path,xs.length===d.file_count);
   check("manifest exact byte count "+r.path,xs.reduce((n,x)=>n+x[1].bytes,0)===d.total_bytes);
   for(const [p,x] of xs){
    const e=get(M.scope.original_tip.tree,prefix+p);check("manifest typed path "+prefix+p,e?.sha===x.blob&&e.size===x.bytes&&e.mode==="100644",e);
    const w=whole.get(x.blob);if(w)check("manifest own SHA "+prefix+p,w.identity.sha256===x.sha256&&w.identity.bytes===x.bytes);
   }
   check("no manifest native promotion "+r.path,d.new_canonical_admissions===0&&d.actual196_resolved===false);
  }
 }
 const newPaths=new Set(),bySHA=new Map(M.rows.map(r=>[r.identity.git_blob,r]));
 for(const r of M.rows){
  const b=bodyDomain.get(r.mode+":"+r.identity.git_blob);
  check("row original tuple "+r.index,!!b&&b.bytes===r.identity.bytes&&b.type==="blob");
  check("row safe mathematical destination "+r.index,!newPaths.has(r.canonical_path)&&r.canonical_path.startsWith("research/")&&!r.canonical_path.split("/").some(s=>s===".."||s==="."||!s)&&!/(?:^|\/)agent\d+/i.test(r.canonical_path));newPaths.add(r.canonical_path);
  const expected=whole.get(r.identity.git_blob)?.identity||cat.get(r.identity.git_blob);
  check("row SHA basis "+r.index,expected?.sha256===r.identity.sha256&&expected.bytes===r.identity.bytes);
  check("row literal status "+r.index,r.unchanged_complete_bytes===true&&r.sha256_basis===(whole.has(r.identity.git_blob)?"fresh-complete-literal-body":"authenticated-complete-publisher-metadata-expectation"));
  const o=r.selected_origin,e=get(o.tree,o.path);
  check("selected fetch origin "+r.index,e?.sha===r.identity.git_blob&&e.size===r.identity.bytes&&e.mode===r.mode);
  for(let oi=0;oi<r.original_occurrences.length;oi++){
   const x=r.original_occurrences[oi];
   check("occurrence identity "+r.index+":"+oi,eq(x.identity,r.identity)&&x.mode===r.mode);
   const actual=orig.transitions.filter(t=>t.id.startsWith("chronological-")).filter(t=>{const z=get(t.after.tree,x.path);return z?.sha===r.identity.git_blob&&z.mode===r.mode&&z.size===r.identity.bytes;}).map(t=>t.after.commit);
   check("complete occurrence membership "+r.index+":"+oi,eq(actual,x.contexts));
  }
  if(!r.reuse){
   const op=Ov.operations.find(o=>o.path===r.canonical_path);
   check("literal canonical operation "+r.index,!!op&&op.before===null&&op.after.sha===r.identity.git_blob&&op.after.size===r.identity.bytes&&op.after.mode===r.mode);
  }
 }
 for(const c of M.original_contexts){
  const expected=M.rows.flatMap((r,ri)=>r.original_occurrences.map((o,oi)=>o.contexts.includes(c.commit)?[ri,oi]:null).filter(Boolean));
  check("complete historical snapshot "+c.id,eq(c.memberships,expected));
  for(const [ri,oi] of c.memberships){const r=M.rows[ri],o=r.original_occurrences[oi],e=get(c.tree,o.path);check("snapshot typed leaf "+c.id+":"+ri+":"+oi,e?.sha===r.identity.git_blob&&e.size===r.identity.bytes&&e.mode===r.mode);}
 }
 check("selected totals",M.rows.reduce((n,r)=>n+r.identity.bytes,0)===133691640&&M.rows.filter(r=>!r.reuse).reduce((n,r)=>n+r.identity.bytes,0)===133652258);
 check("own/publisher qualification",M.counts.publisher_expected_only===855&&M.counts.fresh_complete_body_reads===68);
 check("complete generated history",M.generated_history.length===31&&new Set(M.generated_history.map(x=>x.path)).size===7&&M.generated_history.every(x=>x.sha256===null)&&!Ov.operations.some(o=>o.path.startsWith("docs/")));
 const currentNodes=new Map();
 for(const p of I.base_providers){pinCheck("provider literal "+p.path,p.complete_utf8,p.identity);const d=JSON.parse(p.complete_utf8);check("fresh complete current raw tree "+p.path,!d.truncated&&T.tree(d.tree).sha===d.sha);currentNodes.set(p.path,{sha:d.sha,entries:d.tree});}
 const actualCommit=JSON.parse(I.base_commit.complete_utf8);pinCheck("current base provider",I.base_commit.complete_utf8,I.base_commit.identity);
 check("actual base commit/tree",actualCommit.sha===M.scope.canonical_base.commit&&actualCommit.tree.sha===M.scope.canonical_base.tree);
 for(const [path,n] of currentNodes)if(path){const pp=path.includes("/")?path.slice(0,path.lastIndexOf("/")):"",name=path.slice(path.lastIndexOf("/")+1),par=currentNodes.get(pp);check("current raw parent "+path,par?.entries.some(e=>e.path===name&&e.type==="tree"&&e.sha===n.sha));}
 for(const p of I.path_proofs){const dir=p.path.slice(0,p.path.lastIndexOf("/")),name=p.path.slice(p.path.lastIndexOf("/")+1),n=currentNodes.get(dir),e=n?.entries.find(e=>e.path===name);check("current path proof "+p.path,e?.sha===p.identity.git_blob&&e.size===p.identity.bytes&&e.mode===p.mode);}
 check("two selected existing reuses",M.rows.filter(r=>r.reuse).length===2&&M.rows.filter(r=>r.reuse).every(r=>I.path_proofs.some(p=>p.path===r.canonical_path&&p.identity.git_blob===r.identity.git_blob)));
 check("52 prior exact catalog reuses",M.prior_context_reuses.length===52&&M.prior_context_reuses.every(r=>I.path_proofs.some(p=>p.path===r.canonical_path&&p.identity.git_blob===r.identity.git_blob)));
 for(const n of Ov.complete_raw_node_pairs){
  check("prospective raw before "+n.path,n.before_sha===null?n.before_entries.length===0:T.tree(n.before_entries).sha===n.before_sha);
  check("prospective raw after "+n.path,T.tree(n.after_entries).sha===n.after_sha);
  const inv=Ov.inverse_raw_nodes.find(x=>x.path===n.path);check("whole raw inverse "+n.path,!!inv&&inv.sha===n.before_sha&&eq(inv.entries,n.before_entries));
  if(n.before_sha){const live=currentNodes.get(n.path);check("actual complete preimage "+n.path,live?.sha===n.before_sha&&eq(T.tree(live.entries).entries,T.tree(n.before_entries).entries));}
 }
 check("full overlay counts",Ov.operations.length===924&&Ov.counts.add===923&&Ov.counts.modify===1&&Ov.counts.delete===0&&Ov.complete_raw_node_pairs.length===133&&Ov.unchanged_boundaries.length===52);
 check("overlay inverse root",Ov.inverse_restores===M.scope.canonical_base.tree&&Ov.computed_tree==="8c082da31a23b4cd79e202d2f8ff1927e86a9754");
 const rt=Ov.complete_raw_node_pairs.find(n=>n.path==="");
 check("all twelve other roots exact",rt.before_entries.filter(e=>e.path!=="research").length===12&&rt.before_entries.filter(e=>e.path!=="research").every(e=>rt.after_entries.some(a=>eq(a,e))));
 const apply=(s,spans)=>{let at=0,out="";for(const p of spans){if(p.offset_utf16<at||s.slice(p.offset_utf16,p.offset_utf16+p.remove.length)!==p.remove)throw Error("span preimage");check("UTF8 offset "+p.offset_utf8,H.utf8(s.slice(0,p.offset_utf16)).length===p.offset_utf8);out+=s.slice(at,p.offset_utf16)+p.insert;at=p.offset_utf16+p.remove.length;}return out+s.slice(at);};
 const pair=I.parent_pair;pinCheck("whole parent before",pair.before.complete_utf8,pair.before.identity);pinCheck("whole parent after",pair.after.complete_utf8,pair.after.identity);
 check("one full forward/inverse span",pair.forward.length===1&&pair.inverse.length===1&&apply(pair.before.complete_utf8,pair.forward)===pair.after.complete_utf8&&apply(pair.after.complete_utf8,pair.inverse)===pair.before.complete_utf8&&pair.after.identity.bytes-pair.before.identity.bytes===182);
 let endpoints=0;
 for(const m of M.current_modules){
  const src=whole.get(m.source.blob);check("literal source and module "+m.module,!!src&&src.identity.sha256===m.source.sha256&&bySHA.get(m.source.blob)?.canonical_path===m.canonical_source);
  check("historical module boundary "+m.module,m.active_canonical_admission===false&&m.current_compilation===null&&m.current_replay===null);
  const im=M.direct_import_reconstruction.find(x=>x.module===m.module),names=src.complete_utf8.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
  check("complete literal import list "+m.module,eq(names,im?.imports.map(x=>x.module)));
  for(const name of m.endpoints){const short=name.slice(name.lastIndexOf(".")+1);check("declared endpoint token "+name,new RegExp("\\b(?:theorem|def|lemma|abbrev)\\s+"+short+"\\b").test(src.complete_utf8));}
  endpoints+=m.endpoint_count;
 }
 check("15 modules and 180 historical endpoints",M.current_modules.length===15&&endpoints===180);
 for(const r of I.direct_import_bodies)pinCheck("unchanged complete dependency "+r.path,r.complete_utf8,r.identity);
 const normalize=p=>{const out=[];for(const s of p.split("/")){if(s===".."){if(!out.length)throw Error("link escape");out.pop();}else if(s&&s!==".")out.push(s);}return out.join("/");};
 const liveLeaf=p=>{const dir=p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",n=currentNodes.get(dir);return n?.entries.find(e=>e.path===p.slice(p.lastIndexOf("/")+1));};
 for(const [from,body] of [[M.root+"/README.md",I.guide], [pair.path,pair.after.complete_utf8]]){
  for(const match of body.matchAll(/\]\(([^)]+)\)/g)){
   const url=match[1];if(/^[a-z]+:/.test(url))continue;const path=normalize(from.slice(0,from.lastIndexOf("/"))+"/"+url.split("#")[0]).replace(/\/$/,"");
   const op=Ov.operations.find(o=>o.path===path),current=liveLeaf(path);
   const directory=Ov.complete_raw_node_pairs.some(n=>n.path===path)||currentNodes.has(path)||(liveLeaf(path)?.type==="tree");
   check("navigation target "+from+" -> "+url,!!op||!!current||directory||I.allow_prior_parent_links.includes(path));
  }
 }
 check("qualified guide boundary",I.guide.includes("Decimal196 and the global first-hit k=1 obligation remain open")&&I.guide.includes("No fresh 133 MB payload download")&&I.guide.includes("three generic counterexample theorems"));
 return {schema:"p196-main28-current-canonical-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,failures:checks.filter(x=>!x.pass),complete_checks:checks,scope:{original_cut:M.scope.original_tip,canonical_base:M.scope.canonical_base,prospective_tree:Ov.computed_tree,operations:Ov.counts,derived_files:39016,actual_native:null},reuse:{original_structural_checks:14378,original_evidence:{git_blob:"0f5bd8207db24b5a74a2bc4c08f65bc97b9d36e9",bytes:2666911,sha256:"edc53eb81f8b0035f43c3134a36561cad58f9508af03d1269d827cdf73e668a4"},qualification:"The already-sealed original structural scope is reused, not relabelled as a fresh payload-byte read."}};
};