return function(H,R,X){
 const checks=[],failures=[];const add=(ok,name,detail)=>{const q={name,ok:!!ok};if(!ok){q.detail=detail;failures.push(q);}checks.push(q);};
 const samePin=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b);
 const tuple=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}:null;
 const keyTuple=e=>e?{mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}:null;
 const T=(a,b)=>eq(keyTuple(a),keyTuple(b));
 const pinText=(text,pin,label)=>add(typeof text==="string"&&samePin(H.pin(text),pin),label);
 function rawCheck(delta,label){
  const pairs=new Map(delta.raw_pairs.map(p=>[p.path,p]));
  add(pairs.size===delta.raw_pairs.length,label+": raw paths unique");
  const derived=[],unchanged=[],visited=new Set();
  for(const p of delta.raw_pairs){
   add(!p.before||R.treeHash(p.before_entries)===p.before,label+": before "+p.path);
   add(!p.after||R.treeHash(p.after_entries)===p.after,label+": after "+p.path);
   add(p.before!==null||p.before_entries.length===0,label+": absent before "+p.path);
   add(p.after!==null||p.after_entries.length===0,label+": absent after "+p.path);
  }
  function walk(path,a,b){
   if(a===b){if(a)unchanged.push(path);return;}
   const p=pairs.get(path);add(!!p&&p.before===a&&p.after===b,label+": linked pair "+path);if(!p)return;visited.add(path);
   const A=new Map(p.before_entries.map(e=>[e.path,e])),B=new Map(p.after_entries.map(e=>[e.path,e]));
   for(const name of [...new Set([...A.keys(),...B.keys()])].sort()){
    const old=A.get(name)||null,now=B.get(name)||null,q=path?path+"/"+name:name;
    if(T(old,now)){unchanged.push(q);continue;}
    if(old?.type==="tree"||now?.type==="tree"){
     if(old&&old.type!=="tree")derived.push({path:q,kind:"DELETE",before:tuple(old),after:null});
     walk(q,old?.type==="tree"?old.sha:null,now?.type==="tree"?now.sha:null);
     if(now&&now.type!=="tree")derived.push({path:q,kind:"ADD",before:null,after:tuple(now)});
    }else derived.push({path:q,kind:!old?"ADD":!now?"DELETE":"MODIFY",before:tuple(old),after:tuple(now)});
   }
  }
  const root=pairs.get("");add(!!root,label+": complete root");
  if(root)walk("",root.before,root.after);
  const order=a=>a.slice().sort((a,b)=>a.path.localeCompare(b.path));
  add(eq(order(derived),order(delta.operations)),label+": complete derived operations");
  add(visited.size===pairs.size,label+": every raw pair rooted");
  add(eq(unchanged.slice().sort(),delta.unchanged_boundaries.map(x=>x.path).sort()),label+": complete unchanged boundary paths");
  const unmap=new Map(delta.unchanged_boundaries.map(x=>[x.path,x.entry]));
  for(const path of unchanged){const name=path.split("/").pop(),parent=path.includes("/")?path.slice(0,path.lastIndexOf("/")):"",p=pairs.get(parent);if(p){const a=p.before_entries.find(x=>x.path===name),b=p.after_entries.find(x=>x.path===name);add(T(a,b)&&T(a,unmap.get(path)),label+": exact boundary "+path);}}
 }
 function applyBytes(bytes,span,inverse,label){
  const a=H.utf8(inverse?span.inserted_utf8:span.removed_utf8),b=H.utf8(inverse?span.removed_utf8:span.inserted_utf8),offset=span.offset_utf8;
  add(Number.isSafeInteger(offset)&&offset>=0&&offset+a.length<=bytes.length,label+": finite offset");
  const at=bytes.slice(offset,offset+a.length);add(at.length===a.length&&at.every((x,i)=>x===a[i]),label+": exact span preimage");
  const v=new Uint8Array(bytes.length-a.length+b.length);v.set(bytes.slice(0,offset));v.set(b,offset);v.set(bytes.slice(offset+a.length),offset+b.length);return v;
 }
 function checkPair(p,label){
  pinText(p.complete_before_utf8,p.before_identity,label+": whole before");
  pinText(p.complete_after_utf8,p.after_identity,label+": whole after");
  let b=H.utf8(p.complete_before_utf8);
  for(let i=0;i<p.sequential_utf8_spans.length;i++){const s=p.sequential_utf8_spans[i];add(samePin(H.identity(b),s.before_identity),label+": forward identity "+i);b=applyBytes(b,s,false,label+": forward "+i);add(samePin(H.identity(b),s.after_identity),label+": forward result "+i);}
  add(samePin(H.identity(b),p.after_identity),label+": complete forward");
  for(let i=p.sequential_utf8_spans.length-1;i>=0;i--){const s=p.sequential_utf8_spans[i];add(samePin(H.identity(b),s.after_identity),label+": inverse identity "+i);b=applyBytes(b,s,true,label+": inverse "+i);add(samePin(H.identity(b),s.before_identity),label+": inverse result "+i);}
  add(samePin(H.identity(b),p.before_identity),label+": complete inverse");
 }
 const g=X.graph,commits=new Map(),position=new Map(g.topological_order.map((s,i)=>[s,i])),boundaries=new Set(g.accepted_boundaries);
 add(g.original_base==="8b7561d2708ebabfe445a25cd4d95cbf3b72cf30"&&g.original_tip==="e768c5b48702faa91f19655cfb655d4b40c98bc8","fixed original cut");
 add(g.complete_new_commit_records.length===38&&g.topological_order.length===38,"38 complete original commits");
 for(const r of g.complete_new_commit_records){pinText(r.complete_provider_utf8,r.identity,"original commit provider "+r.parsed.sha);add(eq(JSON.parse(r.complete_provider_utf8),r.parsed),"original commit parsed equality "+r.parsed.sha);commits.set(r.parsed.sha,r.parsed);for(const p of r.parsed.parents)add(position.has(p.sha)?position.get(p.sha)<position.get(r.parsed.sha):boundaries.has(p.sha),"original parent ancestry "+r.parsed.sha+"/"+p.sha);}
 add(commits.size===38&&position.size===38,"original commit domains unique");
 add(eq(commits.get(g.original_tip).parents.map(x=>x.sha),[g.original_base,"675d76fb8608ca13be23f68c60f7305140eae3e4"]),"original tip ordered parents");
 for(const r of g.accepted_original_boundary_proof.complete_observed_records){pinText(r.complete_provider_utf8,r.identity,"accepted old commit provider "+r.parsed.sha);add(eq(JSON.parse(r.complete_provider_utf8),r.parsed),"accepted old commit parsed "+r.parsed.sha);}
 const stages=[];for(let i=0;i<X.historyParts.length;i++){const r=X.historyParts[i];pinText(r.text,r.identity,"history part "+i);const p=JSON.parse(r.text);add(p.part_index===i&&samePin(p.graph,X.historyIndex.graph),"history part joins "+i);stages.push(...p.complete_stages);}
 add(eq(stages.map(s=>s.commit),g.topological_order),"complete chronological order");
 let originalOps=0,originalRaw=0;const kinds={ADD:0,MODIFY:0,DELETE:0},roots={};
 for(const s of stages){const c=commits.get(s.commit);add(!!c&&c.tree.sha===s.tree&&eq(c.parents.map(x=>x.sha),s.ordered_parents),"history commit context "+s.commit);rawCheck(s.delta,"history "+s.commit.slice(0,8));const p=s.delta.raw_pairs.find(p=>p.path==="");add(p.before===s.first_parent_tree&&p.after===s.tree,"history exact root "+s.commit);originalOps+=s.delta.operations.length;originalRaw+=s.delta.raw_pairs.length;for(const o of s.delta.operations){kinds[o.kind]++;const r=o.path.split("/")[0];roots[r]=(roots[r]||0)+1;}}
 add(originalOps===5468&&originalRaw===955&&eq(kinds,{ADD:3977,MODIFY:172,DELETE:1319}),"whole chronological accounting");
 add(eq(roots,X.historyIndex.totals.roots),"chronological root accounting");
 rawCheck(X.net,"fixed original net");
 add(X.net.operations.length===681&&X.net.operations.filter(o=>o.kind==="ADD").length===670&&X.net.operations.filter(o=>o.kind==="MODIFY").length===11,"exact original net 670A11M");
 const originalResearch=X.net.operations.filter(o=>o.path.startsWith("research/")),deferred=X.net.operations.filter(o=>o.path.startsWith("docs/"));
 add(originalResearch.length===672&&deferred.length===9&&X.net.operations.every(o=>/^(research|docs)\//.test(o.path)),"selected research and deferred generated docs");
 const sourcePaths=new Map(),bodies=new Map();
 for(const r of X.bodyIndex.records){add(!bodies.has(r.identity.git_blob),"body index unique "+r.identity.git_blob);bodies.set(r.identity.git_blob,r);for(const p of r.original_paths){add(!sourcePaths.has(p.path),"original path unique "+p.path);sourcePaths.set(p.path,{...p,identity:r.identity,encoding:r.encoding});}}
 add(bodies.size===611&&sourcePaths.size===672,"complete selected body domain");
 add(X.bodyIndex.parts.reduce((n,p)=>n+p.record_count,0)===611&&X.bodyIndex.parts.length===6,"required six full-body parts");
 add([...bodies.values()].reduce((n,r)=>n+r.identity.bytes,0)===13578562,"complete selected unique bytes");
 add(originalResearch.reduce((n,o)=>n+o.after.size,0)===13720532,"complete research path-role bytes");
 for(const o of originalResearch){const r=sourcePaths.get(o.path);add(!!r&&r.identity.git_blob===o.after.sha&&r.identity.bytes===o.after.size&&r.mode===o.after.mode,"body index exact original tuple "+o.path);}
 const destinations=new Set(),routeBySource=new Map();
 for(const r of X.routing.rows){const p=sourcePaths.get(r.original.path);add(!!p&&samePin(p.identity,r.original)&&p.mode===r.original.mode,"routing original identity "+r.original.path);add(samePin(r.after,r.original)&&r.after.mode===r.original.mode,"routing literal after "+r.destination);add(r.original.commit===g.original_tip&&r.original.tree===commits.get(g.original_tip).tree.sha,"routing exact context "+r.destination);add(!destinations.has(r.destination),"destination unique "+r.destination);destinations.add(r.destination);routeBySource.set(r.original.path,r);add(r.destination.startsWith(X.routing.profile_root+"/")||r.destination.startsWith(X.routing.automata_root+"/"),"mathematical destination "+r.destination);add(!/\.lean$/.test(r.destination)&&!r.destination.includes("/.github/"),"no active Lean or nested workflow "+r.destination);if(/\.(py|sh)$/.test(r.original.path))add(/\.(py|sh)\.original$/.test(r.destination),"inert historical driver "+r.destination);add(!/researcher[0-9]|agent[0-9]|528|531/.test(r.destination),"no owner-number destination "+r.destination);}
 add(destinations.size===672&&routeBySource.size===672,"all 672 historical roles retained");
 add(X.routing.rows.filter(r=>r.original.path.endsWith(".lean.in")).length===122,"122 loose Lean input paths"); add(X.routing.rows.filter(r=>r.original.path.endsWith(".lean.txt")).length===8,"eight exact failed/source Lean text snapshots");
 add(X.routing.rows.filter(r=>r.after.mode==="100755").length===1,"original executable mode retained once");
 for(const c of X.contexts.records){pinText(c.text,c.identity,"literal status context "+c.path);const r=sourcePaths.get(c.path);add(!!r&&samePin(r.identity,c.identity),"status context source join "+c.path);}
 add(X.contexts.records.length===25,"25 complete status contexts");
 const authored=new Map(X.authored.map(r=>[r.path,r]));add(authored.size===7,"seven current authored bodies");
 for(const r of X.authored)pinText(r.text,r.identity,"authored body "+r.path);
 for(const p of X.pairs.pairs)checkPair(p,"canonical text "+p.path);
 add(X.pairs.pairs.length===3&&X.pairs.pairs.reduce((n,p)=>n+p.sequential_utf8_spans.length,0)===4,"three canonical pairs four spans");
 for(const p of X.pairs.pairs){const c=X.binding.canonical_preimages.find(r=>r.path===p.path),a=authored.get(p.path);add(!!c&&samePin(c.identity,p.before_identity)&&c.text===p.complete_before_utf8,"canonical exact preimage "+p.path);add(!!a&&samePin(a.identity,p.after_identity)&&a.text===p.complete_after_utf8,"canonical exact current "+p.path);}
 const mapRows=[];
 for(const r of X.authored.filter(r=>r.path.endsWith("/ORIGIN_MAP.json"))){const m=JSON.parse(r.text);add(m.original_publication.commit===g.original_tip&&m.original_publication.required_preservation_parent===g.original_tip,"origin map original parent "+r.path);add(m.current_native_acceptance===null&&m.global_obligation_ledger==="docs/OPEN_PROBLEMS.md#authoritative-obligation-table","origin map status and global ledger "+r.path);add(samePin(m.current_navigation,authored.get(m.subject_root+"/README.md").identity),"origin map current guide "+r.path);mapRows.push(...m.complete_aliases);}
 add(eq(mapRows.slice().sort((a,b)=>a.destination.localeCompare(b.destination)),X.routing.rows.slice().sort((a,b)=>a.destination.localeCompare(b.destination))),"all complete origin aliases exact");
 for(const r of X.authored.filter(r=>r.role==="current subject navigation")){add(r.text.includes("Lean sources remain")&&r.text.includes("`.lean.in` inputs or `.lean.txt` snapshots"),"loose source qualification "+r.path);add(r.text.includes("opaque ZIP")&&r.text.includes("historical")&&r.text.includes("No current canonical compilation"),"historical archive qualification "+r.path);}
 const O=X.operations.operations;add(O.length===679&&O.filter(o=>o.kind==="ADD").length===676&&O.filter(o=>o.kind==="MODIFY").length===3&&O.every(o=>o.path.startsWith("research/")),"exact finite physical domain");
 const byDest=new Map(O.map(o=>[o.path,o]));add(byDest.size===679,"physical paths unique");
 for(const r of X.routing.rows){const o=byDest.get(r.destination);add(!!o&&o.kind==="ADD"&&o.before===null&&eq(o.after,r.after),"physical literal payload "+r.destination);add(o.origin.commit===g.original_tip&&o.origin.path===r.original.path&&samePin(o.origin.identity,r.original)&&o.source_to_current===null,"physical exact original context "+r.destination);}
 for(const r of X.authored){const o=byDest.get(r.path);add(!!o&&samePin(o.after,r.identity)&&o.after.mode==="100644"&&o.origin===null,"physical authored role "+r.path);}
 const physicalDelta={raw_pairs:X.overlay.raw_pairs,unchanged_boundaries:X.overlay.unchanged_boundaries,operations:O.map(o=>({path:o.path,kind:o.kind,before:o.before?{path:o.path.split("/").pop(),mode:o.before.mode,type:"blob",sha:o.before.git_blob,size:o.before.bytes}:null,after:o.after?{path:o.path.split("/").pop(),mode:o.after.mode,type:"blob",sha:o.after.git_blob,size:o.after.bytes}:null}))};
 rawCheck(physicalDelta,"physical");
 add(eq(X.overlay.operations,O),"overlay complete operation equality");
 add(X.overlay.raw_pairs.length===153&&X.overlay.unchanged_boundaries.length===107,"153 raw pairs 107 boundaries");
 add(X.overlay.before_tree==="8c18f3250557e3147b49f0e7d0faf8a0dd76e82c"&&X.overlay.after_tree===X.binding.expected_tree,"physical accepted base and prospective root");
 const root=X.overlay.raw_pairs.find(p=>p.path===""),ar=new Map(root.after_entries.map(x=>[x.path,x]));
 for(const b of root.before_entries)if(b.path!=="research")add(T(b,ar.get(b.path)),"unchanged top-level root "+b.path);
 add(root.before_entries.filter(b=>b.path!=="research").length===12,"twelve unrelated roots exact");
 add(X.overlay.inverse.restores_tree===X.overlay.before_tree&&eq(X.overlay.inverse.operations,O.slice().reverse().map(o=>({path:o.path,kind:o.kind==="ADD"?"DELETE":o.kind==="DELETE"?"ADD":"MODIFY",before:o.after,after:o.before}))),"complete operation inverse");
 add(eq(X.overlay.inverse.raw_pairs,X.overlay.raw_pairs.slice().reverse().map(p=>({path:p.path,before:p.after,after:p.before,before_entries:p.after_entries,after_entries:p.before_entries}))),"complete raw inverse");
 const prefix="research/automata/actual196-folded-dfa/",sum=X.pairs.pairs.find(p=>p.path===prefix+"SHA256SUMS"),readme=X.pairs.pairs.find(p=>p.path===prefix+"README.md");
 const oldLines=sum.complete_before_utf8.trimEnd().split("\n"),newLines=sum.complete_after_utf8.trimEnd().split("\n"),newMap=new Map(newLines.map(l=>{const at=l.indexOf("  ");return[l.slice(at+2),l.slice(0,at)];}));
 add(newMap.size===newLines.length,"checksum paths unique");
 const expectedOld=oldLines.map(l=>l===readme.before_identity.sha256+"  ./README.md"?readme.after_identity.sha256+"  ./README.md":l);
 add(eq(newLines.slice(0,oldLines.length),expectedOld),"all prior checksum rows literal except current README");
 const expectedNew=O.filter(o=>o.kind==="ADD"&&o.path.startsWith(prefix));add(expectedNew.length===253&&newLines.length-oldLines.length===253,"253 exact added checksum rows");
 for(const o of expectedNew)add(newMap.get("./"+o.path.slice(prefix.length))===o.after.sha256,"new checksum "+o.path);
 const known=new Set([...O.map(o=>o.path),...X.overlay.raw_pairs.map(p=>p.path),"docs/OPEN_PROBLEMS.md"]);
 function resolve(from,target){const a=from.split("/").slice(0,-1);for(const q of target.split("/")){if(!q||q===".")continue;if(q===".."){if(!a.length)return null;a.pop();}else a.push(q);}return a.join("/");}
 const linkTexts=X.authored.filter(r=>r.role==="current subject navigation").map(r=>({path:r.path,text:r.text})).concat(X.pairs.pairs.map(p=>({path:p.path,text:p.sequential_utf8_spans.map(s=>s.inserted_utf8).join("\n")})));
 for(const r of linkTexts)for(const m of r.text.matchAll(/\[[^\]]*\]\(([^)]+)\)/g)){const t=m[1].split("#")[0];if(!t||/^[a-z]+:\/\//i.test(t))continue;const q=resolve(r.path,t);add(!!q&&known.has(q),"new current navigation target "+r.path+" -> "+t);}
 pinText(X.binding.current_global_ledger.text,X.binding.current_global_ledger.identity,"whole current global ledger");
 add(X.binding.current_global_ledger.text.includes("## Authoritative obligation table"),"global ledger exact anchor");
 const adoption=JSON.parse(X.binding.root_adoption.text);pinText(X.binding.root_adoption.text,X.binding.root_adoption.identity,"whole actual base adoption");
 add(adoption.canonical_candidate_adopted===true&&adoption.actual.commit===X.binding.actual_base.commit&&adoption.actual.tree===X.overlay.before_tree,"genuine accepted Main31 base");
 const cp=X.binding.actual_commit_provider;pinText(cp.complete_provider_utf8,cp.identity,"whole base commit provider");add(cp.parsed.sha===X.binding.actual_base.commit&&cp.parsed.tree.sha===X.overlay.before_tree&&eq(cp.parsed.parents.map(x=>x.sha),X.binding.actual_base.ordered_parents),"exact base commit parents");
 add(eq(X.binding.ordered_proposed_parents,[X.binding.actual_base.commit,g.original_tip]),"required physical parent order");
 add(X.binding.actual_candidate===null&&X.binding.actual_candidate_adoption===null&&X.binding.native_execution===0,"no actual Main32 or native assertion");
 for(const p of X.qualification.whole_pairs)checkPair(p,"draft qualification "+p.path);
 add(X.qualification.canonical_source_payload_changes===0&&X.qualification.algorithms_changed===0,"qualification preserves original payloads");
 const totals={original_commits:38,original_operations:originalOps,original_raw_pairs:originalRaw,net_original_paths:681,research_roles:672,unique_selected_bodies:611,selected_unique_bytes:13578562,selected_path_role_bytes:13720532,physical_operations:679,additions:676,modifications:3,deletions:0,raw_directories:153,unchanged_boundaries:107,derived_candidate_files:40256,all_after_bytes:O.reduce((n,o)=>n+(o.after?.bytes||0),0),net_added_bytes:O.reduce((n,o)=>n+(o.after?.bytes||0)-(o.before?.bytes||0),0)};
 return {schema:"p196-main32-author-static-check-result-v1",passed:checks.length-failures.length,failed:failures.length,checks,failures,totals,expected_tree:X.overlay.after_tree,native_execution:0,python_execution:false,fresh_census:false,whole_payload_custody:"Reuses the complete pre-reset 611-body intake and six sealed full-body parts. Current checker authenticates their exact index/path joins and the 25 reread contexts; it does not falsely count another whole-payload pass.",archive_members:"Opaque archive bytes retained; member expectations remain original manifest claims without new extraction/replay.",actual_candidate:null};
};