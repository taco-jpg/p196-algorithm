function reviewStage34ListedThirteen(api, history, fibre, parentPeer, H) {
 const initialize = (function makeStage34Review(api,H){
 const totals={},failures=[];let comparisons=0;
 const ck=(topic,label,v)=>{comparisons++;totals[topic]=(totals[topic]||0)+1;if(!v)failures.push({topic,label});return !!v;};
 const idEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const strip=s=>{let o="",i=0,d=0,line=false;while(i<s.length){const c=s[i],n=s[i+1];if(line){o+=c==="\n"?"\n":" ";if(c==="\n")line=false;i++;}else if(d){if(c==="/"&&n==="-"){d++;o+="  ";i+=2;}else if(c==="-"&&n==="/"){d--;o+="  ";i+=2;}else{o+=c==="\n"?"\n":" ";i++;}}else if(c==="/"&&n==="-"){d=1;o+="  ";i+=2;}else if(c==="-"&&n==="-"){line=true;o+="  ";i+=2;}else{o+=c;i++;}}return o;};
 const imports=s=>[...strip(s).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const parseWords=t=>[...t.matchAll(/⟨\[([0-9,\s]*)\],\s*(none|some\s+[0-9]+)⟩/g)].map(m=>({pairs:m[1].trim()?m[1].split(",").map(x=>Number(x.trim())):[],center:m[2]==="none"?null:Number(m[2].replace("some","").trim())}));
 const encode=w=>w.pairs.map(x=>String.fromCharCode(97+x)).join("")+(w.center===null?"A":String.fromCharCode(66+w.center/2));
 const decode=s=>({pairs:[...s.slice(0,-1)].map(x=>x.charCodeAt(0)-97),center:s.at(-1)==="A"?null:2*(s.charCodeAt(s.length-1)-66)});
 const full=w=>w.pairs.concat(w.center===null?[]:[w.center],[...w.pairs].reverse());
 const ready=w=>{const q=full(w);return q.length>0&&q[0]>0&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&(w.center===null||w.center%2===0);};
 const residue=w=>full(w).reduce((r,x)=>(10*r+x)%11,0);
 function next(w){let carry=0;const ds=[];for(const x of full(w)){const z=x+carry;ds.push(z%10);carry=Math.floor(z/10);}if(carry)ds.push(carry);return{pairs:Array.from({length:Math.floor(ds.length/2)},(_,i)=>ds[i]+ds[ds.length-1-i]),center:ds.length%2?2*ds[Math.floor(ds.length/2)]:null};}
 const identify=(topic,label,e)=>ck(topic,label,idEq(H.id(e.full_text),e.identity));
 return {ck,idEq,same,canonical,strip,imports,parseWords,encode,decode,full,ready,residue,next,identify,
 own:new Map(api.own_inventory.map(x=>[x.name.split(".").at(-1),x])),
 caps:new Map(api.exact_project_captures.map(x=>[x.name,x])),
 authorConditions:new Map(),counts:{},
 finish:()=>({comparisons,topics:totals,failures})};
});
 const staticReview = (function reviewStage34Static(api,history,fibre,H,c){
 const {ck,idEq,same,strip,imports,identify,own,parseWords,encode}=c,ac=c.authorConditions;
 const src=api.selected_source.full_text,mod=api.selected_source.module,clean=strip(src);
 identify("identities","selected source",api.selected_source);identify("identities","imported audit",api.imported_audit);
 for(const [n,o] of Object.entries(api.whole_project_owners))ac.set("project_owner_"+n,identify("project owners",n,o));
 for(const [n,o] of Object.entries(api.whole_standard_owners))ac.set("standard_owner_"+n,identify("standard owners",n,o));
 const owners={...api.whole_project_owners,...api.whole_standard_owners,[mod]:api.selected_source};
 for(const x of [...api.exact_project_captures,...api.exact_standard_captures,...api.own_inventory]){
  const o=owners[x.owner],validOwner=!!o&&idEq(o.identity,x.owner_identity),validSpan=o?.full_text.slice(x.span.start,x.span.end).trimEnd()===x.full_declaration.trimEnd(),validHeader=idEq(H.id(x.header),x.header_identity)&&x.full_declaration.startsWith(x.header);
  ck("complete captures",x.name+" owner",validOwner);ck("complete captures",x.name+" span",validSpan);ck("complete captures",x.name+" header",validHeader);
  ac.set("capture_"+x.name,validOwner&&validSpan&&validHeader);
 }
 const names=[...clean.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 const audits=[...clean.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>mod+"."+m[1]);
 const ds=[...api.imported_audit.full_text.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1]);
 const ts=[...api.imported_audit.full_text.matchAll(/^#check\s+(.+)$/gm)].map(m=>m[1]);
 ac.set("six_audits",audits.length===6&&same(audits,api.ordered_audits)&&same(audits,ds)&&same(audits,ts));
 ac.set("eight_proofs",[...clean.matchAll(/^(?:private\s+)?theorem\s+/gm)].length===8);
 ac.set("eleven_declarations",names.length===11);
 ac.set("no_prohibited_proofs",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
 ac.set("source_import_literal",same(imports(src),["P196.OriginalCountObserver.TenthModElevenFibreThree"]));
 const g=api.complete_import_graph,pos=new Map(g.topological_modules.map((m,i)=>[m,i]));let topo=true;
 ac.set("graph16",g.project_nodes.length===16&&g.topological_modules.length===16&&pos.size===16);
 for(const n of g.project_nodes){
  const o=owners[n.module];ck("closure",n.module+" identity",o&&idEq(o.identity,n.identity));ck("closure",n.module+" literal imports",o&&same(imports(o.full_text),n.imports));
  for(const p of n.imports.filter(x=>x.startsWith("P196.")))if(!pos.has(p)||pos.get(p)>=pos.get(n.module))topo=false;
 }
 ac.set("all_project_imports_precede",topo);
 const actual=parseWords(own.get("stage34Actual").full_declaration)[0],rejected=parseWords(own.get("stage34Rejected").full_declaration),listed=[actual,...rejected],codes=listed.map(encode);
 c.actual=actual;c.rejected=rejected;c.listed=listed;c.codes=codes;
 ac.set("twelve_negative_words",rejected.length===12&&same(rejected.map(encode),history.excluded));ac.set("only_actual_retained",same(history.retained,[encode(actual)]));
 const reproduced=api.author_checks.value.checks.map(x=>({label:x.label,passed:ac.get(x.label)===true}));
 for(const x of reproduced)ck("author reproduction",x.label,x.passed);
 ck("author reproduction","148 exact author labels/results",reproduced.length===148&&ac.size===148&&same(reproduced,api.author_checks.value.checks));
 ck("author reproduction","saved author report identity",idEq(H.id(JSON.stringify(api.author_checks.value,null,2)+"\n"),api.author_checks.identity));
 ck("source interface","11-declaration independent outline",same(names,api.own_inventory.map(x=>x.name.split(".").at(-1))));
 ck("literal words","13 distinct words",codes.length===13&&new Set(codes).size===13);
 ck("literal words","exact listed/saved fibre set",same([...codes].sort(),[...fibre.fibre.words].sort()));
 ck("literal words","single target complete",fibre.fibre.complete===true&&fibre.target.word===encode(actual)&&fibre.fibre.weak_word_count===3728);
 ck("literal words","global exploration remains partial",fibre.status==="INCOMPLETE_TARGET_FIBRE_EXPLORATION"&&fibre.stop==="FORCED_CELL_LIMIT");
 for(const w of listed){ck("literal words",encode(w)+" count/center",w.pairs.length===8&&w.center===10);ck("literal words",encode(w)+" Ready",c.ready(w));}
 const prior=parseWords(c.caps.get("P196.OriginalCountObserver.TenthModElevenFibreThree.nextActual").full_declaration)[0];
 ck("original step","exact stage33-to34 physical map",same(c.next(prior),actual));
 ck("original step","exact encodings",encode(prior)==="holikpljI"&&encode(actual)==="pjdsbmeaG");
 const startup=parseWords(c.caps.get("P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.startupFifteen").full_declaration).map(encode);
 ck("startup","15 distinct startup rows",startup.length===15&&new Set(startup).size===15);
 for(const w of codes)ck("startup",w+" excluded",!startup.includes(w));
 for(const n of ["history_ten_thirteen_iff","domain_thirteen_iff","literal196_thirteen_unique","canonical_thirteen_unique"])ck("scope",n+" explicit membership",own.get(n).header.includes("∈ stage34Fibre13"));
 ck("scope","canonical threshold",own.get("canonical_thirteen_unique").header.includes("(hk : 15 ≤ k)")&&own.get("canonical_thirteen_unique").full_declaration.includes("canonical_history_after d q L 10 k hCan hRep hk"));
 ck("scope","literal all-time domain reused",own.get("literal196_thirteen_unique").full_declaration.includes("tenth_domain_literal_all_times k"));
 ck("scope","H10 exactness direction",own.get("history_ten_thirteen_iff").full_declaration.includes("(history_check_exact 10 w).mpr h"));
 ck("scope","forward closure on SAME prior word",own.get("stage34_actual_has_ten_history").full_declaration.includes("history_forward_closed 10 nextActual next_actual_has_ten_history"));
 ck("scope","explicit non-exhaustion boundary",api.boundaries.signature_to_list_exhaustion===false&&api.boundaries.all_time_safety===false&&api.boundaries.listed_membership_premise_retained===true);
 ck("scope","ordinary finite decide checks",["stage34_rejections_checked","stage34_startup_disjoint"].every(n=>own.get(n).full_declaration.endsWith("by\n  decide")));
});
 const savedReview = (function reviewStage34Saved(api,history,fibre,H,c){
 const {ck,same,encode,decode,ready,residue,next}=c,nodes=new Map(history.membership_nodes.map(r=>[r.depth+"/"+r.word,r])),ps=new Map(history.new_parent_dag.map(r=>[r.word,r.parents]));
 ck("saved DAG","1787 unique nodes",nodes.size===1787&&nodes.size===history.membership_nodes.length);
 ck("saved DAG","1700 unique saved parent sets",ps.size===1700&&ps.size===history.new_parent_dag.length);
 let edges=0,children=0;
 for(const r of history.new_parent_dag){
  ck("saved DAG",r.word+" duplicate-free",new Set(r.parents).size===r.parents.length);
  for(const p of r.parents){edges++;ck("original equations",p+" Ready",ready(decode(p)));ck("original equations",p+" -> "+r.word,encode(next(decode(p)))===r.word);}
 }
 ck("saved DAG","1760 saved edges",edges===1760&&edges===history.new_parent_edges);
 for(const r of history.membership_nodes){
  const z=r.derivation;
  ck("saved decisions",r.depth+"/"+r.word+" well formed",Number.isInteger(r.depth)&&r.depth>=0&&r.depth<=10&&ready(decode(r.word))&&typeof r.member==="boolean");
  if(z.kind==="SAVED_DEPTH24_LAYER"){
   ck("saved decisions",r.word+" exact prior positive",r.word==="qqengjchA"&&r.depth===8&&r.member===true&&z.valid_count===19);continue;
  }
  const all=z.all_original_parents,valid=all.filter(p=>residue(decode(p))===0);
  ck("saved decisions",r.word+" exact mod11 filter",same(valid,z.valid_original_parents));
  if(ps.has(r.word))ck("saved decisions",r.word+" saved parent set identity",same(all,ps.get(r.word)));
  for(const ch of z.children){children++;const target=nodes.get(ch.depth+"/"+ch.word);ck("saved decisions",r.word+" child "+ch.word,target&&ch.depth===r.depth-1&&target.member===ch.member);}
  if(z.kind==="ALL_ORIGINAL_PARENTS_EXCLUDED")ck("saved decisions",r.word+" all valid children false",r.member===false&&same(z.children.map(x=>x.word),valid)&&z.children.every(x=>x.member===false));
  else if(z.kind==="ONE_ORIGINAL_PARENT")ck("saved decisions",r.word+" positive witness",r.member===true&&z.parent_depth===r.depth-1&&valid.includes(z.parent)&&z.children.some(x=>x.word===z.parent&&x.member===true)&&encode(next(decode(z.parent)))===r.word);
  else ck("saved decisions",r.word+" recognized case",false);
 }
 for(const r of history.records)ck("saved decisions",r.word+" exact root",r.depth===10&&nodes.get("10/"+r.word)?.member===r.member);
 ck("saved decisions","13 exact listed roots",history.records.length===13&&same([...history.words].sort(),[...c.codes].sort()));
 c.counts.saved_physical_edges=edges;c.counts.saved_child_links=children;
});
 const nativeReview = (function reviewStage34Native(api,parentPeer,H,c){
 const {ck,idEq,identify,canonical}=c,nq=api.native_qualification.inherited_exact_author_qualification,g=api.complete_import_graph;
 identify("native provenance","complete first10 catalog",nq.first10_current_provider_catalog);
 for(const e of nq.complete_first10_original_qualified_receipts)identify("native provenance","first10 receipt "+e.identity.git_blob,e);
 for(const row of nq.selected_first10_rows)ck("native provenance",row.module+" source tuple",idEq(row.source,api.whole_project_owners[row.module].identity)&&!!row.object.git_blob);
 for(const [label,e,row] of [["mod11",nq.mod11.native_receipt,nq.mod11.row],["history",nq.history.complete_evidence.native_receipt,nq.history.row]]){
  identify("native provenance",label+" receipt",e);const r=JSON.parse(e.full_text);
  ck("native provenance",label+" exact source",idEq(row.source,api.whole_project_owners[row.module].identity)&&idEq(r.source,row.source));
  ck("native provenance",label+" original PASS",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.invocations===1&&Object.values(r.stages).every(s=>s.exit_code===0));
  ck("native provenance",label+" original object",idEq(r.object,row.object));
 }
 ck("native provenance","12 qualified/3 pending",g.prerequisite_count===15&&g.qualified_prerequisite_count===12&&g.pending_prerequisite_count===3);
 ck("native provenance","parent peer exact parsed object",canonical(parentPeer)===canonical(api.native_qualification.current_parent_closed_peer_API.value));
 ck("native provenance","subject native pending",api.boundaries.native_status==="PENDING"&&g.project_nodes.at(-1).status==="SOURCE_ONLY_NO_NATIVE_ENTRY");
});
 const c = initialize(api,H);
 staticReview(api,history,fibre,H,c);
 savedReview(api,history,fibre,H,c);
 nativeReview(api,parentPeer,H,c);
 return {schema:"B537_STAGE34_LISTED13_INDEPENDENT_CHECKS_V1",...c.finish(),counts:{declarations:11,proof_bodies:8,audits:6,whole_project_prerequisite_owners:15,whole_standard_owners:18,project_captures:67,standard_captures:28,literal_words:13,negative_words:12,startup_words:15,saved_decision_nodes:1787,saved_parent_sets:1700,...c.counts},author_checks_reproduced:148,qualification:"Static source/API review plus replay of saved forward equations and saved decision links. No new inverse search, observer census, Lean/native execution or fibre-exhaustiveness theorem."};
}
