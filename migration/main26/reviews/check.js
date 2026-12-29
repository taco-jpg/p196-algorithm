return function(I,H,U){
"use strict";
const checks=[], stats={}; 
const eq=U.eq, pin=x=>H.pin(x);
function ck(scope,id,ok,detail=null){checks.push({scope,id,pass:!!ok,...(ok?{}:{detail})});}
function same(scope,id,a,b){ck(scope,id,eq(a,b),{observed:a,expected:b});}
function ident(raw,id,scope,label){same(scope,label,pin(raw),id);}
function uniq(a){return [...new Set(a)];}
function order(a){return a.slice().sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);}
function typed(e){return e?{mode:e.mode,type:e.type,sha:e.sha??e.git_blob,size:e.type==="tree"?null:(e.size??e.bytes)}:null;}
function nameMap(es){return new Map(es.map(e=>[e.path,e]));}
function entrySet(es){return order(es.map(e=>({path:e.path,...typed(e)})));}
function safePath(p){return typeof p==="string"&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(x=>x&&x!=="."&&x!=="..");}
function dir(p){return p.includes("/")?p.slice(0,p.lastIndexOf("/")):"";}
function basename(p){return p.slice(p.lastIndexOf("/")+1);}
function join(a,b){return a?a+"/"+b:b;}
function project(r){return {identity:r.identity,path:r.path,role:r.role};}
const P=JSON.parse(I.packet.raw), IX=JSON.parse(I.index.raw);
const R=Object.fromEntries(P.records.map(r=>[r.path,{...r,doc:(()=>{try{return JSON.parse(r.complete_utf8);}catch{return null;}})()}]));
const X=Object.fromEntries(Object.entries(I.external).map(([k,v])=>[k,JSON.parse(v.raw)]));
const C=X["source/canonical-context.json"],PC=X["prior/Main25-context.json"],HI=X["original/fixed-history.json"],BI=X["original/body-identities.json"],RI=X["source/routing-input.json"],OV=X["source/overlay.json"],OI=X["source/overlay-input.json"],WC=X["source/whole-correspondence.json"],NC=X["source/navigation-correction.json"],NP=X["source/navigation-proofs.json"],SC=X["source/original-source-context.json"],M=R["manifest.json"].doc,REC=R["recipe.json"].doc;
ident(I.packet.raw,{bytes:2654616,git_blob:"dac5c1c0090f148438bbc93d9acf214f6067bef5",sha256:"37afda8f051d2a55c64f92d868f77446d5fffb81106e02c141c7783b86b974cd"},"identity","current SOURCE");
ident(I.index.raw,{bytes:520555,git_blob:"26c4bc0a6aebffb220f312566e5802738d3c2066",sha256:"9d6a9f43f9eadf97c8af0439377842afd3fda57ffba2cbcb6dfe59c55e70624b"},"identity","current index");
same("identity","index selects exact packet",IX.packet,pin(I.packet.raw));
same("identity","complete inline descriptor domain",IX.inline_records,P.records.map(project));
same("identity","inline count",P.records.length,63);same("identity","external count",P.required_complete_external_records.length,17);
same("identity","unique inline paths",uniq(P.records.map(r=>r.path)).length,63);
for(const r of P.records)ident(r.complete_utf8,r.identity,"identity","inline "+r.path);
same("identity","external index closure",IX.required_complete_external_records,P.required_complete_external_records);
for(const r of P.required_complete_external_records){const v=I.external[r.path];ck("identity","required complete external present "+r.path,!!v&&r.required_complete_body===true);if(v)ident(v.raw,r.identity,"identity","external "+r.path);}
same("identity","packet manifest",P.manifest,R["manifest.json"].identity);same("identity","packet recipe",P.recipe,R["recipe.json"].identity);same("identity","recipe manifest",REC.manifest,R["manifest.json"].identity);
const rawCache=new Map(), commitCache=new Map();
function provider(raw,id,label){
 ident(raw,id,"provider",label+" whole");
 const d=JSON.parse(raw);
 if(Array.isArray(d.tree)){ck("provider",label+" complete nonrecursive",d.truncated===false&&d.tree.every(e=>!e.path.includes("/")));same("provider",label+" raw Git tree",U.treeHash(d.tree),d.sha);if(rawCache.has(d.sha))same("provider",label+" duplicate tuple set",entrySet(rawCache.get(d.sha)),entrySet(d.tree));rawCache.set(d.sha,d.tree);}
 else if(d.tree&&d.parents)commitCache.set(d.sha,d);
 return d;
}
for(const r of HI.complete_providers)provider(r.record.raw,r.record.identity,"original "+r.key);
for(const r of PC.complete_raw_entries)provider(r.complete_provider_json,r.identity,"accepted prior "+r.sha);
for(const r of C.complete_raw_entries)provider(r.complete_provider_json,r.provider_identity,"current context "+r.sha);
for(const [k,r]of Object.entries(I.fresh))provider(r.raw,r.identity,"fresh "+k);
const B="4484a6335a61317435be771e4fcc3ce866cb22dc",BT="f3f1db631da397c1462cc22e37b61eaea5733d15",T="9637a1f58d43fab18044c863885ba2b4171df81d",TT="901012b47826327d10739ee0e88bff88e65cf10f",AT="a34bb2290d2db3641f6de08e8f761dfe32835c3a";
same("base","fresh base commit/tree",[I.fresh.base_commit.doc.sha,I.fresh.base_commit.doc.tree.sha],[B,BT]);
same("base","fresh base root",I.fresh.base_root.doc.sha,BT);same("base","fresh original tip/tree",[I.fresh.original_tip.doc.sha,I.fresh.original_tip.doc.tree.sha],[T,TT]);
same("base","selected canonical base",C.canonical_base,{commit:B,tree:BT,derived_files:37413});same("base","overlay base",OV.canonical_base,C.canonical_base);same("base","input base",OI.canonical_base,C.canonical_base);
const chain=["daf7e978acd3142234f6650160f1d428c6cbeaf5","91cd27ae504be07fb408c57df1805ef37b0b0793","037bffae0522c26070971dc1141d800b023af85d","ee60785209483ea7fdc0dcbac306c3dfcf04fc31",T];
same("history","fixed chronological chain",HI.fixed_cut.ordered_chain,chain);
for(let j=0;j<chain.length;j++){const d=HI.fixed_cut.original_commits.find(d=>d.sha===chain[j]);ck("history","whole commit exists "+j,!!d&&!!commitCache.get(chain[j]));if(d){same("history","provider commit equality "+j,d,commitCache.get(chain[j]));if(j)same("history","sole chronological parent "+j,d.parents.map(p=>p.sha),[chain[j-1]]);}}
function transition(scope,pairs,ops,bounds,beforeRoot,afterRoot){
 const nm=new Map(pairs.map(p=>[p.path,p])), terms=[], un=[];
 same(scope,"unique raw directory domain",nm.size,pairs.length);
 for(const p of pairs){
  ck(scope,"safe directory "+p.path,p.path===""||safePath(p.path));
  for(const side of ["before","after"]){
   const es=p[side+"_entries"], sha=p[side+"_sha"];
   same(scope,side+" unique entries "+p.path,new Set(es.map(e=>e.path)).size,es.length);
   ck(scope,side+" typed entries "+p.path,es.every(e=>safePath(e.path)&&!e.path.includes("/")&&/^[a-f0-9]{40}$/.test(e.sha)&&((e.type==="tree"&&e.mode==="040000"&&(e.size===null||e.size===undefined))||(e.type==="blob"&&["100644","100755"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0))));
   if(sha===null)same(scope,side+" absent directory "+p.path,es,[]);else same(scope,side+" raw hash "+p.path,U.treeHash(es),sha);
   if(sha&&rawCache.has(sha))same(scope,side+" provider tuples "+p.path,entrySet(es),entrySet(rawCache.get(sha)));
   if(p.path){const par=nm.get(dir(p.path));ck(scope,side+" complete parent "+p.path,!!par);if(par){const en=par[side+"_entries"].find(e=>e.path===basename(p.path));same(scope,side+" parent edge "+p.path,typed(en),sha?{mode:"040000",type:"tree",sha,size:null}:null);}}
  }
  const bm=nameMap(p.before_entries),am=nameMap(p.after_entries);
  for(const n of uniq([...bm.keys(),...am.keys()]).sort()){
   const b=bm.get(n),a=am.get(n),path=join(p.path,n);
   if(eq(typed(b),typed(a))){un.push({path,entry:typed(b)});continue;}
   if(b?.type==="tree"||a?.type==="tree"){const child=nm.get(path);ck(scope,"changed tree closure "+path,!!child);if(child){same(scope,"changed tree before edge "+path,child.before_sha,b?.sha??null);same(scope,"changed tree after edge "+path,child.after_sha,a?.sha??null);}}
   else terms.push({path,before:typed(b),after:typed(a)});
  }
 }
 same(scope,"complete terminal diff",order(terms),order(ops.map(o=>({path:o.path,before:typed(o.before),after:typed(o.after)}))));
 same(scope,"complete unchanged boundary",order(un),order(bounds));
 same(scope,"before root",nm.get("")?.before_sha,beforeRoot);same(scope,"after root",nm.get("")?.after_sha,afterRoot);
 const prefixes=new Set([""]);for(const o of ops){ck(scope,"safe leaf "+o.path,safePath(o.path));let d=dir(o.path);while(d){prefixes.add(d);d=dir(d);}}
 same(scope,"exact ancestor directory domain",[...nm.keys()].sort(),[...prefixes].sort());
 function rebuild(reverse){
  const hashes=new Map(),entries=new Map();
  for(const p of pairs.slice().sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.length-a.path.length)){
   const oldSide=reverse?"after":"before",newSide=reverse?"before":"after",m=nameMap(p[oldSide+"_entries"]);
   for(const o of ops.filter(o=>dir(o.path)===p.path)){
    const before=typed(reverse?o.after:o.before),after=typed(reverse?o.before:o.after),n=basename(o.path);
    same(scope,(reverse?"inverse":"forward")+" exact preimage "+o.path,typed(m.get(n)),before);
    if(after)m.set(n,{path:n,...after});else m.delete(n);
   }
   for(const child of pairs.filter(q=>q.path&&dir(q.path)===p.path)){
    const n=basename(child.path),sha=hashes.get(child.path);
    if(sha===null)m.delete(n);else m.set(n,{path:n,mode:"040000",type:"tree",sha,size:null});
   }
   const es=[...m.values()],wanted=p[newSide+"_sha"],sha=(wanted===null&&es.length===0)?null:U.treeHash(es);
   same(scope,(reverse?"inverse":"forward")+" full entries "+p.path,entrySet(es),entrySet(p[newSide+"_entries"]));
   same(scope,(reverse?"inverse":"forward")+" computed hash "+p.path,sha,wanted);
   entries.set(p.path,es);hashes.set(p.path,sha);
  }
  return {root:hashes.get(""),hashes,entries};
 }
 const f=rebuild(false),r=rebuild(true);same(scope,"reconstructed forward root",f.root,afterRoot);same(scope,"reconstructed inverse root",r.root,beforeRoot);
 return {terms:order(terms),boundaries:order(un),nodes:nm,forward:f,inverse:r};
}
const histResults=[];
for(const s of HI.stages){const r=transition("history "+s.id,s.complete_node_pairs,s.operations,s.unchanged_boundaries,s.before_tree,s.after_tree);histResults.push(r);const bc=commitCache.get(s.before_commit),ac=commitCache.get(s.after_commit);same("history",s.id+" before commit tree",bc?.tree.sha,s.before_tree);same("history",s.id+" after commit tree",ac?.tree.sha,s.after_tree);}
const accumulated=new Map();
for(const s of HI.stages.filter(s=>s.id!=="net"))for(const o of s.operations){const prior=accumulated.get(o.path);if(prior)same("history","chronological preimage "+s.id+" "+o.path,prior.after,typed(o.before));accumulated.set(o.path,{path:o.path,before:prior?prior.before:typed(o.before),after:typed(o.after)});}
same("history","chronological composition equals net",order([...accumulated.values()].filter(o=>!eq(o.before,o.after))),histResults[histResults.length-1].terms);
const observed=new Map();
for(const s of HI.stages.filter(s=>s.id!=="net"))for(const o of s.operations)for(const side of ["before","after"]){const e=o[side];if(!e)continue;const alias={commit:s[side+"_commit"],tree:s[side+"_tree"],path:o.path,side,stage:s.id};const x=observed.get(e.sha)??{bytes:e.size,modes:new Set(),aliases:[]};same("original inventory","consistent version bytes "+e.sha,x.bytes,e.size);x.modes.add(e.mode);if(!x.aliases.some(a=>eq(a,alias)))x.aliases.push(alias);observed.set(e.sha,x);}
same("original inventory","exact 327 chronological versions",observed.size,327);same("original inventory","identity row domain",BI.identity_rows.map(r=>r.git_blob).sort(),[...observed.keys()].sort());
for(const r of BI.identity_rows){const v=observed.get(r.git_blob);same("original inventory","size "+r.git_blob,r.bytes,v?.bytes);same("original inventory","modes "+r.git_blob,r.modes.slice().sort(),[...(v?.modes??[])].sort());same("original inventory","complete aliases "+r.git_blob,r.aliases.map(U.canon).sort(),(v?.aliases??[]).map(U.canon).sort());if(r.observed_identity){same("original inventory","observed Git/size "+r.git_blob,[r.observed_identity.git_blob,r.observed_identity.bytes],[r.git_blob,r.bytes]);ck("original inventory","SHA spelling "+r.git_blob,/^[a-f0-9]{64}$/.test(r.observed_identity.sha256));if(r.publisher_expectation?.sha256)same("original inventory","publisher whole expectation "+r.git_blob,r.observed_identity.sha256,r.publisher_expectation.sha256);}}
same("original inventory","routing inventory literal",RI.original_inventory,BI.identity_rows);
const generated=BI.identity_rows.filter(r=>r.aliases.every(a=>a.path.startsWith("docs/")));
same("generated","17 original versions",generated.length,17);same("generated","whole-read qualification",generated.filter(r=>r.observed_identity).length,14);same("generated","three SHA-unread versions",generated.filter(r=>!r.observed_identity).map(r=>r.git_blob).sort(),["44e111264fb7f957b9d4af7949569a1ad5e9010e","42ce5be5bde8f40c45ba4a6cfb254958f5749a48","0943d98a8906c20f05ee626d3c789f99a4b8f16d"].sort());same("generated","packet deferred complete identities",P.deferred_generated_original_versions,generated);same("generated","index deferred literal",IX.deferred_generated_original_versions,generated);
ck("generated","saved transport failure explicit",U.canon(BI.large_generated_failure).includes("Transport closed"));
same("overlay","input operations literal",OI.operations,OV.operations);
const cur=transition("canonical overlay",OV.complete_raw_node_pairs,OV.operations,OV.unchanged_boundaries,BT,AT);
same("overlay","complete input base nodes",order(OI.base_nodes.map(p=>({...p,entries:entrySet(p.entries)}))),order(OV.complete_raw_node_pairs.map(p=>({path:p.path,sha:p.before_sha,entries:entrySet(p.before_entries)}))));
same("overlay","computed leaf diff",OV.actual_leaf_diff,cur.terms);
same("overlay","inverse operation domain",order(OV.inverse_operations.map(o=>({path:o.path,before:typed(o.before),after:typed(o.after)}))),order(OV.operations.map(o=>({path:o.path,before:typed(o.after),after:typed(o.before)}))));
same("overlay","inverse raw node domain",order(OV.inverse_raw_nodes),order(OV.complete_raw_node_pairs.map(p=>({path:p.path,sha:p.before_sha,entries:p.before_entries}))));
same("overlay","prospective tree",OV.computed_prospective_tree,AT);same("overlay","required ordered history parents",OV.required_ordered_parents,[B,T]);
same("overlay","Root recipe parents",REC.materialization.ordered_parents,[B,T]);
same("overlay","actual state remains null",[OV.actual_commit,OV.actual_tree,P.actual_physical,M.actual_candidate],[null,null,null,null]);
ck("overlay","only research operations",OV.operations.every(o=>o.path.startsWith("research/")));
ck("overlay","no active Lean or executable CI additions",OV.operations.every(o=>!o.path.startsWith("lean/")&&!o.path.startsWith(".github/")&&!o.path.endsWith(".lean")));
ck("overlay","no canonical agent labels",OV.operations.every(o=>!/(^|[\/_.-])agent[-_]?\d+([\/_.-]|$)/i.test(o.path)));
const root=cur.nodes.get(""),nonresearch=root.before_entries.filter(e=>e.path!=="research");
same("overlay","12 unchanged root entries",nonresearch.length,12);for(const e of nonresearch)same("overlay","unchanged root "+e.path,typed(root.after_entries.find(x=>x.path===e.path)),typed(e));
same("overlay","declared native-root equality",OV.native_root_equality,nonresearch.map(e=>({entry:typed(e),path:e.path,unchanged:true})));
const counts={operations:OV.operations.length,additions:OV.operations.filter(o=>o.operation==="ADD").length,modifications:OV.operations.filter(o=>o.operation==="MODIFY").length,deletions:OV.operations.filter(o=>o.operation==="DELETE").length,raw_directory_pairs:OV.complete_raw_node_pairs.length,unchanged_boundaries:OV.unchanged_boundaries.length,new_literal_bodies:OV.operations.filter(o=>o.source_kind==="LITERAL_ORIGINAL").length,exact_existing_reuses:P.required_original_payloads.filter(r=>r.reuse).length,added_physical_bytes:OV.operations.filter(o=>o.operation==="ADD").reduce((s,o)=>s+o.after.bytes,0),modified_before_bytes:OV.operations.filter(o=>o.operation==="MODIFY").reduce((s,o)=>s+o.before.bytes,0),modified_after_bytes:OV.operations.filter(o=>o.operation==="MODIFY").reduce((s,o)=>s+o.after.bytes,0),derived_repository_files:37413+OV.operations.filter(o=>o.operation==="ADD").length};
same("counts","measured finite overlay arithmetic",counts,OV.counts);same("counts","required 315/312/3/0",[counts.operations,counts.additions,counts.modifications,counts.deletions],[315,312,3,0]);same("counts","78 directories/108 boundaries",[counts.raw_directory_pairs,counts.unchanged_boundaries],[78,108]);
same("counts","net physical bytes",counts.added_physical_bytes+counts.modified_after_bytes-counts.modified_before_bytes,30756488);
for(const [k,v]of Object.entries(counts)){same("counts","manifest "+k,M.physical_scope[k],v);same("counts","index "+k,IX.counts[k],v);}
function resolve(rootsha,path,local=null){
 let sha=rootsha;const pieces=path.split("/");let e=null;
 for(let i=0;i<pieces.length;i++){const es=local?.get(sha)??rawCache.get(sha);if(!es)return {error:"missing directory",sha,at:i};e=es.find(e=>e.path===pieces[i]);if(!e)return null;if(i<pieces.length-1){if(e.type!=="tree")return {error:"not directory",sha,at:i};sha=e.sha;}}
 return typed(e);
}
const afterCache=new Map(OV.complete_raw_node_pairs.filter(p=>p.after_sha).map(p=>[p.after_sha,p.after_entries]));
for(const p of C.complete_canonical_path_proofs){let sha=BT;for(let j=0;j<p.chain.length;j++){const q=p.chain[j];same("preimage","path proof root edge "+p.path+" "+j,q.tree,sha);const en=rawCache.get(sha)?.find(e=>e.path===q.path);same("preimage","path proof typed edge "+p.path+" "+j,typed(en),q.entry);if(en?.type==="tree")sha=en.sha;}same("preimage","current path resolution "+p.path,resolve(BT,p.path),p.entry);}
for(const o of OV.operations){same("preimage","current exact absence or tuple "+o.path,resolve(BT,o.path),typed(o.before));same("preimage","prospective exact tuple "+o.path,resolve(AT,o.path,afterCache),typed(o.after));}
const maps=Object.values(R).filter(r=>r.path.endsWith("/ORIGIN_MAP.json")),rows=maps.flatMap(r=>r.doc.rows),required=P.required_original_payloads,byPath=new Map(rows.map(r=>[r.canonical_path,r])),byOrig=new Map(BI.identity_rows.map(r=>[r.git_blob,r]));
same("mapping","map row counts",maps.map(r=>r.doc.rows.length),[251,65]);same("mapping","316 unique canonical paths",byPath.size,316);same("mapping","required body count",required.length,316);same("mapping","316 unique literal body identities",uniq(rows.map(r=>r.identity.git_blob)).length,316);
same("mapping","total original bytes",rows.reduce((s,r)=>s+r.identity.bytes,0),30075460);
same("mapping","required exact path domain",required.map(r=>r.canonical_path).sort(),rows.map(r=>r.canonical_path).sort());
same("mapping","index original descriptors literal",IX.required_original_payloads,required);
for(const row of rows){
 const label=row.canonical_path,req=required.find(r=>r.canonical_path===label),ori=row.materialization_origin,obs=byOrig.get(row.identity.git_blob),o=OV.operations.find(o=>o.path===label);
 ck("mapping","safe canonical route "+label,safePath(label)&&label.startsWith("research/"));
 same("mapping","whole declared identity "+label,req.identity,row.identity);same("mapping","origin tuple "+label,req.original_materialization,ori);same("mapping","mode "+label,req.mode,row.mode);same("mapping","reuse "+label,req.reuse,row.reuse);same("mapping","historical aliases "+label,req.original_history_aliases,row.original_history_aliases);ck("mapping","literal body preservation "+label,row.unchanged_complete_bytes===true);
 same("mapping","origin Git/size/mode "+label,[ori.git_blob,ori.bytes,ori.mode],[row.identity.git_blob,row.identity.bytes,row.mode]);
 if(obs){same("mapping","original whole observation "+label,obs.observed_identity,row.identity);ck("mapping","selected original origin in chronological aliases "+label,obs.aliases.some(a=>a.commit===ori.commit&&a.tree===ori.tree&&a.path===ori.path)||(row.reuse&&C.exact_reuses.some(q=>q.canonical_path===label&&eq(q.identity,row.identity)&&eq(q.materialization_origin,ori))));}
 else ck("mapping","accepted prior exact reuse "+label,row.reuse&&C.exact_reuses.some(q=>q.canonical_path===label&&eq(q.identity,row.identity)));
 if(row.reuse){ck("mapping","reuse is not operation "+label,!o);same("mapping","existing current reuse tuple "+label,resolve(BT,label),{mode:row.mode,type:"blob",sha:row.identity.git_blob,size:row.identity.bytes});}
 else {ck("mapping","one literal ADD "+label,o?.operation==="ADD"&&o.source_kind==="LITERAL_ORIGINAL"&&o.before===null);if(o){same("mapping","operation body "+label,{bytes:o.after.bytes,git_blob:o.after.git_blob,sha256:o.after.sha256},row.identity);same("mapping","operation origin "+label,o.origin,ori);}}
}
same("mapping","306 literal and ten reusable bodies",[rows.filter(r=>!r.reuse).length,rows.filter(r=>r.reuse).length],[306,10]);
const authored=P.records.filter(r=>r.path.startsWith("proposed/"));same("authored","nine complete authored bodies",authored.length,9);
for(const r of authored){const path=r.path.slice(9),o=OV.operations.find(o=>o.path===path);ck("authored","selected authored operation "+path,o?.source_kind==="AUTHORED_NAVIGATION_OR_PRESERVATION_METADATA");if(o)same("authored","operation whole identity "+path,{bytes:o.after.bytes,git_blob:o.after.git_blob,sha256:o.after.sha256},r.identity);const fresh=I.authored[path];ck("authored","fresh literal readback exists "+path,!!fresh);if(fresh){ident(fresh.raw,r.identity,"authored","fresh "+path);same("authored","fresh body equals packet "+path,fresh.raw,r.complete_utf8);}}
function scalarBoundary(s,n){return Number.isSafeInteger(n)&&n>=0&&n<=s.length&&!(n>0&&n<s.length&&s.charCodeAt(n-1)>=0xd800&&s.charCodeAt(n-1)<=0xdbff&&s.charCodeAt(n)>=0xdc00&&s.charCodeAt(n)<=0xdfff);}
function applySpans(s,spans,scope,label){
 let out=s,last=s.length+1;
 for(const [j,q]of spans.slice().sort((a,b)=>b.offset_utf16-a.offset_utf16).entries()){
  ck(scope,label+" scalar/nonoverlap "+j,scalarBoundary(s,q.offset_utf16)&&scalarBoundary(s,q.offset_utf16+q.delete_utf16)&&q.offset_utf16+q.delete_utf16<=last);
  same(scope,label+" exact deleted body "+j,s.slice(q.offset_utf16,q.offset_utf16+q.delete_utf16),q.delete_utf8);
  same(scope,label+" exact UTF16 delete length "+j,q.delete_utf16,q.delete_utf8.length);
  out=out.slice(0,q.offset_utf16)+q.insert_utf8+out.slice(q.offset_utf16+q.delete_utf16);last=q.offset_utf16;
 }
 return out;
}
function pair(p,scope,j){ident(p.before.complete_utf8,p.before.identity,scope,"whole before "+j);ident(p.after.complete_utf8,p.after.identity,scope,"whole after "+j);same(scope,"forward reconstruction "+j,applySpans(p.before.complete_utf8,p.forward_spans,scope,"forward "+j),p.after.complete_utf8);same(scope,"inverse reconstruction "+j,applySpans(p.after.complete_utf8,p.inverse_spans,scope,"inverse "+j),p.before.complete_utf8);}
for(let j=0;j<WC.pairs.length;j++)pair(WC.pairs[j],"source correspondence",j);
same("source correspondence","eight whole pairs/spans",[WC.pairs.length,WC.pairs.reduce((s,p)=>s+p.forward_spans.length,0),WC.pairs.reduce((s,p)=>s+p.inverse_spans.length,0)],[8,8,8]);
for(let j=0;j<NC.pairs.length;j++)pair(NC.pairs[j],"author navigation correction",j);
same("author navigation correction","three whole pairs/spans",[NC.pairs.length,NC.pairs.reduce((s,p)=>s+p.forward_spans.length,0),NC.pairs.reduce((s,p)=>s+p.inverse_spans.length,0)],[3,3,3]);
for(const p of NC.pairs)ck("author navigation correction","current corrected after selected "+p.role,authored.some(r=>eq(r.identity,p.after.identity)));
for(const p of WC.pairs.filter(p=>p.path)){const target=R["proposed/"+p.path];same("source correspondence","selected after "+p.path,p.after.identity,target?.identity);const op=OV.operations.find(o=>o.path===p.path);if(op?.before)same("source correspondence","current preimage "+p.path,p.before.identity,{bytes:op.before.bytes,git_blob:op.before.git_blob,sha256:op.before.sha256});else ck("source correspondence","original immutable before "+p.path,rows.some(r=>eq(r.identity,p.before.identity)));}
const folded="research/automata/actual196-folded-dfa",cp=RI.subject_roots.conditional;
const sumsPair=WC.pairs.find(p=>p.path===folded+"/SHA256SUMS");
function parseSums(s,label){const m=new Map();for(const [i,l]of s.trimEnd().split("\n").entries()){const q=/^([0-9a-f]{64})  (.+)$/.exec(l);ck("checksums",label+" valid row "+i,!!q&&q[2].startsWith("./")&&safePath(q[2].slice(2)));if(q){ck("checksums",label+" unique path "+q[2],!m.has(q[2].slice(2)));m.set(q[2].slice(2),q[1]);}}return m;}
const sb=parseSums(sumsPair.before.complete_utf8,"before"),sa=parseSums(sumsPair.after.complete_utf8,"after");
same("checksums","row counts",[sb.size,sa.size],[1714,1781]);ck("checksums","self excluded",!sa.has("SHA256SUMS"));
for(const [p,h]of sb)if(p!=="README.md")same("checksums","literal previous hash "+p,sa.get(p),h);
same("checksums","updated parent README",sa.get("README.md"),R["proposed/"+folded+"/README.md"].identity.sha256);
const newSums=[...sa].filter(([p])=>!sb.has(p));
same("checksums","exact 67 additions",newSums.length,67);
for(const [p,h]of newSums){const full=folded+"/"+p,o=OV.operations.find(o=>o.path===full);ck("checksums","new selected path "+p,!!o&&o.operation==="ADD");same("checksums","new full-byte SHA "+p,h,o?.after.sha256);}
same("checksums","all folded additions covered",newSums.map(([p])=>folded+"/"+p).sort(),OV.operations.filter(o=>o.operation==="ADD"&&o.path.startsWith(folded+"/")).map(o=>o.path).sort());
function normalizeLink(src,link){const clean=link.split("#")[0];const a=dir(src).split("/").filter(Boolean);for(const part of clean.split("/")){if(!part||part===".")continue;if(part==="..")a.pop();else a.push(part);}return a.join("/");}
same("navigation","58 exact link proofs",NP.complete_link_proofs.length,58);
for(const [j,p]of NP.complete_link_proofs.entries()){
 const src=R["proposed/"+p.source];ck("navigation","link in whole source "+j,!!src&&src.complete_utf8.includes("]("+p.link+")"));same("navigation","normalized link "+j,normalizeLink(p.source,p.link),p.resolved);
 let sha=AT,full="";
 for(const [k,q]of p.chain.entries()){same("navigation","edge tree "+j+"/"+k,q.tree,sha);same("navigation","edge directory "+j+"/"+k,q.directory,full);const es=afterCache.get(sha)??rawCache.get(sha),en=es?.find(e=>e.path===q.entry.path);same("navigation","typed actual/computed edge "+j+"/"+k,typed(en),typed(q.entry));full=join(full,q.entry.path);if(en?.type==="tree")sha=en.sha;}
 same("navigation","complete selected destination "+j,full,p.resolved);const resolved=resolve(AT,p.resolved,afterCache);ck("navigation","real destination "+j,!!resolved&&!resolved.error);
}
const runnable=C.runnable_context.complete_source_rows;
same("runnable","21 literal source/templates",runnable.length,21);
for(const row of runnable){const r=R["original/runnable/"+row.path],o=OV.operations.find(o=>o.path===folded+"/"+row.path);same("runnable","complete source pin "+row.path,r?.identity,row.literal_original_identity);same("runnable","canonical literal operation "+row.path,o?.after.git_blob,r?.identity.git_blob);for(const l of row.selected_path_import_lines)same("runnable","unchanged import/path line "+row.path+":"+l.line,r?.complete_utf8.split("\n")[l.line-1],l.text);}
same("runnable","two inactive Lean templates",runnable.filter(r=>r.path.endsWith(".lean.in")).length,2);
for(const d of C.runnable_context.dependencies){same("runnable","existing canonical dependency "+d.path,resolve(BT,d.path),d.entry);const r=R["current-context/"+d.path];ck("runnable","whole current dependency held "+d.path,!!r);if(r)same("runnable","dependency complete pin "+d.path,[r.identity.git_blob,r.identity.bytes],[d.entry.sha,d.entry.size]);}
for(const q of C.runnable_context.original_to_canonical_sibling_comparisons){const b=nameMap(rawCache.get(q.before_tree)??[]),a=nameMap(rawCache.get(q.after_tree)??[]);ck("runnable","whole sibling trees available "+q.path,b.size>0&&a.size>0);const ds=uniq([...b.keys(),...a.keys()]).filter(k=>!eq(typed(b.get(k)),typed(a.get(k))));same("runnable","only README difference "+q.path,ds,q.differences);for(const r of q.unchanged)same("runnable","preserved sibling code/tree "+q.path+"/"+r.path,[typed(b.get(r.path)),typed(a.get(r.path))],[r.entry,r.entry]);}
same("runnable","15 preserved archive parts",C.runnable_context.archive_parts.length,15);
for(const q of C.runnable_context.archive_parts)same("runnable","unchanged archive tuple "+q.path,resolve(BT,folded+"/"+q.path),q.entry);
same("runnable","unchanged sparse-product tree",resolve(BT,folded+"/sparse-products")?.sha,C.runnable_context.sparse_product_tree.original_and_canonical);
const ms=SC.current_modules;same("historical modules","10 exact current snapshots",ms.length,10);same("historical modules","94 endpoint names",ms.reduce((s,m)=>s+m.public_endpoints.length,0),94);
for(const m of ms){const r=R["original/current-sources/"+m.module+".lean.txt"],mapped=byPath.get(m.canonical_path);same("historical modules","whole source snapshot "+m.module,r?.identity,{bytes:m.source.bytes,git_blob:m.source.blob,sha256:m.source.sha256});same("historical modules","canonical inert preservation "+m.module,mapped?.identity,r?.identity);ck("historical modules","inactive source status "+m.module,m.canonical_path.endsWith(".lean.txt")&&m.canonical_native_acceptance===null&&m.full_source_bytes_unchanged===true);same("historical modules","endpoint count "+m.module,m.public_endpoints.length,m.public_endpoint_count);for(const e of m.public_endpoints){const n=e.split(".").pop();ck("historical modules","literal endpoint declaration "+e,new RegExp("\\b(?:theorem|lemma|def)\\s+"+n+"\\b").test(r.complete_utf8));}same("historical modules","literal imports "+m.module,r.complete_utf8.split("\n").filter(l=>l.startsWith("import ")),m.imports.map(q=>"import "+q.module));}
same("historical modules","embedded pointer count",SC.complete_embedded_Lean_sources.length,55);same("historical modules","source index endpoint count",SC.public_endpoints,94);
for(const row of SC.complete_embedded_Lean_sources){ck("historical embedded context","complete identity selector "+row.identity.git_blob,/^[0-9a-f]{64}$/.test(row.identity.sha256)&&row.identity.bytes>0);for(const loc of row.complete_byte_locations)ck("historical embedded context","literal container preserved "+loc.container+loc.json_pointer,rows.some(r=>r.identity.git_blob===loc.container&&r.canonical_path===loc.canonical_container));}
for(const map of maps){same("boundaries","no new canonical/native/accounting/fit "+map.role,[map.doc.current_accounting_component,map.doc.current_canonical_result,map.doc.current_native_result,map.doc.final_context_fit,map.doc.final_generated_outputs],[null,null,null,null,null]);ck("boundaries","inert preservation "+map.role,map.doc.preservation.active_Lean_additions===0&&map.doc.preservation.registry_edits===0&&map.doc.preservation.encoded_objects_decoded===0);}
same("boundaries","packet runtime and fit null",[P.native,P.final_fit,P.independent_source_review],[null,null,null]);same("boundaries","manifest execution slots null",[M.actual_native,M.authority,M.final_census,M.independent_source_review],[null,null,null,null]);ck("boundaries","recipe fields all genuinely null",Object.values(REC.future_fields).every(v=>v===null));ck("boundaries","Root-only future mutation",REC.root_only_mutation===true&&REC.materialization.control_or_ref_update===null);
same("boundaries","four explicit new original contexts",M.source_accounting.original_contexts.map(c=>c.commit),chain.slice(1));same("boundaries","final context sufficiency unasserted",[M.source_accounting.context_union_with_C38,M.source_accounting.final_fit_under40],[null,null]);
const failed=checks.filter(c=>!c.pass);for(const c of checks)stats[c.scope]=(stats[c.scope]??0)+1;
return {schema:"p196.main26.independent-source-checks.v1",checks,total:checks.length,failed:failed.length,failures:failed,by_scope:stats,measured:counts,identity_qualification:"Whole source/index/metadata and selected inline/fresh authored bodies authenticated. No new read/hash of all 30,075,460 original bytes; original body observations are explicitly reused at exact immutable selectors. No Python, Lean, original Actions, physical tree, commit or ref operation.",native_acceptance:null,actual_materialization:null,final_context_fit:null};
}