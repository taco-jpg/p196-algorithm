return function buildMain27Accounting(H,I){
 const checks=[],need=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(new Error(check),{checks});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),tuple=x=>x?{mode:x.mode,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}:null;
 const triple=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const cat=a=>{const z=new Uint8Array(a.reduce((n,x)=>n+x.length,0));let at=0;for(const x of a){z.set(x,at);at+=x.length;}return z;};
 const body=(label,r)=>{need(label+" whole identity",triple(H.pin(r.raw),r.identity));return JSON.parse(r.raw);};
 const O=body("Main27 overlay",I.overlay),D=body("Main27 origin domain",I.originDomain),R=body("Main27 routing",I.routing),W=body("Main27 correspondence",I.correspondence);
 need("exact fixed base",D.actual_base.commit==="165cb7644f71f44442ee4ee873865cae72bef1c1"&&D.actual_base.tree==="deaf2d756d29a5ac2cc872097273618b3742bdcb");
 need("exact fixed prospective tree",D.proposed_tree===O.computed_tree&&O.computed_tree==="62b07767baad42ccee2debd334994fafa21cbf7c");
 need("complete domain matches overlay",D.complete_operations.length===O.operations.length&&D.complete_operations.every((r,i)=>r.path===O.operations[i].path&&eq(tuple(r.before),tuple(O.operations[i].before))&&eq(tuple(r.after),tuple(O.operations[i].after))));
 const proofSummary=[],paths=new Set();
 function proof(p){
  need("pair before whole "+p.path,triple(H.pin(p.before.complete_utf8),p.before.identity));
  need("pair after whole "+p.path,triple(H.pin(p.after.complete_utf8),p.after.identity));
  let b=H.utf8(p.before.complete_utf8);
  for(const [i,s]of p.forward.entries()){
   const old=H.utf8(s.removed),ins=H.utf8(s.inserted);
   need("sequential source before "+p.path+"/"+i,triple(H.identity(b),s.before_identity)&&old.length===s.removed_bytes&&ins.length===s.inserted_bytes);
   need("sequential source preimage "+p.path+"/"+i,s.offset_utf8>=0&&s.offset_utf8+old.length<=b.length&&old.every((v,j)=>b[s.offset_utf8+j]===v));
   b=cat([b.slice(0,s.offset_utf8),ins,b.slice(s.offset_utf8+old.length)]);
   need("sequential source after "+p.path+"/"+i,triple(H.identity(b),s.after_identity));
  }
  need("sequential complete forward "+p.path,triple(H.identity(b),p.after.identity));
  for(const [i,s]of p.inverse.entries()){
   const old=H.utf8(s.removed);
   need("sequential inverse preimage "+p.path+"/"+i,triple(H.identity(b),s.before_identity)&&old.every((v,j)=>b[s.offset_utf8+j]===v));
   b=cat([b.slice(0,s.offset_utf8),H.utf8(s.inserted),b.slice(s.offset_utf8+old.length)]);
   need("sequential inverse identity "+p.path+"/"+i,triple(H.identity(b),s.after_identity));
  }
  need("sequential complete inverse "+p.path,triple(H.identity(b),p.before.identity));
  const hs=p.forward.map(s=>({offset:s.offset_utf8,old:s.removed,new:s.inserted})).sort((a,b)=>a.offset-b.offset);
  const original=H.utf8(p.before.complete_utf8),current=H.utf8(p.after.complete_utf8);let cursor=0,pieces=[];
  for(const [i,h]of hs.entries()){const old=H.utf8(h.old);need("worker original-coordinate monotone hunk "+p.path+"/"+i,h.offset>=cursor&&old.every((v,j)=>original[h.offset+j]===v)&&h.old!==h.new);pieces.push(original.slice(cursor,h.offset),H.utf8(h.new));cursor=h.offset+old.length;}
  pieces.push(original.slice(cursor));need("worker forward exact "+p.path,triple(H.identity(cat(pieces)),p.after.identity));
  let afterCursor=0,delta=0,previousEnd=0;pieces=[];
  for(const [i,h]of hs.entries()){const old=H.utf8(h.old),ins=H.utf8(h.new),at=h.offset+delta;need("worker restore original-coordinate hunk "+p.path+"/"+i,h.offset>=previousEnd&&at>=afterCursor&&ins.every((v,j)=>current[at+j]===v));pieces.push(current.slice(afterCursor,at),old);afterCursor=at+ins.length;delta+=ins.length-old.length;previousEnd=h.offset+old.length;}
  pieces.push(current.slice(afterCursor));need("worker restored exact "+p.path,triple(H.identity(cat(pieces)),p.before.identity));
  proofSummary.push({path:p.path,source_pair_index:W.pairs.indexOf(p),before:p.before.identity,after:p.after.identity,source_sequential_spans:p.forward.length,worker_original_coordinate_hunks:hs,full_forward_inverse:true});
  return hs;
 }
 const checkedPairs=new Map(W.pairs.map(p=>[p.path,{pair:p,hunks:proof(p)}]));
 const entries=O.operations.map((op,i)=>{
  need("unique canonical path "+i,!paths.has(op.path));paths.add(op.path);
  need("supported current operation "+i,["ADD","MODIFY"].includes(op.operation)&&["100644","100755"].includes(op.after.mode)&&op.after.type==="blob");
  let origin=null,hunks=[];
  const pair=checkedPairs.get(op.path);
  if(op.literal_original){
   need("literal original has exact selector "+i,op.origin&&op.origin.git_blob===op.after.git_blob&&op.origin.bytes===op.after.bytes&&op.origin.mode===op.after.mode);
   const r=R.rows.find(r=>r.canonical_path===op.path&&r.identity.git_blob===op.after.git_blob);
   need("whole selected routing tuple "+i,!!r&&triple(r.identity,op.after)&&r.materialization_origin.commit===op.origin.commit&&r.materialization_origin.tree===op.origin.tree&&r.materialization_origin.path===op.origin.path);
   origin={commit:op.origin.commit,tree:op.origin.tree,path:op.origin.path,identity:tuple(op.after)};
   if(op.before)need("literal current replacement retains full chronological pair "+i,!!pair&&triple(pair.pair.before.identity,op.before)&&triple(pair.pair.after.identity,op.after));
  }else if(pair){
   need("authored current body is exact pair "+i,triple(pair.pair.after.identity,op.after));
   hunks=pair.hunks;
   if(op.before){
    need("canonical replacement exact preimage "+i,triple(pair.pair.before.identity,op.before));
    origin={commit:D.actual_base.commit,tree:D.actual_base.tree,path:op.path,identity:tuple(op.before)};
   }else{
    const matching=R.rows.filter(r=>r.identity.git_blob===pair.pair.before.identity.git_blob&&r.materialization_origin);
    need("one exact retained original README owner "+i,matching.length===1&&op.path.endsWith("/precedence-refinement/README.md"));
    const r=matching[0],s=r.materialization_origin;need("original README tuple "+i,triple(r.identity,pair.pair.before.identity)&&r.mode===op.after.mode);
    origin={commit:s.commit,tree:s.tree,path:s.path,identity:{mode:r.mode,...r.identity}};
   }
  }else need("authored origin-null metadata addition "+i,op.origin===null&&op.before===null&&op.operation==="ADD");
  const e={path:op.path,before:tuple(op.before),after:tuple(op.after),policy:op.literal_original?"historical":"live",immutable:op.literal_original,origin,source_to_current:hunks,source_pointer:"/operations/"+i};
  need("exact typed chronological entry "+i,eq(e.before,tuple(op.before))&&eq(e.after,tuple(op.after)));
  need("explicit source inverse domain "+i,Array.isArray(e.source_to_current));
  return e;
 });
 const counts={entries:entries.length,additions:entries.filter(e=>e.before===null).length,replacements:entries.filter(e=>e.before!==null).length,literal_originals:entries.filter(e=>e.immutable).length,literal_replacements:entries.filter(e=>e.immutable&&e.before).length,transformed_origins:entries.filter(e=>e.source_to_current.length).length,canonical_preimage_origins:entries.filter(e=>e.source_to_current.length&&e.before).length,authored_null_origins:entries.filter(e=>e.origin===null).length,worker_source_hunks:entries.reduce((n,e)=>n+e.source_to_current.length,0),new_implicit_fallbacks:0};
 need("373 exact logical rows",eq(counts,{entries:373,additions:368,replacements:5,literal_originals:365,literal_replacements:2,transformed_origins:4,canonical_preimage_origins:3,authored_null_origins:4,worker_source_hunks:7,new_implicit_fallbacks:0}));
 const originalContexts=[...new Set(entries.filter(e=>e.origin&&e.origin.commit!==D.actual_base.commit).map(e=>e.origin.commit))].sort();
 need("four fixed selected original domains",eq(originalContexts,D.source_contexts.map(c=>c.commit).sort()));
 const actual=I.actual??null;
 if(actual)need("genuine physical joins supplied",actual.commit&&actual.tree===O.computed_tree&&eq(actual.ordered_parents,D.ordered_parents));
 const component={schema:"p196.complete-union-accounting.component-data.v1",status:actual?"INERT_ACCEPTED_MAIN27_PHYSICAL_ACCOUNTING_APPEND":"INERT_FIXED_MAIN27_SOURCE_ROWS_PHYSICAL_BINDING_PENDING",author:"/root/union_lean_inputs",slot:41,canonical_predecessor:D.actual_base,expected_tree:O.computed_tree,expected_ordered_parents:D.ordered_parents,actual_physical_candidate:actual,components:[{name:"C41-main27-whole-word-incoming-profiles-and-precedence-refinement",source:I.overlay.identity,entries}],source_context:{SOURCE:I.source.identity,index:I.index.identity,overlay:I.overlay.identity,complete_operation_domain:I.originDomain.identity,whole_correspondence:I.correspondence.identity,complete_routing:I.routing.identity,independent_SOURCE:I.sourcePeer?.identity??null,independent_ACTUAL:I.actualPeer?.identity??null},counts,original_origin_contexts:originalContexts,qualification:{preservation:"All365 literal original rows retain exact original selectors. The two changed runnable scripts remain literal originals at the selected later source cut and preserve their complete chronological before/after pairs. Four derived navigation/checksum rows carry explicit source transforms; four newly authored metadata bodies remain origin:null.",coordinate_system:"Source sequential spans are preserved in the required correspondence. Selected worker hunks are sorted, nonoverlapping original UTF8 byte coordinates, verified with both the unchanged forward and restore interfaces. The checksum's three length-preserving replacements and final append commute into this exact order.",execution_domain:"All373 entries explicitly define source_to_current; no new implicit fallback tuple is added. The four original publication contexts remain provenance unless independently selected by a real fetch predicate.",native:"No active Lean, registry, runtime or verification credit is introduced."},final_candidate:null,final_counts:null,native31:null,documentation32:null,actual_INPUT:null,actual_authority:null,actual_runtime:null};
 return{component,proofSummary,counts,checks,check_count:checks.length,all_pass:checks.every(c=>c.pass)};
};