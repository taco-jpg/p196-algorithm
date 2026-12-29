
return function buildC38Component(H,I){
 const checks=[],ck=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(new Error(check),{checks});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),tuple=x=>x?{mode:x.mode,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}:null;
 const cat=parts=>{const n=parts.reduce((s,p)=>s+p.length,0),z=new Uint8Array(n);let at=0;for(const p of parts){z.set(p,at);at+=p.length;}return z;};
 function treeHash(entries){
  const names=e=>H.utf8(e.path+(e.type==="tree"?"/":""));
  const sorted=[...entries].sort((a,b)=>{const x=names(a),y=names(b);for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});
  const bytes=cat(sorted.map(e=>cat([H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),Uint8Array.from(e.sha.match(/../g).map(x=>parseInt(x,16)))])));
  return H.sha1(cat([H.utf8("tree "+bytes.length+"\0"),bytes]));
 }
 const O=I.overlay.value,A=I.adoption.value,prior=JSON.parse(I.beforePlan.text);
 ck("adopted Main25",A.status==="ADOPTED_PHYSICAL_SUBJECT_MIGRATION_FINAL_GATES_PENDING"&&A.actual.commit==="4484a6335a61317435be771e4fcc3ce866cb22dc"&&A.actual.tree===O.computed_prospective_tree);
 ck("exact chronological predecessor",A.actual.ordered_parents[0]===prior.candidate.commit&&prior.candidate.tree===O.canonical_base.tree&&A.actual.ordered_parents[1]===I.index.value.original_tip);
 ck("source overlay join",I.index.value.current_selections.overlay.git_blob===I.overlay.identity.git_blob&&A.index.git_blob===I.index.identity.git_blob);
 ck("peer/adoption joins",A.Root_SOURCE.git_blob===I.sourcePeer.identity.git_blob&&A.independent_ACTUAL.git_blob===I.actualPeer.identity.git_blob);
 const nodes=new Map(I.absence.value.complete_raw_nodes.map(n=>[n.sha,n]));
 for(const n of nodes.values())ck("reused original source-cut raw Git "+n.sha,treeHash(n.entries)===n.sha);
 const absenceProofs=[],byteProofs=[];
 function absentAtSource(path){
  let sha=I.absence.value.source_cut.tree,segments=path.split("/"),chain=[];
  for(let j=0;j<segments.length;j++){
   const n=nodes.get(sha);ck("source-cut complete directory "+path+"/"+j,!!n);
   const e=n.entries.find(x=>x.path===segments[j]);chain.push({path:segments.slice(0,j).join("/"),sha});
   if(!e)return{path,entry:null,chain,missing_at:segments.slice(0,j+1).join("/")};
   if(j<segments.length-1)ck("source-cut directory type "+path+"/"+j,e.type==="tree");
   sha=e.sha;
  }
  throw Error("Expected absent baseline path "+path);
 }
 const entries=O.operations.map((op,i)=>{
  const literal=op.scope==="unchanged original literal";let origin=null,hunks=[];
  if(literal){
   ck("299 literal original tuple "+op.path,op.operation==="ADD"&&op.before===null&&op.origin.git_blob===op.after.git_blob&&op.origin.mode===op.after.mode&&op.origin.bytes===op.after.bytes);
   ck("original context allowed "+op.path,I.index.value.required_original_payload_domain.selected_original_contexts.includes(op.origin.commit));
   origin={commit:op.origin.commit,tree:op.origin.tree,path:op.origin.path,identity:tuple(op.after)};
  }else if(op.before){
   ck("single parent README replacement",op.operation==="MODIFY"&&op.path.endsWith("/twelve-eighteen-eighteen-and-one-low-carry-history/README.md"));
   const p=I.correspondence.value.pairs.find(p=>p.path===op.path);
   ck("whole parent README pair exists",!!p&&p.before.identity.git_blob===op.before.git_blob&&p.after.identity.git_blob===op.after.git_blob);
   for(const [side,x]of [["before",p.before],["after",p.after]]){const got=H.pin(x.complete_utf8);ck("whole parent "+side+" identity",["git_blob","bytes","sha256"].every(k=>got[k]===x.identity[k]));}
   hunks=p.forward.spans.map(s=>({offset:s.offset_utf8,old:s.delete_utf8,new:s.insert_utf8}));
   for(const [direction,start,target,spans]of [["forward",p.before.complete_utf8,p.after.complete_utf8,hunks],["inverse",p.after.complete_utf8,p.before.complete_utf8,[...hunks].reverse().map(s=>({offset:s.offset,old:s.new,new:s.old}))]]){
    let current=H.utf8(start);
    for(const h of spans){const old=H.utf8(h.old),next=H.utf8(h.new);ck("parent README "+direction+" preimage",current.slice(h.offset,h.offset+old.length).length===old.length&&old.every((v,j)=>current[h.offset+j]===v));current=cat([current.slice(0,h.offset),next,current.slice(h.offset+old.length)]);}
    const wanted=H.utf8(target);ck("parent README "+direction+" whole",current.length===wanted.length&&current.every((v,j)=>v===wanted[j]));
   }
   origin={commit:O.canonical_base.commit,tree:O.canonical_base.tree,path:op.path,identity:tuple(op.before)};
   byteProofs.push({path:op.path,source_origin:origin,complete_before:p.before,complete_after:p.after,forward_UTF8_hunks:hunks,inverse_UTF8_hunks:[...hunks].reverse().map(h=>({offset:h.offset,old:h.new,new:h.old}))});
  }else ck("two authored additions remain origin-null "+op.path,op.operation==="ADD"&&op.origin.author==="/root/union_lean_inputs"&&op.origin.immutable_source_body.git_blob===op.after.git_blob);
  const e={path:op.path,before:op.before,after:op.after,policy:literal?"historical":"live",immutable:literal,origin,source_to_current:hunks,source_pointer:"/operations/"+i};
  if(op.before)e.origin_qualification="The exact adopted canonical Main24 preimage is selected for this reversible navigation insertion; it is not an inferred original creation commit.";
  ck("complete physical tuple "+op.path,same(tuple(e.before),tuple(op.before))&&same(tuple(e.after),tuple(op.after)));
  const absent=absentAtSource(op.path);absenceProofs.push(absent);ck("baseline absence "+op.path,absent.missing_at==="research/orbit196/nongrowth-windows");
  return e;
 });
 const origins=entries.filter(e=>e.origin),historical=entries.filter(e=>e.immutable),contexts=[...new Set(origins.map(e=>e.origin.commit))].sort(),originalContexts=[...new Set(historical.map(e=>e.origin.commit))].sort();
 ck("302 unique entries",entries.length===302&&new Set(entries.map(e=>e.path)).size===302);
 ck("301 additions one replacement",entries.filter(e=>e.before===null).length===301&&entries.filter(e=>e.before!==null).length===1);
 ck("299 original identities and two authored nulls",historical.length===299&&origins.length===300&&entries.filter(e=>e.origin===null).length===2);
 ck("three exact original context cuts",same(originalContexts,["80546f58621deec98fab3d8785c03007bbf7f4cb","9db00c7f04652e09b69e7f4b4bb01b468cae002f","daf7e978acd3142234f6650160f1d428c6cbeaf5"]));
 ck("four exact component context cuts",contexts.length===4&&contexts.includes(O.canonical_base.commit));
 ck("one reversible transformation",byteProofs.length===1&&byteProofs[0].forward_UTF8_hunks.length===1);
 ck("no implicit original fallback",entries.every(e=>Array.isArray(e.source_to_current)));
 ck("six reuses remain nonoperations",O.exact_existing_reuses.length===6&&O.exact_existing_reuses.every(r=>!entries.some(e=>e.path===r.canonical_path)));
 const component={schema:"p196.complete-union-accounting.component-data.v1",status:"INERT_MAIN25_C38_ADOPTED_PHYSICAL_DATA_PENDING_INDEPENDENT_SOURCE",author:"/root/prior_migration_review",slot:38,canonical_predecessor:O.canonical_base,actual_physical_candidate:A.actual,Root_physical_adoption:I.adoption.identity,components:[{name:"C38-main25-fourteen-descent-and-growing-continuations",source:I.overlay.identity,entries}],source_context:{packet:I.index.value.source,index:I.index.identity,manifest:I.manifest.identity,overlay:I.overlay.identity,independent_SOURCE:I.sourcePeer.identity,independent_ACTUAL:I.actualPeer.identity,Root_adoption:I.adoption.identity},existing_reuses:O.exact_existing_reuses.map(r=>({canonical_path:r.canonical_path,original_path:r.original_path,mode:r.mode,identity:r.identity})),preserved_prior_components:"All existing C1..C30 and C33..C37 part payloads and chronological rows remain literal, with native31/docs32 reserved unchanged.",preserved_reserved_slots:{native31:null,documentation32:null},qualification:{originals:"All299 selected original bodies retain their complete exact identities, three source commit/tree cuts, paths, modes and historical immutability. Six existing canonical reuse bodies generate no duplicate operations.",current_navigation:"Two authored new bodies keep origin:null. The one parent README modification selects its actual Main24 preimage and exact whole UTF8 forward/inverse insertion.",mathematical_status:"The archived21 pairs/229 endpoints and unchanged original registry261 remain their original historical execution scope. This appendix adds no active Lean/registry result, native credit or mathematical promotion.",scope:"Only adopted Main25 is selected. Main26 and all later publications are excluded. Actual final candidate, native31/docs32/generator rows, full context and output fit, INPUT, authority and runtime remain unbound."},actual_accounting:null,actual_native:null,actual_final_candidate:null,actual_INPUT:null,actual_authority:null,actual_runtime:null};
 return{component,contexts,originalContexts,byteProofs,absenceProofs,checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),counts:{entries:302,additions:301,replacements:1,deletions:0,originals:299,origins:300,authored_null_origins:2,source_contexts:4,original_contexts:3,transformed_origins:1,UTF8_hunks:1,implicit_fallbacks:0,existing_reuses:6}};
};