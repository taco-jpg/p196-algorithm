function auditFresh51SourcePacket(docs,index,api,raw,lineage,obligations,H){
"use strict";
function sourceNamespace(text,full){
 const at=text.indexOf(full);if(at<0)throw Error("missing full declaration");
 const stack=[];
 for(const line of text.slice(0,at).split("\n")){
  let m=line.match(/^namespace (\S+)\s*$/);
  if(m){stack.push({kind:"namespace",name:m[1]});continue;}
  m=line.match(/^section(?:\s+(\S+))?\s*$/);
  if(m){stack.push({kind:"section",name:m[1]||""});continue;}
  m=line.match(/^end(?:\s+(\S+))?\s*$/);
  if(m){if(!stack.length)throw Error("unmatched namespace end");const q=stack.pop();if(m[1]&&m[1]!==q.name)throw Error("namespace closing name");}
 }
 return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
}

const checks=[],failures=[],js=JSON.stringify;
function ck(label,actual,expected){
 const pass=js(actual)===js(expected);
 const r={label,pass,actual,expected};checks.push(r);if(!pass)failures.push(r);
}
function yes(label,value){ck(label,!!value,true);}
function sq(s){return s.replace(/\s+/g," ").trim();}
function eqpin(label,t,p){ck(label,H.pin(t),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});}
const byPath=new Map(docs.map(d=>[d.path,d])),byBlob=new Map(docs.map(d=>[d.pin.git_blob,d]));
const sourceIndex=JSON.parse(byPath.get("SOURCE_INDEX.json").text);
const own=new Map(api.own.map(d=>[d.name,d]));
const decl=n=>{if(!own.has(n))throw Error("missing own declaration "+n);return own.get(n);};
const sourceBytes=new Map();
for(const e of index.files){const d=byPath.get(e.path);yes("indexed file exists:"+e.path,d);if(d)eqpin("whole indexed file:"+e.path,d.text,e);}
ck("file count",docs.length,95);
ck("complete API counts",api.counts,{own:519,called:55,new_sources:12,whole_reference_sources:21,prints:271});
ck("own count",api.own.length,519);ck("called count",api.called.length,55);
for(const d of api.own.concat(api.called)){
 const s=byBlob.get(d.source.git_blob);
 yes("whole defining source:"+d.qualified_name,s);
 if(!s)continue;
 eqpin("source binding:"+d.qualified_name,s.text,d.source);
 if(!sourceBytes.has(s.pin.git_blob))sourceBytes.set(s.pin.git_blob,H.utf8(s.text));
 ck("full byte interval:"+d.qualified_name,Array.from(sourceBytes.get(s.pin.git_blob).slice(d.start_byte,d.end_byte)),Array.from(H.utf8(d.full)));
 ck("type separator body:"+d.qualified_name,d.type+d.separator+d.body,d.full);
 eqpin("full declaration:"+d.qualified_name,d.full,d.full_pin);
 eqpin("type declaration:"+d.qualified_name,d.type,d.type_pin);
 eqpin("body declaration:"+d.qualified_name,d.body,d.body_pin);
 const actualNS=sourceNamespace(s.text,d.full);
 ck("qualified name:"+d.qualified_name,d.qualified_name,actualNS+"."+d.name);
 if(d.namespace!==undefined)ck("explicit namespace:"+d.qualified_name,d.namespace,actualNS);
 yes("module exists:"+d.qualified_name,api.source_map.some(m=>m.module===d.module&&m.pin.git_blob===d.source.git_blob));
}
const moduleOrder=sourceIndex.build_order;
let prints=0;
for(const s of sourceIndex.sources){
 const d=byPath.get(s.path),im=[...d.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 const ns=d.text.match(/^namespace (\S+)$/m)?.[1];
 const pr=[...d.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].startsWith("W20ScalarT240.")?m[1]:ns+"."+m[1]);
 eqpin("subject source:"+s.module,d.text,s.pin);
 ck("imports:"+s.module,im,s.imports);
 ck("printed selectors:"+s.module,pr,s.printed_declarations);
 prints+=pr.length;
 ck("native status:"+s.module,s.source_status,"NOT_INVOKED");
 yes("explicit autoImplicit:"+s.module,d.text.includes("set_option autoImplicit false"));
 yes("no source escape:"+s.module,!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\b|^#eval\b/m.test(d.text));
 const names=[...d.text.matchAll(/^(?:private )?(def|theorem|structure|inductive|abbrev) ([A-Za-z0-9_]+)/gm)].map(m=>m[2]);
 ck("complete own declaration inventory:"+s.module,api.own.filter(a=>a.module===s.module).map(a=>a.name),names);
 for(const i of im)if(moduleOrder.includes(i))yes("topological subject import:"+s.module+":"+i,moduleOrder.indexOf(i)<moduleOrder.indexOf(s.module));
}
ck("all print count",prints,271);
function literal(name){const s=decl(name).body.trim();if(!/^[\[\]0-9,\s]+$/.test(s))throw Error("nonliteral "+name);return JSON.parse(s);}
function treeRows(name){
 const text=decl(name).body.trim();let p=0;
 function ws(){while(/\s/.test(text[p]||"")&&p<text.length)p++;}
 function tok(t){ws();if(text.slice(p,p+t.length)!==t)throw Error("tree token "+name+" "+p+" "+t);p+=t.length;}
 function row(){ws();const start=p;tok("[");while(p<text.length&&text[p]!=="]")p++;tok("]");const s=text.slice(start,p);if(!/^[\[\]0-9,\s]+$/.test(s))throw Error("nonliteral tree row");return JSON.parse(s);}
 function rec(){
  ws();if(text.slice(p,p+6)===".empty"){p+=6;return{rows:[],height:0};}
  tok("(");tok(".node");const l=rec(),q=row(),r=rec();tok(")");
  yes("balanced literal tree:"+name+":"+p,Math.abs(l.height-r.height)<=1);
  return{rows:l.rows.concat([q],r.rows),height:1+Math.max(l.height,r.height)};
 }
 const out=rec();ws();if(p!==text.length)throw Error("tree trailing "+name);return out.rows;
}
function cmp(a,b){for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;}
const nodes=new Map(raw.nodes.map(n=>[n.id,n])),edges=new Map(raw.edges.map(e=>[e.id,e]));
const deadIds=raw.root_summaries.filter(r=>r.status==="DEAD_BY45").map(r=>r.root);
const liveIds=raw.root_summaries.filter(r=>r.status!=="DEAD_BY45").map(r=>r.root);
const deadContexts=new Set(raw.root_summaries.filter(r=>r.status==="DEAD_BY45").flatMap(r=>r.context_ids));
ck("lineage contexts",lineage.source_context_table,raw.context_table);
ck("original contexts",lineage.original_context_table,raw.original_context_table);
ck("root summaries",lineage.root_summaries,raw.root_summaries);
ck("dead root ids",lineage.dead_root_ids,deadIds);ck("live root ids",lineage.live_root_ids,liveIds);
ck("stored witnesses exact",lineage.witnesses,raw.witnesses);
ck("stored witness count",raw.witnesses.length,220);
const rowMap=new Map();
for(const layer of lineage.layers){
 const s=layer.phase,ns=raw.nodes.filter(n=>n.phase===s),ds=ns.filter(n=>n.context_ids.some(c=>deadContexts.has(c)));
 const all=ns.map(n=>n.prefix).sort(cmp),dead=ds.map(n=>n.prefix).sort(cmp);
 ck("lineage all_nodes projection:"+s,layer.all_nodes,ns.map(n=>({id:n.id,prefix:n.prefix,context_ids:n.context_ids})));
 ck("lineage dead ids:"+s,layer.dead_node_ids,ds.map(n=>n.id));
 ck("lineage full rows:"+s,layer.all_rows,all);ck("lineage dead rows:"+s,layer.dead_rows,dead);
 rowMap.set(s,{all,dead});
 for(const [kind,rows,name,tree,lemma] of [["all",all,"rows"+s,"tree"+s,"forest_rows"+s],["dead",dead,"deadRows"+s,"deadTree"+s,"forest_deadRows"+s]]){
  ck("literal rows:"+name,literal(name),rows);
  ck("tree in-order:"+tree,treeRows(tree),rows);
  ck("forest membership identity:"+lemma,sq(decl(lemma).full),sq("theorem "+lemma+" : forestMembers (.leaf "+tree+")="+name+" := by rfl"));
  const depth=[10,9,9,9,9,8,8,8,8,7][s-36];
  ck("fixed depth:"+name,[...new Set(rows.map(q=>q.length))],rows.length?[depth]:[]);
  yes("Nat coefficient bound:"+name,rows.every(q=>q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)));
  ck("literal uniqueness:"+name,new Set(rows.map(js)).size,rows.length);
 }
}
ck("full layer counts",lineage.layers.map(l=>l.all_rows.length),[51,46,92,89,176,167,332,261,516,84]);
ck("dead layer counts",lineage.layers.map(l=>l.dead_rows.length),[40,34,68,68,135,124,247,203,401,0]);

const liveRows=liveIds.map(i=>raw.root_summaries.find(r=>r.root===i).prefix);
ck("liveRows36",literal("liveRows36"),liveRows);
ck("deadRootIds literal",literal("deadRootIds"),deadIds);
ck("liveRootIds literal",literal("liveRootIds"),liveIds);
ck("live original55 ids",literal("liveOriginal55Ids"),liveIds.map(i=>raw.root_summaries.find(r=>r.root===i).original_query_index));
ck("live original node ids",literal("liveOriginalNodeIds"),liveIds.map(i=>raw.root_summaries.find(r=>r.root===i).original_node_id));
ck("live original phase27 contexts",literal("livePhase27ContextIds"),liveIds.map(i=>raw.root_summaries.find(r=>r.root===i).original_context_ids));
ck("entry exact partition",rowMap.get(36).all.map(js).sort(),rowMap.get(36).dead.concat(liveRows).map(js).sort());
yes("entry disjoint",rowMap.get(36).dead.every(q=>!new Set(liveRows.map(js)).has(js(q))));
const bySource=new Map();
for(const e of raw.edges){if(!bySource.has(e.source_id))bySource.set(e.source_id,[]);bySource.get(e.source_id).push(e);}
let referencedBits=0,acceptedLinks=0;
ck("partition metadata count",obligations.partitions.length,200);
ck("lineage parts count",lineage.parts.length,200);
for(let pi=0;pi<lineage.parts.length;pi++){
 const p=lineage.parts[pi],o=obligations.partitions[pi],s=p.phase,next=s+1;
 ck("part metadata identity:"+p.name,{phase:o.phase,kind:o.kind,part:o.part,target:o.target,guard:o.guard},{phase:s,kind:p.kind,part:p.name,target:p.target,guard:p.guard});
 ck("part source literal:"+p.name,literal(p.name),p.rows);
 yes("bounded partition:"+p.name,p.rows.length>0&&p.rows.length<=16);
 ck("both finite carry values:"+p.name,p.inlets,[0,1]);
 const target=p.kind==="all"?"tree"+next:"deadTree"+next;
 ck("part destination:"+p.name,p.target,target);
 ck("part full guard:"+p.name,p.guard,"lateOneGuard "+next);
 const expected="theorem "+p.name+"_ok : forestStepClaim "+s+" "+p.name+" (.leaf "+target+") (lateOneGuard "+next+") := by unfold forestStepClaim decide +kernel";
 ck("whole finite implication:"+p.name,sq(decl(p.name+"_ok").full),sq(expected));
 ck("part entry count:"+p.name,o.entries.length,p.rows.length);
 const dstSet=new Set(rowMap.get(next)[p.kind==="all"?"all":"dead"].map(js));
 for(let ri=0;ri<p.rows.length;ri++){
  const q=p.rows[ri],entry=o.entries[ri],n=nodes.get(entry.node_id);
  yes("stored part node:"+p.name+":"+ri,n);
  ck("part row position:"+p.name+":"+ri,entry.row_index,ri);
  ck("stored prefix:"+p.name+":"+ri,[entry.prefix,n.prefix],[q,q]);
  ck("stored phase:"+p.name+":"+ri,n.phase,s);
  ck("stored contexts:"+p.name+":"+ri,entry.context_ids,n.context_ids);
  if(p.kind==="dead")yes("dead root provenance:"+p.name+":"+ri,n.context_ids.some(c=>deadContexts.has(c)));
  const es=bySource.get(n.id)||[];
  ck("both saved bit records:"+p.name+":"+ri,es.map(e=>e.eta),[0,1]);
  ck("exact saved record ids:"+p.name+":"+ri,entry.bit_record_ids,es.map(e=>e.id));
  const targets=[];
  for(const e of es){
   referencedBits++;
   ck("saved edge source:"+p.name+":"+e.id,[e.source_id,e.phase],[n.id,s]);
   if(e.target_id!==null&&e.target_id!==undefined){
    acceptedLinks++;targets.push(e.target_id);
    const targetNode=nodes.get(e.target_id);
    yes("accepted stored target:"+p.name+":"+e.id,targetNode);
    ck("accepted saved predicates:"+p.name+":"+e.id,[e.partial_edge.value,e.target_guard.value],[true,true]);
    ck("accepted destination literal:"+p.name+":"+e.id,[targetNode.phase,targetNode.prefix],[next,e.destination]);
    yes("accepted target forest membership:"+p.name+":"+e.id,dstSet.has(js(targetNode.prefix)));
   }else yes("absent target retains stored rejection:"+p.name+":"+e.id,e.partial_edge.value===false||e.target_guard.value===false);
  }
  ck("exact accepted saved targets:"+p.name+":"+ri,entry.accepted_target_ids,targets);
 }
}
ck("both-bit source obligations",referencedBits,6100);

function appendExpr(names){return names.length===1?names[0]:names[0]+" ++ ("+appendExpr(names.slice(1))+")";}
function appendProof(s,names,target,guard){return names.length===1?names[0]+"_ok":"(append_sources "+s+" "+names[0]+" ("+appendExpr(names.slice(1))+") (.leaf "+target+") ("+guard+") "+names[0]+"_ok "+appendProof(s,names.slice(1),target,guard)+")";}
for(let s=36;s<=44;s++)for(const kind of ["all","dead"]){
 const ps=lineage.parts.filter(p=>p.phase===s&&p.kind===kind),names=ps.map(p=>p.name);
 const rows=kind==="all"?"rows"+s:"deadRows"+s,target=kind==="all"?"tree"+(s+1):"deadTree"+(s+1);
 ck("partition concatenation:"+rows,ps.flatMap(p=>p.rows),rowMap.get(s)[kind==="all"?"all":"dead"]);
 ck("partition names:"+rows,names,names.map((_,i)=>(kind==="all"?"part":"deadPart")+s+"_"+i));
 ck("whole append equality:"+rows,sq(decl("source_"+rows).full),sq("theorem source_"+rows+" : "+rows+"="+appendExpr(names)+" := by rfl"));
 const step=(kind==="all"?"step":"deadStep")+s;
 ck("whole assembled step:"+step,sq(decl(step).full),sq("theorem "+step+" : forestStepClaim "+s+" "+rows+" (.leaf "+target+") (lateOneGuard "+(s+1)+") := by rw [source_"+rows+"] exact "+appendProof(s,names,target,"lateOneGuard "+(s+1))));
}
const unmatched=api.called.find(d=>d.name==="unmatchedRows");
yes("provider rows remain literal",/^[\[\]0-9,\s]+$/.test(unmatched.body.trim()));
ck("all original unmatched seeds",JSON.parse(unmatched.body.trim()),literal("rows36"));
ck("seed alias",sq(api.called.find(d=>d.name==="seedRows").body),"Terminal22Selected16FreshResidual36ProviderPartition.unmatchedRows");
ck("seed definitional equality",sq(decl("seed_rows").full),"theorem seed_rows : seedRows=rows36 := by rfl");
for(const name of ["savedForest","savedDeadForest"]){
 const tree=name==="savedForest"?"tree":"deadTree";
 const want="def "+name+" : Nat → Forest "+Array.from({length:10},(_,i)=>"| "+(36+i)+" => .leaf "+tree+(36+i)).join(" ")+" | _ => .leaf .empty";
 ck("exact forest phase dispatcher:"+name,sq(decl(name).full),sq(want));
}
ck("empty dead endpoint",sq(decl("dead_empty45").full),"theorem dead_empty45 : forestMembers (savedDeadForest 45)=[] := by rfl");
const cert=decl("savedCertificate"),deadSteps=decl("dead_steps");
yes("actual certificate has every source/guard premise",cert.type.includes(": Certificate"));
yes("full certificate covers seed membership",sq(cert.body).includes("seed_cover := by intro q h change q∈forestMembers (.leaf tree36) rw [forest_rows36] simpa only [seed_rows] using h"));
for(let s=36;s<=44;s++){
 yes("full certificate branch:"+s,sq(cert.body).includes("change forestStepClaim "+s+" (forestMembers (.leaf tree"+s+")) (.leaf tree"+(s+1)+") (lateOneGuard "+(s+1)+") rw [forest_rows"+s+"] exact step"+s));
 yes("dead certificate branch:"+s,sq(deadSteps.body).includes("change forestStepClaim "+s+" (forestMembers (.leaf deadTree"+s+")) (.leaf deadTree"+(s+1)+") (lateOneGuard "+(s+1)+") rw [forest_deadRows"+s+"] exact deadStep"+s));
}
const actual=api.own.filter(d=>d.module.endsWith("Actual"));
ck("actual own endpoints",actual.map(d=>d.name),["caps_dead_entry36_excluded","caps_entry36_live","caps_entry36_endpoint45","caps_residual24_live36","caps_residual24_endpoint45","caps_residual24_live36_and_endpoint45"]);
for(const d of actual){
 for(const fragment of ["(width : Nat)","(rows : List (List Nat))","(hc : capsB width rows=true)","(b : Nat)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)"])yes("same actual premise:"+d.name+":"+fragment,sq(d.type).includes(fragment));
 if(d.name.startsWith("caps_residual24")){
  for(const fragment of ["(code : Fin 8)","(hcode : code.val= highCarry (b+22) (rows.getD (b+22) []) 12+ 2*highCarry (b+23) (rows.getD (b+23) []) 12+ 4*highCarry (b+24) (rows.getD (b+24) []) 12)","(hremaining : code.val/2=1)","(hsrc : (rows.getD (b+24) []).take 15 ∈ Terminal22Selected16FreshPhase23Code1Residual.residual24Rows)"])yes("same packed context:"+d.name+":"+fragment,sq(d.type).includes(fragment));
  yes("same witness passed:"+d.name,sq(d.body).includes("code hcode hremaining hsrc"));
 }
}
const body=decl("caps_dead_entry36_excluded").body,depth=[10,9,9,9,9,8,8,8,8,7];
for(let s=36;s<=44;s++){
 const d=depth[s-36],nd=depth[s-35];
 const call="caps_forest_forward_mem width rows hc b hb "+s+" (by decide) "+d+" (by decide) (by omega) (forestMembers (savedDeadForest "+s+")) (savedDeadForest "+(s+1)+") (lateOneGuard "+(s+1)+") at"+s+" hg"+(s+1)+" (dead_steps "+s+" (by decide) (by decide))";
 yes("same-row actual transport:"+s,sq(body).includes(call));
 yes("actual target depth:"+s,sq(body).includes("have at"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+nd+"∈forestMembers (savedDeadForest "+(s+1)+")"));
 yes("same actual full guard:"+s,sq(body).includes("rw [← oneGuard_late_eq "+(s+1)+" (by decide) (by decide)] exact guards "+(s+1)+" (by decide) (by decide)"));
}
yes("actual empty closure",sq(body).includes("simpa only [dead_empty45,List.not_mem_nil] using at45"));
const fullEndpoint=decl("caps_entry36_endpoint45").body;
yes("full certificate actual endpoint",sq(fullEndpoint).includes("caps_certificate_endpoint savedCertificate width rows hc b hb hw15 h27 h36 hentry"));
yes("full endpoint retains all84",sq(fullEndpoint).includes("simpa only [forest_rows45] using endpoint"));
return{schema:"p196-fresh51-independent-source-api-comparison-v1",status:failures.length?"FAIL":"PASS",counts:{checks:checks.length,failures:failures.length,own:api.own.length,called:api.called.length,sources:sourceIndex.sources.length,prints,parts:lineage.parts.length,both_bit_references:referencedBits,accepted_target_references:acceptedLinks},checks,failures,qualification:{source_only:true,compiled:false,mathematical_predicate_replay:false,original_query_replay:false,prior_saved_data_review_reused:"15ea0c797a8f2684d425e6486e5840ade2fd5a6a",unresolved_terminal_rows:84}};
}
