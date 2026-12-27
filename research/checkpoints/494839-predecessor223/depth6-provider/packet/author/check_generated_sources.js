function checkDepth6GeneratedSources(p,H) {
 "use strict";
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=(label,value)=>{if(!value)throw Error(label);checks.push({label,pass:true});};
 const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const fs=p.files,own=p.own.records,byPath=new Map(fs.map(f=>[f.path,f]));
 const mods=new Map(fs.map(f=>[f.module,f])),refs=new Map(p.references.map(f=>[f.pin.git_blob,f]));
 const defs=new Map(),names=new Map();
 c("48_sources",fs.length===48);c("1116_declarations",own.length===1116);
 for(const f of fs){
  c("file_pin:"+f.module,same(H.pin(f.text),f.pin));
  c("options:"+f.module,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 100000"].every(x=>f.text.includes(x)));
  c("no_source_axiom:"+f.module,!/\b(?:axiom|sorry|admit|native_decide)\b/.test(f.text));
  for(const m of f.text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm))
   c("import:"+f.module+":"+m[1],mods.has(m[1])||p.references.some(r=>r.module===m[1]));
 }
 function apiCheck(d,f,label){
  c(label+":file",!!f&&same(f.pin,d.source));
  const at=f.text.indexOf(d.full),sp=d.span||{start_byte:d.start_byte,end_byte:d.end_byte};
  c(label+":span",at>=0&&H.utf8(f.text.slice(0,at)).length===sp.start_byte&&sp.end_byte-sp.start_byte===H.utf8(d.full).length);
  c(label+":split",d.type+d.separator+d.body===d.full);
  c(label+":pins",same(H.pin(d.full),d.full_pin)&&same(H.pin(d.type),d.type_pin)&&same(H.pin(d.body),d.body_pin));
 }
 for(const d of own){apiCheck(d,byPath.get(d.source_file),"own:"+d.qualified_name);names.set(d.name,d);
  if(d.kind==="def"){c("unique_def:"+d.name,!defs.has(d.name));defs.set(d.name,d);}}
 for(const d of p.contracts.records)apiCheck(d,refs.get(d.source.git_blob),"called:"+d.qualified_name);
 let prints=0;
 for(const f of fs)for(const m of f.text.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm)){
  c("print:"+f.module+":"+m[1],own.filter(d=>d.source_file===f.path&&d.name===m[1]&&d.visibility==="public").length===1);prints++;}
 c("304_prints",prints===304);
 const visiting=new Set(),done=new Set(),order=[];
 function visit(m){if(done.has(m))return;if(visiting.has(m))throw Error("IMPORT_CYCLE:"+m);
  visiting.add(m);for(const q of mods.get(m).text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm))if(mods.has(q[1]))visit(q[1]);
  visiting.delete(m);done.add(m);order.push(m);}
 fs.forEach(f=>visit(f.module));c("acyclic48",order.length===48);
 const cache=new Map(),active=new Set();
 function tokens(text){const out=[];let i=0;while(i<text.length){
  const ws=/^\s+/.exec(text.slice(i));if(ws){i+=ws[0].length;continue;}
  const m=/^(?:\.(?:empty|node|leaf|join)|\+\+|[()[\],]|[A-Za-z_][A-Za-z0-9_]*|\d+)/.exec(text.slice(i));
  if(!m)throw Error("TOKEN:"+text.slice(i,i+60));out.push(m[0]);i+=m[0].length;}return out;}
 function term(name){
  if(cache.has(name))return cache.get(name);if(active.has(name))throw Error("CYCLE:"+name);
  const d=defs.get(name);if(!d)throw Error("NAME:"+name);active.add(name);
  const ts=tokens(d.body);let pos=0;
  function expect(t){if(ts[pos++]!==t)throw Error("EXPECT:"+name+":"+t);}
  function row(){expect("[");const q=[];if(ts[pos]!=="]"){for(;;){const n=ts[pos++];if(!/^\d+$/.test(n))throw Error("NAT");q.push(Number(n));if(ts[pos]!==",")break;pos++;}}expect("]");return q;}
  function ex(){
   if(ts[pos]==="("){pos++;const a=ex();if(ts[pos]==="++"){pos++;const b=ex();expect(")");return{kind:"list",rows:[...a.rows,...b.rows]};}expect(")");return a;}
   const t=ts[pos++];
   if(t===".empty")return{kind:"tree",rows:[],nodes:0};
   if(t===".node"){const l=ex(),q=row(),r=ex();if(l.kind!=="tree"||r.kind!=="tree")throw Error("TREE");return{kind:"tree",rows:[...l.rows,q,...r.rows],nodes:1+l.nodes+r.nodes};}
   if(t===".leaf"){const a=ex();if(a.kind!=="tree")throw Error("LEAF");return{kind:"forest",rows:a.rows};}
   if(t===".join"){const a=ex(),b=ex();if(a.kind!=="forest"||b.kind!=="forest")throw Error("JOIN");return{kind:"forest",rows:[...a.rows,...b.rows]};}
   if(t==="forestMembers"){const a=ex();if(a.kind!=="forest")throw Error("MEMBERS");return{kind:"list",rows:a.rows};}
   if(t==="["){const rows=[];if(ts[pos]!=="]"){for(;;){const a=term(ts[pos++]);if(a.kind!=="row")throw Error("ROW_REF");rows.push(a.row);if(ts[pos]!==",")break;pos++;}}expect("]");return{kind:"list",rows};}
   if(/^[A-Za-z_]/.test(t))return term(t);throw Error("EXPR:"+name+":"+t);
  }
  const v=/^private def sourceRow\d+ : List Nat/.test(d.type)?{kind:"row",row:JSON.parse(d.body.trim())}:ex();
  if(v.kind!=="row"&&pos!==ts.length)throw Error("TRAIL:"+name);
  active.delete(name);cache.set(name,v);return v;
 }
 const b=p.bindings,r=p.result,i=p.input,dead=b.initial.dead_root_ids,live=b.initial.surviving_root_ids;
 c("source_order",eq(term("srcs53").rows,i.roots.map(x=>x.prefix)));
 c("dead80",dead.length===80&&eq(term("dead53").rows,dead.map(id=>i.roots[id].prefix)));
 c("live53",live.length===53&&eq(term("surviving53").rows,live.map(id=>i.roots[id].prefix)));
 c("partition133",new Set([...dead,...live]).size===133);
 const parts=new Map();
 for(const q of b.physical_literal_bindings){
  if(!parts.has(q.part))parts.set(q.part,[]);parts.get(q.part).push(q);
  c("saved_node:"+q.phase+":"+q.prefix.join(","),q.node_ids.every(id=>r.nodes[id].phase===q.phase&&eq(r.nodes[id].prefix,q.prefix))&&
   eq([...new Set(q.node_ids.flatMap(id=>r.nodes[id].root_ids))].sort((a,b)=>a-b),q.root_ids)&&q.dead===q.root_ids.some(id=>dead.includes(id)));
 }
 for(const [name,rows]of parts){c("literal_part:"+name,eq(term(name).rows,rows.map(x=>x.prefix)));
  const t=term(name+"Tree");c("bounded_tree:"+name,t.kind==="tree"&&t.nodes===rows.length&&t.nodes<=16);}
 for(let s=57;s<=73;s++){
  const qs=b.physical_literal_bindings.filter(x=>x.phase===s);
  const ds=qs.filter(x=>x.dead).map(x=>x.prefix),es=qs.filter(x=>!x.dead).map(x=>x.prefix);
  c("dead_at:"+s,eq(term("deadAt"+s).rows,ds));
  c("full_at:"+s,eq(term("fullAt"+s).rows,[...ds,...es]));
  c("saved_layer:"+s,eq(term("fullAt"+s).rows.map(q=>q.join(",")).sort(),r.nodes.filter(n=>n.phase===s).map(n=>n.prefix.join(",")).sort()));
 }
 c("dead73_empty",term("deadAt73").rows.length===0);
 c("full73_singleton",eq(term("fullAt73").rows,[[11]]));
 let windows=0,steps=0;
 for(const d of own){
  if(/^(?:dead|live)SourcePart\d+Window$/.test(d.name)){
   const m=d.type.match(/windowClaim6 ((?:dead|live)SourcePart\d+) ((?:dead|full)Forest57)/);
   c("window:"+d.name,!!m&&term(m[1]).rows.length<=2&&d.body.trim()==="by\n  unfold windowClaim6\n  decide +kernel");windows++;
  }
  if(/^(?:dead|extra)StepPart\d+_\d+$/.test(d.name)){
   const q=b.step_parts.find(x=>x.theorem===d.name);
   c("step:"+d.name,!!q&&d.type.includes("forestStepClaim "+q.phase+" "+q.source_part+" "+q.destination)&&
    d.type.includes("(LatePrefixTransport.headGuard "+(q.phase+1)+")")&&d.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");steps++;
  }
 }
 c("all_windows",windows===b.initial.parts.dead.length+b.initial.parts.live.length);
 c("all_steps",steps===b.step_parts.length);
 for(const tag of["dead","full"]){
  const pairs=[...defs.get(tag+"Forests").full.matchAll(/\| (\d+) => (dead|full)Forest(\d+)/g)];
  c("dispatch:"+tag,pairs.length===17&&pairs.every((m,j)=>Number(m[1])===57+j&&m[2]===tag&&Number(m[3])===57+j));
  const q=defs.get(tag+"Certificate");
  c("certificate:"+tag,q.type.includes("Certificate6 "+(tag==="dead"?"dead53":"srcs53"))&&q.body.includes("forests := "+tag+"Forests")&&
   q.body.includes("firstWindow := "+(tag==="dead"?"windowDead":"windowFull"))&&q.body.includes("nextSteps := "+tag+"NextSteps"));
 }
 for(const name of["caps_dead53_excluded","caps_surviving53_cover","caps_full_endpoint73","caps_full_endpoint73_eq",
  "caps_source6_surviving53_cover","caps_seven_surviving53_cover","caps_retained_endpoint73","caps_retained_surviving53_cover"]){
  const d=names.get(name);
  c("same_actual:"+name,!!d&&d.type.includes("(hc : capsB width rows = true)")&&
   d.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)")&&d.type.includes("(hw6 : 6 ≤ width)")&&d.type.includes("(hentry : (rows.getD (b+53) [])"));
 }
 c("canonical_supplier",fs.find(f=>f.module.endsWith("Depth6Canonical")).text.includes("import P196.W20ScalarT240.Terminal22Selected16Remaining7Depth6ActualSource"));
 return {schema:"p196-depth6-generated-source-static-comparison-v1",status:"PASS",checks,
  source_modules:fs.length,own_declarations:own.length,retained_contracts:p.contracts.records.length,
  prints,window_parts:windows,step_parts:steps,dependency_order:order,original_result:p.result_pin,
  scope:"Exact source/API/literal/assembly comparison only. No transition, guard, original query, or Lean evaluation.",
  query_calls:0,physical_evaluations:0,guard_evaluations:0,native_calls:0};
}
