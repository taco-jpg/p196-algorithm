function literalAudit(p){
 const out=[],failed=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 function add(kind,id,checks,detail){out.push({kind,id,checks,...(detail===undefined?{}:{detail})});for(const[k,v]of Object.entries(checks))if(v!==true)failed.push({kind,id,check:k,detail})}
 const own=new Map(p.api.own.map(x=>[x.name,x]));
 const lex=(a,b)=>{for(let j=0;j<Math.min(a.length,b.length);j++)if(a[j]!==b[j])return a[j]-b[j];return a.length-b.length};
 function tree(s){const m=[...s.matchAll(/\.empty|\.node|\d+|[()[\],]/g)];let end=0;
 for(const t of m){if(s.slice(end,t.index).trim())throw Error("nonliteral tree");end=t.index+t[0].length}if(s.slice(end).trim())throw Error("tree trailing");
 const a=m.map(x=>x[0]);let i=0;const take=t=>{if(a[i++]!==t)throw Error("tree token "+t)};
 function row(){take("[");const r=[];if(a[i]!=="]"){r.push(Number(a[i++]));while(a[i]===","){i++;r.push(Number(a[i++]))}}take("]");return r}
 function rec(){if(a[i]===".empty"){i++;return[]}take("(");take(".node");const l=rec(),q=row(),r=rec();take(")");return [...l,q,...r]}
 const rows=rec();if(i!==a.length)throw Error("tree remaining");return rows}
 const rows={},partCounts={},nodes=new Map(p.raw.nodes.map(n=>[n.id,n]));
 const entry=JSON.parse(own.get("entryRows36").body);
 add("literal_entry",36,{input:eq(entry,p.input.roots),ancestry:eq(entry,p.input.root_ancestry.map(x=>x.prefix)),count:entry.length===224});
 for(let s=36;s<=45;s++){
 const t=tree(own.get("tree"+s).body),saved=p.raw.layers.find(x=>x.phase===s).node_ids.map(id=>nodes.get(id).prefix).sort(lex);rows[s]=t;
 add("literal_tree",s,{saved_rows:eq(t,saved),no_duplicates:new Set(t.map(JSON.stringify)).size===t.length,fixed_width:t.every(q=>q.length===p.raw.scope.widths[s-36]),literal_bounds:t.every(q=>q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)),sorted:t.every((q,i)=>i===0||lex(t[i-1],q)<0),
 forest:norm(own.get("forest"+s).full)==="def forest"+s+" : Forest := .leaf tree"+s,
 members:norm(own.get("at"+s).full)==="abbrev at"+s+" : List (List Nat) := forestMembers forest"+s},{rows:t.length});
 if(s===45)continue;
 const parts=p.api.own.filter(x=>x.name.startsWith("partRows"+s+"_")),joined=[];partCounts[s]=parts.length;
 for(let j=0;j<parts.length;j++){const r=parts[j],q=JSON.parse(r.body),suffix=String(j).padStart(3,"0"),sn="partStep"+s+"_"+suffix,step=own.get(sn);joined.push(...q);
 add("finite_part",r.name,{ordinal:r.name==="partRows"+s+"_"+suffix,size:q.length>0&&q.length<=32,saved_slice:eq(q,t.slice(j*32,(j+1)*32)),whole_claim:norm(step.full)==="theorem "+sn+" : forestStepClaim "+s+" "+r.name+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") := by unfold forestStepClaim decide +kernel",same_module:r.source.git_blob===step.source.git_blob},{rows:q.length,saved_row_start:j*32})}
 const rn=parts.map(x=>x.name),pn=parts.map(x=>x.name.replace("partRows","partStep"));
 function expr(j){return j===rn.length-1?rn[j]:rn[j]+" ++ "+(j===rn.length-2?rn[j+1]:"("+expr(j+1)+")")}
 function proof(j){return j===rn.length-1?pn[j]:"(append_sources "+s+" "+rn[j]+" "+(j===rn.length-2?rn[j+1]:"("+expr(j+1)+")")+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") "+pn[j]+" "+proof(j+1)+")"}
 const expected="theorem step"+s+" : forestStepClaim "+s+" at"+s+" forest"+(s+1)+" (lateOneGuard "+(s+1)+") := by change forestStepClaim "+s+" ("+expr(0)+") forest"+(s+1)+" (lateOneGuard "+(s+1)+") exact "+proof(0);
 add("append_proof",s,{partition:eq(joined,t),whole_body:norm(own.get("step"+s).full)===norm(expected),part_count:parts.length===Math.ceil(t.length/32)});
 }
 const finite=p.finite.text;
 add("finite_dispatch","36_to_44",{
 all_forests:eq([...finite.matchAll(/\|\s+(3[6-9]|4[0-5])\s*=>\s*forest(\d+)/g)].map(x=>[+x[1],+x[2]]),Array.from({length:10},(_,j)=>[36+j,36+j])),
 all_steps:eq([...finite.matchAll(/· exact step(\d+)/g)].map(x=>+x[1]),[36,37,38,39,40,41,42,43,44]),
 bounds:own.get("finite_steps").type.includes("(hslo : 36≤s) (hshi : s≤44)"),
 empty_default:finite.includes("| _ => .leaf .empty"),
 terminal_count:norm(own.get("terminal_count").full)==="theorem terminal_count : at45.length=264 := by decide +kernel"});
 add("actual_certificate","complete",{
 entry:norm(own.get("entry_eq_seedRows").full)==="theorem entry_eq_seedRows : entryRows36=seedRows := by rfl",
 instance:norm(own.get("certificate").body)==="forest := finiteForest seed_cover := by intro q hq apply entry_cover36 q simpa only [entry_eq_seedRows] using hq steps := finite_steps",
 invocation:norm(own.get("caps_endpoint45").body)==="by exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry",
 input_type:own.get("caps_endpoint45").type.includes("(hentry : (rows.getD (b+36) []).take 10∈seedRows)"),
 output_type:own.get("caps_endpoint45").type.includes("(rows.getD (b+45) []).take 7∈at45"),
 caps:own.get("caps_endpoint45").type.includes("(hc : capsB width rows=true)"),
 guards:own.get("caps_endpoint45").type.includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])")&&own.get("caps_endpoint45").type.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"),
 width:own.get("caps_endpoint45").type.includes("(hw15 : 15≤width)")});
 const root=new Map(p.rootRecords.map(x=>[x.name,x]));
 const matched=JSON.parse(root.get("matched45").body),remaining=JSON.parse(root.get("remaining45").body);
 add("root_literal_partition","saved_classification_only",{
 matched_exact:eq(matched,p.classification.matched45),remaining_exact:eq(remaining,p.classification.remaining45),
 terminals:eq(rows[45],p.classification.rows264.map(x=>x.row).sort(lex)),
 counts:matched.length===177&&remaining.length===87&&rows[45].length===264,
 own_count:p.rootRecords.length===17,
 prints:[...p.partition.text.matchAll(/^#print axioms /gm)].length+[...p.reduced.text.matchAll(/^#print axioms /gm)].length===15
 });
 add("totals","finite",{parts:Object.values(partCounts).reduce((a,b)=>a+b,0)===136,own:p.api.own.length===320,called:p.api.called.length===69,prints:p.index.files.reduce((n,f)=>n+f.prints.length,0)===152});
 return {records:out,failed,trees:rows,partCounts};
}