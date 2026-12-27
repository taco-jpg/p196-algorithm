function checkFresh43(H,o,oi,l,c,i,os,ns,iv,fs){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,p)=>checks.push({name,pass:!!p});
const m=l.records.filter(r=>!r.covered);
ck("completed retained inputs",o.status==="COMPLETE"&&l.status==="COMPLETE"&&l.row_pairs===19152);
ck("root/context bounds",m.length===43&&i.roots.length===43&&i.context_table.length===102);
let k=0;
m.forEach((r,n)=>{const t=i.roots[n],q=r.query_identity;
ck("root"+n,t.id===n&&t.query_index===r.query_index&&eq(t.prefix,r.row)&&eq(t.source_binding,q));
ck("incidences"+n,t.context_ids.length===q.source_context_identities.length);
q.source_context_identities.forEach((z,j)=>{ck("context"+k,t.context_ids[j]===k&&eq(i.context_table[k],{id:k,root:n,source_lookup_query_index:r.query_index,original_terminal45_node_id:q.original_terminal45_node_id,source_phase36_root_id:z.root_id,original55_query_index:z.original55_query_index,original575116_node_id:z.original575116_node_id,original_phase27_context_ids:z.original_phase27_context_ids,source_result:"c4177747fc09f2a15927a9da0b888ae3ff92c35d"}));k++;});});
ck("all contexts",k===102);
for(const f of ["left_rows","terminal_domains","pair53_domain","source_pins"])ck("unchanged "+f,eq(i[f],oi[f]));
const st=fs.indexOf("def unmatched45 : List (List Nat) := "),en=fs.indexOf("\n\ntheorem saved_counts",st);
ck("Lean43 literals",eq(JSON.parse(fs.slice(st,en).split(":=")[1].trim()),i.roots.map(r=>r.prefix)));
ck("all cache records",c.records.length===3912&&o.edges.length===3912);
const keys=new Set();
o.edges.forEach((e,n)=>{const p=o.nodes[e.source_id],r=c.records[n],key=e.phase+"|"+p.prefix.join(",")+"|"+e.eta;
ck("saved record"+n,p.id===e.source_id&&p.phase===e.phase&&!keys.has(key)&&eq(r,{key,phase:e.phase,prefix:p.prefix,eta:e.eta,raw:e.raw,destination:e.destination,partial_edge:e.partial_edge,target_guard:e.target_guard,original_edge_id:e.id,original_source_id:e.source_id}));keys.add(key);});
const block=s=>s.slice(s.indexOf("  const div = "),s.indexOf("  const depth=s=>"));
ck("literal unchanged mathematics",block(os)===block(ns)&&block(os)===iv.unchanged_physical_block.text);
ck("math identity",eq(H.pin(block(os)),iv.unchanged_physical_block.pin));
let restored=ns;
for(const e of iv.suffix_edits.slice().reverse()){ck("unique inverse"+checks.length,restored.split(e.after).length===2);restored=restored.replace(e.after,e.before);}
ck("prefix inverse",restored.startsWith(iv.prefix.after));
restored=iv.prefix.before+restored.slice(iv.prefix.after.length);
ck("exact full original source",restored===os);
ck("binary node bound",i.limits.max_nodes===43*(2**9-1));
ck("binary bit bound",i.limits.max_bit_obligations===2*43*(2**8-1));
ck("witness bound",i.limits.max_context_witnesses===102*2**8);
ck("saved branch bypasses evaluation",ns.includes('if(old){\n            raw=old.raw;dst=old.destination;physical=old.partial_edge;guard=old.target_guard;'));
ck("entered/completed accounting",ns.includes("enteredNew===completedNew && completedNew+reused===edges.length"));
ck("all contexts carried",ns.includes("for(const c of carried)")&&ns.includes("physical.value&&guard.value?before:[]"));
ck("no old code inference",!ns.includes("Code1 is provenance only")&&!ns.includes("code:input.context_table"));
return{schema:"p196-fresh43-author-static-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,failures:checks.filter(x=>!x.pass),query_calls:0,physical_guard_calls:0,native_calls:0};}
