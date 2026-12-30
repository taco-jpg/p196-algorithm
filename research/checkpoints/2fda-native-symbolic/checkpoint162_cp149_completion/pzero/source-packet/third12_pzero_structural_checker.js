function checkPzeroPacket(sources,generated,forest,saved,accepted,H) {
 const checks=[],add=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw new Error(name);};
 const nodes=new Map(saved.nodes.map(n=>[n.id,n])),cert=new Map(generated.metadata.map(n=>[n.id,n])),forestById=new Map(forest.nodes.map(n=>[n.id,n]));
 const sourceMap=new Map(sources.map(s=>[s.module,s])),acceptedMap=new Map(accepted.map(r=>[r.module,r]));
 const documents=[];
 for(const s of sources){
  add("source-hash:"+s.module,JSON.stringify(H(s.raw))===JSON.stringify(s.pin));
  add("imports:"+s.module,JSON.stringify([...s.raw.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(s.imports));
  const names=[...s.raw.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>s.namespace+"."+m[1]);
  const prints=[...s.raw.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1].includes(".")?m[1]:s.namespace+"."+m[1]);
  add("public-order:"+s.module,JSON.stringify(names)===JSON.stringify(s.exports));
  add("literal-prints:"+s.module,JSON.stringify(prints)===JSON.stringify(s.exports));
  add("source-hygiene:"+s.module,!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(s.raw));
  add("limits-options:"+s.module,["autoImplicit false","Elab.async false","maxRecDepth 20000","maxHeartbeats 4000000"].every(x=>s.raw.includes("set_option "+x)));
  const imports=s.imports.map(m=>({module:m,kind:sourceMap.has(m)?"NEW_CURRENT_SOURCE":acceptedMap.has(m)?"ACCEPTED443":"ROOT_PASSED081"}));
  documents.push({module:s.module,pin:s.pin,imports,public_headers:[...s.raw.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],header:s.raw.slice(m.index,s.raw.indexOf(":=",m.index)).trimEnd()}))});
 }
 const seen=new Set();let decisions=0,edges=0,terminal=0,nonterminal=0;
 for(const r of generated.metadata){
  const n=nodes.get(r.id),f=forestById.get(r.id),source=generated.chunks[r.chunk];
  add("row-single:"+r.id,!!n&&!seen.has(r.id));seen.add(r.id);
  add("row-word:"+r.id,JSON.stringify(r.word)===JSON.stringify(n.word)&&r.word.length===7&&r.word.every(x=>Number.isInteger(x)&&0<=x&&x<19));
  add("row-whole-text:"+r.id,source.raw.split(r.complete_declaration).length===2&&JSON.stringify(H(r.complete_declaration))===JSON.stringify(r.declaration_pin));
  const actualDecisions=(r.complete_declaration.match(/\bdecide \+kernel\b/g)||[]).length;decisions+=actualDecisions;
  add("row-decision-count:"+r.id,actualDecisions===r.kernel_decisions);
  if(r.terminal){
   terminal++;const w=r.word;
   const known=(w[0]===1&&w[1]===2&&w[2]>=12)||(w[0]===3&&w[1]===8&&w[2]>=16)||(w[0]===3&&w[1]===2)||(w[0]===1&&w[1]===10&&w[2]<8)||(w[0]===1&&w[1]>=11)||(w[0]===3&&w[1]>=13);
   add("known-public-guard:"+r.id,known);
   add("terminal-no-prefix-recomputation:"+r.id,!r.complete_declaration.includes("prefixPredecessors"));
  }else{
   nonterminal++;edges+=r.predecessor_ids.length;
   add("complete-saved-predecessors:"+r.id,JSON.stringify(r.predecessors)===JSON.stringify(n.predecessors)&&JSON.stringify(r.predecessor_ids)===JSON.stringify(n.predecessor_ids));
   add("reflection:"+r.id,r.word[0]!==r.word[6]||r.word[1]!==r.word[5]||r.word[2]!==r.word[4]);
   add("complete-source-table:"+r.id,r.complete_declaration.includes("prefixPredecessors ["+r.word.join(",")+"] = "+JSON.stringify(n.predecessors)));
   add("ordered-links:"+r.id,JSON.stringify(r.links.map(l=>l.id))===JSON.stringify(n.predecessor_ids));
   for(let i=0;i<r.predecessor_ids.length;i++){
    const p=cert.get(r.predecessor_ids[i]),link=r.links[i];
    add("edge-word:"+r.id+":"+i,!!p&&JSON.stringify(p.word)===JSON.stringify(n.predecessors[i]));
    add("edge-earlier:"+r.id+":"+i,p.position<r.position&&p.rank<r.rank);
    if(link.kind==="LOCAL")add("local-edge:"+r.id+":"+i,p.chunk===r.chunk&&link.name===p.name);
    else{
     const group=generated.chunks[p.chunk],j=p.position%32;
     const expected="pzero_chunk"+String(p.chunk).padStart(2,"0")+"_certificate"+".2".repeat(j)+(j<group.row_ids.length-1?".1":"");
     add("bundle-projection:"+r.id+":"+i,link.module===group.module&&source.imports.includes(group.module)&&link.expression===expected&&group.row_ids[j]===p.id);
    }
   }
  }
  add("saved-rank:"+r.id,r.rank===f.rank);
 }
 for(const s of generated.chunks){
  const k=Number(s.module.slice(-2)),rows=generated.metadata.filter(r=>r.chunk===k);
  add("chunk-row-limit:"+k,rows.length===s.row_count&&rows.length<=32);
  const line="theorem pzero_chunk"+String(k).padStart(2,"0")+"_certificate :";
  const start=s.raw.indexOf(line),end=s.raw.indexOf(":=",start),header=s.raw.slice(start,end);
  const words=[...header.matchAll(/PZeroAncestorDead (\[[^\]]+\])/g)].map(m=>JSON.parse(m[1]));
  add("bundle-type-order:"+k,JSON.stringify(words)===JSON.stringify(rows.map(r=>r.word)));
  add("bundle-proof-order:"+k,s.raw.includes("exact ⟨"+rows.map(r=>r.name).join(",")+"⟩"));
 }
 add("total-rows",seen.size===1497);add("total-terminal",terminal===365);add("total-nonterminal",nonterminal===1132);add("total-edges",edges===1664);add("total-decisions",decisions===2629);
 const sourceOrder=new Map(sources.map((s,i)=>[s.module,i]));
 for(const s of sources)for(const m of s.imports)if(sourceOrder.has(m))add("module-earlier:"+s.module+"->"+m,sourceOrder.get(m)<sourceOrder.get(s.module));
 return {summary:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,sources:sources.length,public_endpoints:sources.reduce((a,s)=>a+s.exports.length,0),rows:seen.size,terminal,nonterminal,edges,kernel_decisions:decisions,accepted_provider_native_repeats:0,new_inverse_calls:0,lean_calls:0},checks,documents};
}
