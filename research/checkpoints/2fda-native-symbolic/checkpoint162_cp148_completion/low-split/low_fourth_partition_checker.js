function checkLowSplit(input,generated,H,parse) {
 const checks=[], add=(name,ok,details)=>{checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw new Error(name);};
 const seen=new Set(), maps=new Map(), assignment=[], visibility=[], originalByName=new Map(input.rows.map(r=>[r.name,r]));
 const globalPub=new Map();
 for(const s of generated.sources){
  add("source-pin:"+s.module,JSON.stringify(H(s.raw))===JSON.stringify(s.pin));
  const imports=[...s.raw.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  add("imports:"+s.module,JSON.stringify(imports)===JSON.stringify(s.imports));
  const decls=parse(s.raw,s.namespace,H);maps.set(s.module,decls);
  const pub=decls.filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>d.qualified_name);
  const prints=[...s.raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:s.namespace+"."+m[1]);
  add("public-order:"+s.module,JSON.stringify(pub)===JSON.stringify(s.exports));
  add("literal-audit-order:"+s.module,JSON.stringify(prints)===JSON.stringify(s.exports));
  add("source-hygiene:"+s.module,!/\b(sorry|admit|native_decide|unsafe)\b/.test(s.raw));
  add("options:"+s.module,["autoImplicit false","Elab.async false","maxRecDepth 20000","maxHeartbeats 4000000"].every(x=>s.raw.includes("set_option "+x)));
  for(const d of decls)if(d.visibility==="public"&&d.kind==="theorem")globalPub.set(d.name,s.module);
  for(const d of decls.filter(d=>/^dead\d{3}$/.test(d.name))){
   const old=originalByName.get(d.name);
   add("single-assignment:"+d.name,!!old&&!seen.has(d.name));seen.add(d.name);
   const originalHeader=old.header,oldBody=old.text.slice(old.text.indexOf(":="));
   add("whole-row-exact-modulo-visibility:"+d.name,d.text===old.text||d.text==="theorem "+old.text.slice("private theorem ".length));
   add("complete-row-body-exact:"+d.name,d.body===oldBody);
   add("row-type-exact:"+d.name,d.header.replace(/^private /,"")===originalHeader.replace(/^private /,""));
   add("two-original-decisions:"+d.name,(d.text.match(/\bdecide \+kernel\b/g)||[]).length===2);
   const rs=[...d.body.matchAll(/\bexact (dead\d{3})\b/g)].map(m=>m[1]);
   const expected=input.refs.find(r=>r.name===d.name);
   add("ordered-reference-list:"+d.name,JSON.stringify(rs)===JSON.stringify(expected.references));
   assignment.push({name:d.name,module:s.module,original:old.span_identity,current:d.span_identity,body:d.body_identity,old_visibility:"private",new_visibility:d.visibility,word:expected.word,ordered_predecessor_references:rs,start_utf16:d.start_utf16,end_utf16:d.end_utf16});
   if(d.visibility==="public")visibility.push({name:d.name,module:s.module,old_header:originalHeader,new_header:d.header});
  }
 }
 add("374-assigned-once",seen.size===374);
 add("399-ordered-edges",assignment.reduce((a,r)=>a+r.ordered_predecessor_references.length,0)===399);
 add("748-original-kernel-decisions",generated.sources.reduce((a,s)=>a+(s.raw.match(/\bdecide \+kernel\b/g)||[]).length,0)===748);
 const concat=[];
 for(const s of generated.chunks){
  const ds=maps.get(s.module),g=input.groups.find(g=>s.module.endsWith("Chunk"+g.suffix));
  const data=ds.find(d=>d.name===s.data_name),lit=JSON.parse(data.body.slice(2));
  add("chunk-data-order:"+s.module,JSON.stringify(lit)===JSON.stringify(g.words));concat.push(...lit);
  add("bounded-rows:"+s.module,g.rows.length<=32);
  const graph=ds.find(d=>d.name===s.graph_name);
  const uses=[...graph.body.matchAll(/\bexact (dead\d{3})\b/g)].map(m=>m[1]);
  add("chunk-assembly-rows:"+s.module,JSON.stringify(uses)===JSON.stringify(g.rows));
  add("chunk-no-new-decisions:"+s.module,!/\bdecide\b/.test(graph.text));
  const local=new Set(ds.filter(d=>/^dead/.test(d.name)).map(d=>d.name));
  for(const a of assignment.filter(a=>a.module===s.module))for(const n of a.ordered_predecessor_references)if(!local.has(n)){
   const provider=globalPub.get(n);
   add("cross-module-provider:"+a.name+"->"+n,!!provider&&s.imports.includes(provider));
  }
 }
 const final=generated.final,fd=maps.get(final.module),data=fd.find(d=>d.name==="lowFourthRows"),graph=fd.find(d=>d.name==="low_fourth_graph_dead"),root=fd.find(d=>d.name==="low_fourth_ancestor_certificate");
 add("original-complete-data-exact",data.text===input.original_data.text);
 add("chunk-concatenation-exact-original-list",JSON.stringify(concat)===JSON.stringify(JSON.parse(input.original_data.text.split(":=")[1])));
 add("original-graph-header-exact",graph.header===input.original_graph.header);
 add("original-root-header-exact",root.header===input.original_root.header);
 add("original-root-whole-declaration-exact",root.text===input.original_root.text);
 add("final-no-kernel-decisions",!/\bdecide\b/.test(final.raw));
 const use=[...graph.body.matchAll(/\bexact (low_fourth_chunk\d{2}_graph_dead) p h\d{2}/g)].map(m=>m[1]);
 add("final-logical-assembly-12-chunks",JSON.stringify(use)===JSON.stringify(generated.chunks.map(s=>s.graph_name)));
 add("public-root-row-provider",globalPub.get("dead373")===generated.chunks[11].module);
 return {checks,summary:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,original_rows:374,original_ordered_edges:399,original_kernel_decisions:748,chunk_count:12,original_private_rows_exposed:visibility.length,private_rows_retained:374-visibility.length,additional_logical_chunk_theorems:12,final_original_theorem_headers:2,total_current_certificate_public_theorems:generated.sources.reduce((a,s)=>a+s.exports.length,0),native_calls:0,finite_inverse_calls:0},assignment,visibility,source_declarations:[...maps].map(([module,declarations])=>({module,declarations:declarations.map(({text,body,...d})=>d)}))};
}
