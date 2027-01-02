function inspectH10MemoryRepair(i,H) {
 const checks=[],add=(topic,label,ok,detail=null)=>{checks.push({topic,label,pass:!!ok,...(detail===null?{}:{detail})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function strip(s){let out="",depth=0,line=false,str=false;for(let k=0;k<s.length;k++){const c=s[k],n=s[k+1];if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;continue;}if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";k++;}else if(c==="-"&&n==="/"){depth--;out+="  ";k++;}else out+=c==="\n"?"\n":" ";continue;}if(str){out+=c;if(c==="\\"){out+=s[++k]||"";}else if(c==='"')str=false;continue;}if(c==="/"&&n==="-"){depth=1;out+="  ";k++;}else if(c==="-"&&n==="-"){line=true;out+="  ";k++;}else{out+=c;if(c==='"')str=true;}}return out;}
 function inventory(s){const clean=strip(s),rx=/^(private\s+)?(theorem|def|abbrev|opaque|instance)\s+([A-Za-z0-9_'.]+)/gm;const rows=[...clean.matchAll(rx)].map(m=>({name:m[3],kind:m[2],private:!!m[1],start:m.index}));rows.forEach((r,j)=>{const end=j+1<rows.length?rows[j+1].start:clean.search(/^end\b/m);const raw=clean.slice(r.start,end<r.start?clean.length:end).trimEnd(),cut=raw.indexOf(":=");r.header=raw.slice(0,cut<0?raw.length:cut).trimEnd();r.code=raw;r.full=s.slice(r.start,r.start+raw.length);});return rows;}
 const old=inventory(i.old),cur=inventory(i.current),byOld=new Map(old.map(x=>[x.name,x])),byCur=new Map(cur.map(x=>[x.name,x]));
 add("source identities","old exact source",eq(H.id(i.old),i.oldId));add("source identities","selected exact source",eq(H.id(i.current),i.currentId));
 add("measured delta","nine spans",i.delta.spans.length===9);
 let f="",cursor=0;
 for(const [j,e]of i.delta.spans.entries()){add("measured delta","literal before span "+(j+1),i.old.slice(e.start,e.end)===e.before&&e.end===e.start+e.before.length&&e.start>=cursor);f+=i.old.slice(cursor,e.start)+e.after;cursor=e.end;}
 f+=i.old.slice(cursor);add("measured delta","forward reconstructs selected",f===i.current);
 let b=i.current;
 for(let j=i.delta.spans.length-1;j>=0;j--){const e=i.delta.spans[j],at=e.start+i.delta.spans.slice(0,j).reduce((n,z)=>n+z.after.length-z.before.length,0);add("measured delta","literal inverse span "+(j+1),b.slice(at,at+e.after.length)===e.after);b=b.slice(0,at)+e.before+b.slice(at+e.after.length);}
 add("measured delta","inverse reconstructs original",b===i.old);
 const built=(0,eval)("("+i.generator+")")(i.old,i.plan);add("deterministic generation","generator selected source exact",built.source===i.current);add("deterministic generation","generator measured spans exact",eq(built.spans,i.delta.spans));
 add("preserved contracts","original declaration count 40",old.length===40);
 const changed=new Set(["inverse_rows_checked","rejected_grandparents_checked","third_image_fibre_mem","survivor_ten_checked","startup_fifteen_checked"]);
 for(const r of old){const v=byCur.get(r.name);add("preserved contracts","header "+r.name,!!v&&v.header===r.header);if(!changed.has(r.name))add("preserved contracts","literal code "+r.name,!!v&&v.code===r.code);else add("preserved contracts","intentional proof-body change "+r.name,!!v&&v.code!==r.code);}
 const additions=cur.filter(r=>!byOld.has(r.name));
 add("preserved contracts","all additions private theorems",additions.every(r=>r.private&&r.kind==="theorem"));
 add("preserved contracts","exact additional count 928",additions.length===928,{actual:additions.length});
 add("preserved contracts","40 original headers present",old.every(x=>byCur.has(x.name)));
 add("preserved contracts","nine original definitions literal",old.filter(x=>x.kind!=="theorem").length===9&&old.filter(x=>x.kind!=="theorem").every(x=>byCur.get(x.name).code===x.code));
 const cmds=s=>strip(s).split("\n").filter(x=>/^(import |set_option |#)/.test(x));
 add("preserved contracts","imports options ordered audits literal",eq(cmds(i.old),cmds(i.current)));
 add("preserved contracts","22 original audits retained",cmds(i.current).filter(x=>x.startsWith("#print axioms ")).length===22);
 add("preserved contracts","only original print axioms commands",!/^#(?!print axioms )/m.test(strip(i.current)));
 add("preserved contracts","no unsafe proof placeholders",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(strip(i.current)));
 add("preserved contracts","listed fibre premise still present",byCur.get("history_ten_fibre_iff").header.includes("(hw : w ∈ fibre39)")&&byCur.get("tenth_domain_fibre_singleton").header.includes("(hw : w ∈ fibre39)"));
 const coeff=w=>{const xs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),k=w.charCodeAt(w.length-1)-65;return xs.concat(k?[2*(k-1)]:[],[...xs].reverse());};
 const ready=w=>/^[a-s]+[A-K]$/.test(w)&&w[0]!=="a";
 const mod=w=>coeff(w).reduce((n,x)=>(n*10+x)%11,0);
 function step(w){let c=0,ds=[];for(const x of coeff(w)){let v=x+c;ds.push(v%10);c=Math.floor(v/10);}if(c)ds.push(c);let out="";for(let j=0;j<Math.floor(ds.length/2);j++)out+=String.fromCharCode(97+ds[j]+ds[ds.length-1-j]);return out+String.fromCharCode(ds.length%2?66+ds[Math.floor(ds.length/2)]:65);}
 const dag=new Map(i.deep.parent_dag.map(x=>[x.word,x.parents])),h3=new Map(i.h3.parent_dag.map(x=>[x.word,x.parents]));
 add("saved graph","depth24 complete",i.deep.status==="COMPLETE_FINITE_COMPUTATIONAL"&&i.deep.pending===null&&i.deep.maxDepth===24);
 add("saved graph","843 parent sets 2253 edges retained",dag.size===843&&i.deep.parent_dag.reduce((n,x)=>n+x.parents.length,0)===2253);
 add("saved graph","all prior H3 parent rows unchanged",i.h3.parent_dag.every(x=>eq(dag.get(x.word),x.parents)));
 add("saved graph","39 original rows exact order",eq(i.plan.rows.map(x=>x.word),i.collision.fibre.words));
 const survivors=i.plan.truth.map(x=>x.word),accepted=i.h3.accepted;
 add("saved graph","eight H3 survivors exact order",eq(survivors,accepted));
 for(const [j,r]of i.plan.rows.entries()){
  add("H3 finite rows","first unique parent "+j,eq(h3.get(r.word),[r.parent]));
  add("H3 finite rows","second unique parent "+j,eq(h3.get(r.parent),[r.grandparent]));
  add("H3 finite rows","both original arithmetic steps "+j,step(r.grandparent)===r.parent&&step(r.parent)===r.word);
  if(!survivors.includes(r.word))add("H3 finite rows","grandparent has no valid original parent "+j,Array.isArray(h3.get(r.grandparent))&&h3.get(r.grandparent).every(p=>mod(p)!==0));
 }
 const coverMap=new Map(i.plan.negative_covers.map(x=>[x.word,x])),nodeMap=new Map(i.plan.negative_nodes.map((x,j)=>[x.key,{...x,index:j}]));
 add("H10 local covers","402 distinct cover words",coverMap.size===402);
 for(const [j,r]of i.plan.negative_covers.entries()){
  const ps=dag.get(r.word);add("H10 local covers","cached exact mod11 candidates "+j,Array.isArray(ps)&&ps.length===r.full_parent_count&&eq(ps.filter(p=>mod(p)===0),r.valid_mod11_candidates));
  add("H10 local covers","cached physical step identities "+j,Array.isArray(ps)&&ps.every(p=>ready(p)&&step(p)===r.word));
 }
 add("H10 DAG composition","402 distinct depth-word nodes",nodeMap.size===402);
 for(const [j,r]of i.plan.negative_nodes.entries()){
  add("H10 DAG composition","positive remaining depth "+j,r.depth>=1&&r.depth<=10&&r.key===r.depth+"/"+r.word);
  add("H10 DAG composition","complete valid-parent cover "+j,eq(r.parents,coverMap.get(r.word)?.valid_mod11_candidates));
  add("H10 DAG composition","strict prior-child dependencies "+j,r.parents.every(p=>{const q=nodeMap.get((r.depth-1)+"/"+p);return q&&q.index<j;}));
  add("H10 DAG composition","saved child-key agreement "+j,eq(r.children,r.parents.map(p=>({key:(r.depth-1)+"/"+p,word:p,result:false}))));
 }
 add("H10 DAG composition","all seven false roots present",i.plan.negative_roots.length===7&&i.plan.negative_roots.every(w=>nodeMap.has("10/"+w)));
 add("H10 positive chain","base ModElevenReady",ready(i.plan.positive_path[0])&&mod(i.plan.positive_path[0])===0);
 for(let j=0;j<10;j++){const p=i.plan.positive_path[j],w=i.plan.positive_path[j+1];add("H10 positive chain","original edge and source modulus "+j,ready(p)&&mod(p)===0&&step(p)===w);add("H10 positive chain","saved parent membership "+j,dag.get(w)?.includes(p));}
 add("H10 positive chain","exact target and depth ten",i.plan.positive_path.length===11&&i.plan.positive_path[10]==="qqengjchA");
 add("H10 survivor assembly","exact one true survivor",i.plan.truth.filter(x=>x.result).length===1&&i.plan.truth.find(x=>x.result).word==="qqengjchA");
 for(const r of i.plan.truth){const d=i.deep.records.find(x=>x.word===r.word)?.layers.find(x=>x.depth===10);add("H10 survivor assembly","saved depth10 truth "+r.word,!!d&&d.complete&&((d.valid_count>0)===r.result));}
 let w="hK";for(let j=0;j<15;j++){add("startup","source original path "+j,j===0||i.collision.path_from_seed[j-1].output===w);if(j<i.collision.path_from_seed.length)add("startup","saved original forward edge "+j,i.collision.path_from_seed[j].input===w&&step(w)===i.collision.path_from_seed[j].output);w=step(w);}
 const fail=i.failure,pass=i.parentReceipt,adopt=i.parentAdoption;
 add("native evidence","original failed source exact",eq(fail.source,i.oldId)&&fail.exact_source_utf8===i.old);
 add("native evidence","one original invocation",fail.invocations===1);
 add("native evidence","original OOM only",fail.stages.compile.stdout===""&&fail.stages.compile.stderr==="INTERNAL PANIC: out of memory\n"&&fail.stages.compile.exit_code===1&&fail.stages.compile.wall_timeout===false);
 add("native evidence","no original checker/audit entered",Object.keys(fail.stages).length===1&&!fail.object);
 add("native evidence","current accepted parent exact",eq(pass.source,i.parentId)&&pass.exact_source_utf8===i.parent&&pass.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&pass.invocations===1);
 for(const k of ["compile","official_checker","imported_axiom_audit"])add("native evidence","parent successful "+k,pass.stages[k]?.exit_code===0&&pass.stages[k]?.wall_timeout===false);
 const ar=adopt.accepted.find(x=>x.module===pass.module);
 add("native evidence","adopted exact parent receipt object source",!!ar&&eq(ar.source,i.parentId)&&eq(ar.receipt,i.parentReceiptId)&&eq(ar.object,pass.object));
 add("new proof interfaces","negative helper uses same predecessor and named exact filter",byCur.get("h10_false_from_parent_cover").code.includes("valid_predecessors_exact p w")&&byCur.get("h10_false_from_parent_cover").code.includes("hchildren p (himp hv.1.2)"));
 add("new proof interfaces","positive helper retains same original step",byCur.get("h10_true_from_parent").code.includes("⟨p, (valid_predecessors_exact p w).mpr ⟨hp, he⟩, hh⟩"));
 add("new proof interfaces","accepted alias parent theorems reused",byCur.get("h3_inverse_row_10")?.code.includes("alias_predecessor_list")||additions.some(x=>x.code.includes("exact ⟨alias_predecessor_list, alias_parent_predecessor_list⟩")));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"B537_H10_MEMORY_REPAIR_AUTHOR_CHECKS_V1",status:failures.length?"FINDINGS":"ALL_STATIC_COMPARISONS_PASS",selected:i.currentId,comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],failures,checks,accounting:{original_declarations:old.length,original_theorem_bodies:old.filter(x=>x.kind==="theorem").length,original_definitions:old.filter(x=>x.kind!=="theorem").length,original_changed_bodies:changed.size,original_unchanged_bodies:old.filter(x=>x.kind==="theorem"&&!changed.has(x.name)).length,new_private_theorems:additions.length,total_declarations:cur.length,total_theorems:cur.filter(x=>x.kind==="theorem").length,ordered_public_audits:22,negative_cover_checks:i.plan.negative_covers.length,negative_composition_nodes:i.plan.negative_nodes.length,max_raw_parents:Math.max(...i.plan.negative_covers.map(x=>x.full_parent_count)),raw_parents_over_distinct_covers:i.plan.negative_covers.reduce((n,x)=>n+x.full_parent_count,0),retained_valid_parents:i.plan.negative_covers.reduce((n,x)=>n+x.valid_mod11_candidates.length,0)},limitations:["No Lean elaboration, kernel invocation, or source entry occurred.","Saved parent coverage is bound to ordinary Lean one-layer decide proofs; no new inverse enumeration was run.","The native panic supplies no exact proof-site localization.","FullRawSignature-to-fibre39 exhaustion remains outside these public statements."]};
}