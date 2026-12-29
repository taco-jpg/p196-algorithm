function checkN1122Source436(data,U) {
 const checks=[],get=r=>data.pool[data.roles[r]],source=get("source").body,audit=get("audit").body;
 const construction=JSON.parse(get("construction").body),first=JSON.parse(get("first").body),
   map=JSON.parse(get("map").body),inverse=JSON.parse(get("inverse").body),history=JSON.parse(get("history").body);
 const record=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const add=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 add("selected pair and frozen first complete",
   same(record(source),get("source").record)&&same(record(audit),get("audit").record)&&
   first.source.body===source&&first.audit.body===audit,
   {source:get("source").record,audit:get("audit").record});
 const headers=construction.public_specs.map(p=>({name:p.name,arity:p.arity,
   source:source.includes("theorem "+p.name+" "+p.header+" :\n    "+p.result+" := "+p.proof),
   audit:audit.includes("example "+p.header+" :\n    "+p.result+" :=\n  "+p.name+" "+p.args+"\n")}));
 add("literal full5/full12 declarations and imported audits",
   headers.every(x=>x.source&&x.audit)&&JSON.stringify(headers.map(x=>x.arity))==="[5,12]"&&
   (source.match(/^#print axioms /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2,
   headers);
 function decl(src,name){
   const m=new RegExp("^private theorem "+name+"\\b","m").exec(src);
   if(!m)return null;
   const tail=src.slice(m.index),end=tail.slice(1).search(/\n(?:private theorem |\/--|theorem |#print |end )/);
   return(end<0?tail:tail.slice(0,end+1)).trimEnd()+"\n";
 }
 const copies=construction.copied_names.map(n=>({name:n,literal:decl(source,n)===decl(get("donor").body,n)}));
 const importList=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 const namespace=source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&
   audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization");
 const api=get("prefix_obstruction").body.includes("theorem no_overflow_outer_ge_two (q : Nat → Nat) (L : Nat)")&&
   get("foundation").body.includes("theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)");
 add("eight literal declarations and existing direct APIs",
   copies.length===8&&copies.every(x=>x.literal)&&namespace&&api&&
   JSON.stringify(importList)==='["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]'&&
   !/\b(?:sorry|admit|native_decide)\b|^#eval /m.test(source),
   {copies,imports:importList,namespace,api});
 const xs=Array.from({length:19},(_,i)=>i),bs=[0,1],ys=[8,9];
 function tuples(ds,f,p=[]){if(!ds.length){f(p);return;}for(const x of ds[0])tuples(ds.slice(1),f,p.concat(x));}
 const tests=[
  {name:"scalar_growing_one",domains:[xs,bs],
   pre:([x,c])=>x>0&&c===Math.floor(x/10)&&1+10*c===x+1,
   post:([x,c])=>x===10&&c===1},
  {name:"scalar_third_after_zero",domains:[xs,bs,bs,bs],
   pre:([x,c,b,d])=>c===Math.floor(x/10)&&b===Math.floor((x+d)/10)&&2+10*c===x+b,
   post:([x,c,b])=>(x===2&&c===0&&b===0)||(x===11&&c===1&&b===1)},
  {name:"scalar_third_after_nine",domains:[xs,bs,bs],
   pre:([x,c,d])=>c===Math.floor((x+1)/10)&&1===Math.floor((x+d)/10)&&2+10*(c+1)===x+11,
   post:([x,c])=>x===11&&c===1},
  {name:"scalar_tail_after_zero",domains:[ys,xs,bs,bs,bs],
   pre:([y,x,c,b,d])=>c===Math.floor(x/10)&&b===Math.floor((x+d)/10)&&y+10*c===x+b,
   post:([y,x,c,b,d])=>(c===0&&b===0&&((y===8&&x===8)||(y===9&&x===9&&d===0)))||
     (c===1&&b===1&&((y===8&&x===17)||(y===9&&x===18)))},
  {name:"scalar_tail_after_nine",domains:[ys,xs,bs,bs],
   pre:([y,x,c,d])=>c===Math.floor((x+1)/10)&&1===Math.floor((x+d)/10)&&y+10*(c+1)===x+11,
   post:([y,x,c])=>c===1&&((y===8&&x===17)||(y===9&&x===18))}
 ];
 const scalarResults=tests.map(t=>{const r={name:t.name,assignments:0,antecedent_matches:0,counterexamples:[]};
   tuples(t.domains,v=>{r.assignments++;if(t.pre(v)){r.antecedent_matches++;if(!t.post(v))r.counterexamples.push(v);}});return r;});
 const scalarCount=scalarResults.reduce((n,r)=>n+r.assignments,0);
 add("five new scalar implications once, no old scalar replay",
   scalarCount===722&&scalarResults.every(r=>r.counterexamples.length===0),
   {results:scalarResults,total_assignments:scalarCount,not_Lean_verification:true});
 const projection=JSON.parse(get("projection").body);
 const rows=map.explicit_rows.map(g=>{
   const q=projection.queries.find(x=>JSON.stringify(x.word)===JSON.stringify(g.current));
   return{target:g.current,saved_row:q?.row?.r,word_lists_match:!!q&&JSON.stringify(q.row.overflow)===JSON.stringify(g.rows.map(x=>x.word)),
     saved_nongrowing_empty:!!q&&q.row.nonOverflow.length===0,saved_rank:q?.saved_rank,
     words:g.rows.map(x=>x.word)};
 });
 add("exact saved16 word projection without inverse or witness-slot evaluation",
   rows.length===2&&rows.every(r=>r.word_lists_match&&r.saved_nongrowing_empty&&r.saved_rank===null)&&
   JSON.stringify(rows.map(r=>r.saved_row))==="[1317,1347]",
   {rows,witness_semantics:"opaque provenance; new carry fields come from source proof"});
 const canonical=map.canonical.ordered_arguments.join(" ")==="n t hn ht a m N M ha hm hM hWord"&&
   source.includes("canonical_next_map n (t - 1) a m N M ha hmNext")&&
   source.includes("n_one_one_two_two_high_profile (columnSum a N) N haA hN5 hOutWord")&&
   source.includes("rw [one_step_clock t ht]")&&
   source.includes("simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth")&&map.age_one_retained;
 const bits=source.includes("backCarry q N 5 ≤ 1")&&
   source.includes("nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ backCarry q N 5 = 0")&&
   source.includes("q 2 = 11 ∧ q 3 = 9 ∧ carry q 4 = 1")&&
   source.includes("rcases hSecond with ⟨hQ1,hLow2,hBack1⟩ | ⟨hQ1,hLow2,hBack1,hBack2⟩");
 add("SAME canonical clock, growth and free/correlated ports",canonical&&bits,{canonical,bits,age_one:true});
 const inv=[];
 for(const pair of inverse.pairs)for(const x of pair.stages){
   const before=x.before.body,after=x.after.body,p=x.position;
   inv.push({path:pair.path,
    forward:before.slice(0,p)+x.insert+before.slice(p+x.remove.length)===after,
    backward:after.slice(0,p)+x.remove+after.slice(p+x.insert.length)===before,
    before:same(record(before),x.before.record),after:same(record(after),x.after.record)});
 }
 add("whole construction inverse2/3/3/4",
   inv.length===3&&inv.every(x=>x.forward&&x.backward&&x.before&&x.after)&&
   JSON.stringify(inverse.counts)==='{"pairs":2,"stages":3,"positions":3,"unique_complete_bodies":4}',inv);
 const build=Function(construction.assembly_function+";return buildN1122;")(),rebuilt=build(construction);
 add("construction and untouched first-source history",
   rebuilt.source===source&&rebuilt.audit===audit&&first.source_comparison_invocations===0&&
   first.new_scalar_check_invocations===0&&history.source_corrections_after_first===0&&
   history.native_invocations===0&&history.inverse_enumerations===0&&history.rank_propagations===0,
   {source:rebuilt.source===source,audit:rebuilt.audit===audit,source_edits_after_first:history.source_corrections_after_first});
 return {schema:"p196-N1122-high-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",
   total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
   source_comparison_invocations:1,new_scalar_invocations:1,new_scalar_assignments:scalarCount,
   old_scalar_replay:0,inverse_enumerations:0,rank_propagations:0,native_invocations:0};
}
