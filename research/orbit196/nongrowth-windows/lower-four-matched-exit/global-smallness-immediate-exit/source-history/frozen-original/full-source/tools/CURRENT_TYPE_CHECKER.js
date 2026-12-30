function checkSource256(ctx,U,H){
 const records=[],add=(name,pass,detail)=>{records.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const names=["same_two_nongrowing_small_no_eighteen","same_growing_future_no_adjacent_eighteen","same_selected_lower_four_exit_is_immediate","same_complete_phase_b_global_small_four_immediate_exit"];
 const expected=[8,9,17,31],canonical=x=>JSON.stringify(U.canonicalAst(x));
 for(let n=0;n<names.length;n++){
  const d=U.literalDeclaration(ctx.source,names[n]),l=U.literalDeclaration(ctx.audit,"literal_"+names[n]),a=U.binders(d.header),b=U.binders(l.header);
  add(names[n]+" exact current arity",a.length===expected[n]&&b.length===expected[n]);
  for(let i=0;i<a.length;i++)add(names[n]+" complete binder "+i+" "+a[i].name,a[i].name===b[i].name&&canonical(U.expand(a[i].type,ctx.defs))===canonical(b[i].type));
  const r=U.parseLean(d.result),lr=U.parseLean(l.result);
  if(n<3)add(names[n]+" full expanded result",canonical(U.expand(r,ctx.defs))===canonical(lr));
  else {
   add("whole original global source result retained",r.k==="op"&&r.op==="∧"&&canonical(r.a)===canonical(U.parseLean(ctx.oldGlobal.result)));
   add("whole original accepted literal result retained",lr.k==="op"&&lr.op==="∧"&&canonical(lr.a)===canonical(U.parseLean(ctx.oldLiteral.result)));
   add("whole new global attachment expanded",canonical(U.expand(r.b,ctx.defs))===canonical(lr.b));
   const oldArgs=U.binders(ctx.oldGlobal.header);
   add("entire original31 caller names/types unchanged",a.length===oldArgs.length&&a.every((x,i)=>x.name===oldArgs[i].name&&canonical(x.type)===canonical(oldArgs[i].type)));
   const added=r.b;
   const old242AtEntry=U.subst(U.parseLean(ctx.old242.result),{i:{k:"id",v:"entry"}});
   add("complete existing242 result retained at SAME entry",added.k==="∀"&&added.v==="entry"&&added.body.k==="op"&&added.body.op==="→"&&added.body.b.k==="op"&&added.body.b.op==="∧"&&canonical(added.body.b.a)===canonical(old242AtEntry));
  }
 }
 const current=ctx.defs.ImmediateSmallLowerFourFirstMatchedExit.ast,old=ctx.defs.LowerFourFirstMatchedExit.ast;
 function prefix(node,count){const xs=[];let p=node;for(let i=0;i<count-1;i++){if(p.k!=="op"||p.op!=="∧")throw Error("short conjunction");xs.push(p.a);p=p.b;}xs.push(p.k==="op"&&p.op==="∧"?p.a:p);return xs;}
 const ca=prefix(current.body,5),oa=prefix(old.body,5);
 add("selected SAME existential finish and all five old witness fields retained",current.k==="∃"&&old.k==="∃"&&current.v===old.v&&ca.every((x,i)=>canonical(x)===canonical(oa[i])));
 for(const h of ctx.helpers)add("exact zero-credit helper "+h.name,ctx.source.includes(h.text)&&ctx.future.includes(h.text));
 const sq=[...ctx.source.matchAll(/^#(check|print axioms) (\S+)$/gm)].map(x=>x[1]+" "+x[2]);
 const aq=[...ctx.audit.matchAll(/^#(check|print axioms) (\S+)$/gm)].map(x=>x[1]+" "+x[2]);
 const q=names.flatMap(n=>["check "+n,"print axioms "+n]);
 add("source exact8 ordered queries",JSON.stringify(sq)===JSON.stringify(q));
 add("audit exact8 ordered queries",JSON.stringify(aq)===JSON.stringify(names.flatMap(n=>["check literal_"+n,"print axioms literal_"+n])));
 add("exact two project imports",JSON.stringify(ctx.source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111FourLowerFiniteExit","import HeadTenTransientReflectedCarries"]));
 add("no axiom admission or placeholder tactic",!/\b(?:sorry|admit|native_decide)\b/.test(ctx.source)&&!/^axiom\s/m.test(ctx.source));
 const selected=ctx.source.slice(ctx.source.indexOf("theorem same_selected_lower_four_exit_is_immediate"),ctx.source.indexOf("/-- The complete accepted global parent"));
 add("selected witness proof arithmetic isolated from existential context",!selected.includes("omega"));
 add("existing witness consumed once in global attachment",ctx.source.split("obtain ⟨finish,after,room,states,nines,atExit⟩ := original242.2 four six eleven").length===2);
 add("same finish and interval returned directly",ctx.source.includes("exact ⟨finish,after,room,states,nines,atExit,refinement.1,refinement.2⟩"));
 const scalar=[];
 for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let e=0;e<=1;e++){
  const v=(18+a)%10+(18+b)%10,d=(v+c)%10+(v+e)%10;
  scalar.push({a,b,c,e,v,d,contradicts_small:d>=12});
 }
 add("all16 current new scalar bit cases contradict small row",scalar.length===16&&scalar.every(x=>x.v>=16&&x.v<=18&&x.d>=12));
 return {records,scalar,pass:records.every(x=>x.pass),check_count:records.length,old_suite_runs:0,native_runs:0};
}
