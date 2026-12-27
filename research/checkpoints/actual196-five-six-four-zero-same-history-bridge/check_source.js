function incoming(y) {
  const out=[];
  for(const growth of [0,1]){
    function go(prefix,lo,hi,low,high){
      const i=prefix.length;
      if(i===y.length){out.push({growth,prefix,low,high});return;}
      for(let x=(i===0?1:0);x<=18;x++)for(let b=0;b<=1;b++){
        const a=Math.floor((x+lo)/10);
        if(Math.floor((x+b)/10)!==hi)continue;
        const emit=growth===0?2*x+lo+b-10*(a+hi):
          i===0?x+1-10*a:(x+lo)%10+(prefix[i-1]+hi)%10;
        if(emit!==y[i])continue;
        go([...prefix,x],a,b,[...low,a],[...high,b]);
      }
    }
    go([],0,growth,[0],[growth]);
  }
  return out;
}
function checkLowBridge(I,H){
 const C=[],add=(name,p)=>C.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,names=Object.keys(I.raw_types);
 add("complete source pin",same(H(S),I.source_pin));
 add("complete audit pin",same(H(A),I.audit_pin));
 add("complete parent pin",H(I.parent_source).git_blob===I.parent_pin.git_blob&&H(I.parent_source).bytes===26201);
 add("complete helper donor pin",H(I.donor_source).git_blob===I.donor_pin.git_blob&&H(I.donor_source).bytes===9192);
 add("two public endpoints",same([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
 add("two exact imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.OneFourElevenNongrowingContinuation"]));
 add("strict options and no holes",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\b|#eval/m.test(S+A));
 const decl=(s,n)=>{const a=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)],i=a.findIndex(x=>x[1]===n);return i<0?null:s.slice(a[i].index,a[i+1]?.index??s.length).trimEnd();};
 add("eleven literal donor utilities",I.helper_names.length===11&&S.includes(I.helpers)&&I.helper_names.every(n=>decl(S,n)===decl(I.donor_source,n)));
 const ex=[...A.matchAll(/example/g)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 names.forEach((n,i)=>{
  const p=S.indexOf("theorem "+n)+("theorem "+n).length,r=S.slice(p,S.indexOf(":=",p));
  add("full source audit type "+n,r===I.raw_types[n]&&r===ex[i]);
  add("nine imported callers "+n,I.callers[i].length===9&&A.includes("exact "+I.module+"."+n+"\n    "+I.callers[i].join(" ")));
  add("selected axiom prints "+n,[S,A].every(t=>t.includes("#print axioms "+I.module+"."+n)));
 });
 const old=I.parent_raw_type,now=I.raw_types[names[1]],f=I.frame;
 add("complete old11548 type pinned",H(old).bytes===11548&&I.parent_source.includes("theorem "+I.parent_name+old+":="));
 add("one exact reversible frame",old.split(f.before).length===2&&now.split(f.after).length===2&&old.replace(f.before,f.after)===now&&now.replace(f.after,f.before)===old);
 add("exact1654 byte insertion",H(now).bytes===13202&&H(now).bytes-H(old).bytes===1654);
 const tail="      Canonical (orbit 196 (k-1)) p W",g="             (carry (columnSum a L) L = 1",v1="      (v = 1 →";
 add("full p q r tail literal",now.slice(now.indexOf(tail))===old.slice(old.indexOf(tail)));
 add("full v0 branch literal",now.slice(0,now.indexOf(v1))===old.slice(0,old.indexOf(v1)));
 add("full original v1 growing arm literal",now.slice(now.indexOf(g),now.indexOf(tail))===old.slice(old.indexOf(g),old.indexOf(tail)));
 add("new bridge guard is conclusion only",now.includes("∧ (bE = 0 →")&&now.slice(0,now.indexOf("16 ≤ k"))===old.slice(0,old.indexOf("16 ≤ k")));
 add("same f1 call under exact guard",S.includes("intro hbE0")&&S.includes("actual196_five_six_four_zero_same_history_bridge\n      (k-8) (L-1) f1 hcanF (by omega)"));
 add("u1 and x0 derived from retained fields",S.includes("have _hbE1 := hselectE huE0")&&S.includes("hcase10 huE1 hbE0")&&S.includes("(hpre.2.2.2.trans hx0)"));
 add("actual k minus9 and10 rows",now.includes("Canonical (orbit 196 (k-9)) gF (L-1)")&&now.includes("Canonical (orbit 196 (k-10)) hF (L-1)"));
 add("strict clock descent retained",now.includes("(k-10) < (k-8)")&&S.includes("simpa only [Nat.sub_sub,Nat.reduceAdd] using hs"));
 add("two actual canonical predecessor selections",S.includes("actual_predecessor k W d hk hcanon hW")&&S.includes("actual_predecessor (k-1) W a"));
 add("both nongrowing same widths transported",S.includes("have hAW : LA = W")&&S.includes("have hBW : LB = W"));
 add("original histories returned",S.includes("hzero,?_,hrest")&&S.includes("· exact Or.inr hgA"));
 add("growing first lemma uses fourth contradiction",S.includes("have hp2 : p 2 = 3+9*b")&&S.includes("rw [h3,hp2] at he3"));
 add("growing second lemma uses second output",S.includes("have hp0 : p 0 = 11")&&S.includes("rw [h1,hp0] at he1"));
 const expected=[
 {growth:0,prefix:[2,13,1,10],low:[0,0,1,0,1],high:[0,1,0,1,0]},
 {growth:0,prefix:[1,6,10,14],low:[0,0,0,1,1],high:[0,0,1,1,1]}];
 [[5,6,4,0],[2,13,1,10]].forEach((target,i)=>{
  const rows=incoming(target);
  add("new exact local inverse "+target.join("/"),same(rows,[expected[i]])&&same(I.scalar_evidence.exact_four_column_checks[i],{target,incoming:rows}));
 });
 const partial=incoming([5,6,4]).filter(x=>x.growth===1);
 add("eight feasible growing third prefixes retained",partial.length===8&&same(partial,I.scalar_evidence.growing_five_six_four_first_three));
 add("growing fourth reflected part at least2",partial.every(x=>(x.prefix[2]+x.high[3])%10>=2));
 add("Root shifted terminal is distinct",!same(I.coordination.root_terminal,I.coordination.new_terminal)&&same(I.coordination.new_terminal,[1,6,10,14]));
 add("no finite-width census",!S.includes("Fin ")&&!S.includes("first_steps")&&!S.includes("interval_cases"));
 add("native remains pending",I.native_acceptance===false&&!I.parent_pin.native_acceptance);
 return{checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false};
}

