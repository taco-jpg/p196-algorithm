function checkNongrowing(I,H){
 const C=[],add=(name,p)=>C.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,names=Object.keys(I.raw_types);
 add("complete source pin",same(H(S),I.source_pin));
 add("complete audit pin",same(H(A),I.audit_pin));
 add("complete selected parent pin",H(I.parent_source).git_blob===I.parent_pin.git_blob&&H(I.parent_source).bytes===24055);
 add("complete helper donor pin",H(I.donor_source).git_blob===I.donor_pin.git_blob&&H(I.donor_source).bytes===9192);
 add("two exact public endpoints",same([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
 add("two exact imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.OneFourElevenSameClockSelection"]));
 add("strict options and no holes",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\b|#eval/m.test(S+A));
 const decl=(s,n)=>{const a=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)],i=a.findIndex(x=>x[1]===n);return i<0?null:s.slice(a[i].index,a[i+1]?.index??s.length).trimEnd();};
 add("eleven donor utilities literal",I.helper_names.length===11&&S.includes(I.helpers)&&I.helper_names.every(n=>decl(S,n)===decl(I.donor_source,n)));
 const ex=[...A.matchAll(/example/g)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 names.forEach((n,i)=>{
  const p=S.indexOf("theorem "+n)+("theorem "+n).length,r=S.slice(p,S.indexOf(":=",p));
  add("complete source audit type "+n,r===I.raw_types[n]&&r===ex[i]);
  add("exact imported callers "+n,A.includes("exact "+I.module+"."+n+"\n    "+I.callers[i].join(" ")));
  add("axiom prints "+n,[S,A].every(t=>t.includes("#print axioms "+I.module+"."+n)));
 });
 add("callers17 and9",I.callers[0].length===17&&I.callers[1].length===9);
 const old=I.parent_raw_type,now=I.raw_types[names[1]],f=I.frame;
 add("old full type pinned",H(old).bytes===10348&&I.parent_source.includes("theorem "+I.parent_name+old+":="));
 add("one exact reversible type frame",old.split(f.before).length===2&&now.split(f.after).length===2&&old.replace(f.before,f.after)===now&&now.replace(f.after,f.before)===old);
 add("exact1200 byte extension",H(now).bytes===11548&&H(now).bytes-H(old).bytes===1200);
 const tail="      Canonical (orbit 196 (k-1)) p W",g="             (carry (columnSum a L) L = 1",v1="      (v = 1 →";
 add("p q r tail literal",now.slice(now.indexOf(tail))===old.slice(old.indexOf(tail)));
 add("v1 growing arm literal",now.slice(now.indexOf(g),now.indexOf(tail))===old.slice(old.indexOf(g),old.indexOf(tail)));
 add("v0 arm literal",now.slice(0,now.indexOf(v1))===old.slice(0,old.indexOf(v1)));
 add("same public parent nine callers",S.includes("OneFourElevenSameClockSelection."+I.parent_name+"\n      k W d hcanon hW h0 h1 h2 h3"));
 add("same e1 at actual clock",S.includes("actual196_selected_ten_nongrowing_incoming\n      (k-7) (L-1) uE bE wE e1 hcanE (by omega)"));
 add("same-width nongrowing actual predecessor",S.includes("have hLW : L = W")&&S.includes("actual_predecessor k W d hk hcanon hW"));
 add("new canonical clock k minus8",now.includes("(k-8) < (k-7)")&&now.includes("Canonical (orbit 196 (k-8)) f1 (L-1)"));
 add("w at most b derived internally",S.includes("have hwbE : wE ≤ bE")&&S.includes("(hzeroE hh0).2.1")&&S.includes("honeE hh1"));
 add("original tails and growing choice returned",S.includes("hzero,?_,hrest")&&S.includes("· exact Or.inr hgA"));
 add("growing contradiction uses inherited selector",S.includes("have hu0 : u = 0")&&S.includes("have hb1 : b = 1 := hselect hu0")&&S.includes("rw [h2,hp1,hb1] at he2"));
 function cell(x,lo,hi,y,a,c){return x<=18&&a<=1&&c<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+c)/10)&&y+10*(a+hi)===2*x+lo+c;}
 const third=[],fourth=[],growing=[];let valid=true;
 for(let u=0;u<=1;u++)for(let b=0;b<=1;b++)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let c=0;c<=1;c++)
  if(cell(x,0,1-u,8+9*b,a,c)){third.push({u,b,x,a,c});valid&&=x===14-10*u+4*b&&a===1-u&&c===b;}
 add("third scalar all bounded assignments",valid&&third.length===4&&same(third,I.scalar_evidence.third));
 valid=true;
 for(let u=0;u<=1;u++)for(let b=0;b<=1;b++)for(let w=0;w<=1;w++){
  if(w>b||(u===0&&b!==1))continue;
  for(let x=0;x<=18;x++)for(let j=0;j<=1;j++)for(let c=0;c<=1;c++)if(cell(x,1-u,b,9*w,j,c)){
   fourth.push({u,b,w,x,j,c,prefix:[5,1+5*u,14-10*u+4*b,x],low:[0,0,0,1-u,j],high:[0,0,1-u,b,c]});
   valid&&=(u!==0||(x===9+5*w&&j===1&&c===1-w))&&(u!==1||b!==0||(x===0&&j===0&&c===0))&&(u!==1||b!==1||w!==0||(x===10&&j===1&&c===0))&&(u!==1||b!==1||w!==1||(x===9+5*j&&c===1));
  }
 }
 add("fourth scalar six complete cases",valid&&fourth.length===6&&same(fourth,I.scalar_evidence.fourth));
 for(let u=0;u<=1;u++)for(let b=0;b<=1;b++){
  if(u===0&&b!==1)continue;
  for(let x1=0;x1<=18;x1++)for(let v=0;v<=1;v++){
   if(Math.floor((x1+v)/10)!==1||3+9*u!==x1%10)continue;
   for(let x2=0;x2<=18;x2++)for(let c=0;c<=1;c++){
    if(v!==Math.floor((x2+c)/10))continue;
    if(8+9*b===(x2+Math.floor(x1/10))%10+(x1+v)%10)growing.push({u,b,x1,v,x2,c});
   }
  }
 }
 add("selected growing third impossible",growing.length===0&&same(growing,I.scalar_evidence.growing_selected_prefixes));
 add("Root fourth4 remains disjoint",fourth.every(x=>!same(x.prefix,I.root_disjoint_port.prefix)));
 add("no finite-width census",!S.includes("Fin ")&&!S.includes("first_steps")&&!S.includes("interval_cases"));
 add("native remains pending",I.native_acceptance===false&&!I.parent_pin.native_acceptance);
 return {checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false};
}

