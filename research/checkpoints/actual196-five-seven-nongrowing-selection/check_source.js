function checkSource(I,H){
 const checks=[];const ok=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,API=JSON.parse(I.api_file);
 function decls(s){const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>({name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index)).trimEnd()+"\n\n"}));}
 function raw(s,n){const m=new RegExp("^theorem "+n+"\\b","m").exec(s);if(!m)throw Error("Missing "+n);const a=m.index+("theorem "+n).length;return s.slice(a,s.indexOf(":=",a));}
 const ds=decls(S),hd=decls(I.helper_source),ex=[...A.matchAll(/^example\b/gm)];
 ok("exact complete source pin",eq(H(S),I.source_pin));ok("exact complete audit pin",eq(H(A),I.audit_pin));
 ok("only the two intended imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.FiveSevenSharedFamilyIncoming","P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"]));
 ok("strict proof options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 ok("no proof escapes",!(/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:private\s+)?axiom\s/m.test(S+"\n"+A)));
 ok("two complete public declarations",eq(ds.filter(d=>!d.private).map(d=>d.name),I.names));
 ok("two complete expanded audit examples",ex.length===2);
 ok("entire inherited helper source exact",eq(H(I.helper_source),I.helper_pin));
 for(const n of I.helper_names){const a=ds.find(d=>d.name===n),b=hd.find(d=>d.name===n);ok("literal helper "+n,!!a&&!!b&&a.private&&S.slice(a.start,a.start+b.full.length)===b.full);}
 for(let i=0;i<I.names.length;i++){
  const n=I.names[i],r=raw(S,n),fq=I.module+"."+n,ar=A.slice(ex[i].index+7,A.indexOf(":=",ex[i].index)),end=i+1<ex.length?ex[i+1].index:A.indexOf("#print axioms",ex[i].index),body=A.slice(A.indexOf(":=",ex[i].index)+2,end).trim().replace(/\s+/g," ");
  ok("complete source raw type "+n,r===I.raw_types[n]);
  ok("complete source/audit type "+n,r===ar);
  ok("all caller arguments "+n,body==="by exact "+fq+" "+I.callers[i].join(" "));
  ok("four full/raw API maps "+n,API.full_public_types[fq]===r.trim()&&API.full_expanded_types[fq]===r.trim()&&API.raw_public_types[fq]===r&&API.raw_expanded_types[fq]===r);
  ok("exact public caller count "+n,API.explicit_argument_counts[fq]===I.callers[i].length&&I.callers[i].length===[25,9][i]);
  ok("complete raw byte count "+n,H(r).bytes===[1261,24105][i]);
  ok("both source and audit axiom prints "+n,S.includes("#print axioms "+fq+"\n")&&A.includes("#print axioms "+fq+"\n"));
 }
 const parentName="actual196_two_fourteen_fourteen_five_seven_clock_frontier",boundName="actual196_one_six_high_third_bounds";
 ok("literal complete consumed parent interface",raw(I.parent_source,parentName)===I.parent_raw_type);
 ok("literal complete consumed high-third interface",raw(I.bound_source,boundName)===I.bound_raw_type);
 ok("parent source and audit exact seals",eq(H(I.parent_source),API.dependencies[0].source)&&eq(H(I.parent_audit),API.dependencies[0].audit));
 ok("bound source and audit exact seals",eq(H(I.bound_source),API.dependencies[1].source)&&eq(H(I.bound_audit),API.dependencies[1].audit));
 ok("Foundation exact complete retained",eq(H(I.foundation_source),I.foundation_pin));
 ok("PrefixObstruction exact complete retained",eq(H(I.prefix_source),I.prefix_pin));
 let forward=I.parent_raw_type;for(const f of I.type_extension){ok("unique forward frame "+f.id,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 ok("entire extended parent exactly recovered",forward===I.raw_types[I.names[1]]);
 let inverse=forward;for(const f of [...I.type_extension].reverse()){ok("unique inverse frame "+f.id,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 ok("entire original parent inverse exact",inverse===I.parent_raw_type);
 ok("only two extensions totaling985 bytes",I.type_extension.length===2&&H(forward).bytes-H(inverse).bytes===985);
 const body=ds.find(d=>d.name===I.names[1]).full;
 ok("full parent theorem directly consumed",body.includes("FiveSevenSharedFamilyIncoming."+parentName));
 ok("same selected nZ and nH reused",body.includes("hcasesN⟩ := hactualN")&&body.includes("(k-13) NZ 1 bZ cZ jMZ qN nZ hcanN")&&body.includes("(k-13) NH 0 bH cH jMH qN nH hcanN"));
 ok("unselected actual growing arm literal transport",body.includes("· exact Or.inr hgA")&&body.includes("· exact Or.inr hgN")&&body.includes("hincoming,hrest")&&body.includes("?_,?_,hrest"));
 ok("exact next actual clock transport",body.includes("have hclock : (k-13)-1 = k-14 := by omega")&&body.includes("simpa only [hclock] using hselectedN"));
 const generic=ds.find(d=>d.name===I.names[0]).full;
 ok("generic actual predecessor and whole join",generic.includes("Canonical (orbit 196 (k-1)) p W")&&generic.includes("∀ i : Nat, i < W →")&&generic.includes("nextColumns (columnSum p W) W i = columnSum d W i"));
 ok("actual bound consumes same canonical p",generic.includes("OneSixHighThirdIncomingBound."+boundName)&&generic.includes("(k-1) W p hcanP hW hp0 hp1"));
 const ng=(x,lo,hi,y,a,r)=>x<=18&&a<=1&&r<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+r)/10)&&y+10*(a+hi)===2*x+lo+r;
 const third=[],fourth=[],selected=[];
 for(let h=0;h<=1;h++)for(let b=0;b<=1;b++)if(h+b<=1)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let r=0;r<=1;r++)if(ng(x,0,1,10+h+3*b,a,r))third.push({h,b,x,a,r,ok:x===15+b&&a===1&&r===h+b});
 for(let h=0;h<=1;h++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let j=0;j<=1;j++)for(let q=0;q<=1;q++){
  const s=Math.max(0,1-h-b);if(!(b<=c&&h+b<=1&&s+c<=1&&j<=s&&s<=q&&q<=s+c))continue;
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let r=0;r<=1;r++)if(ng(x,1,h+b,1+3*c+8*s+2*j+5*q,a,r)){
   const phi=Math.max(0,10+c+3*q+j-7*s),rho=Math.max(0,2*s+c-q);
   fourth.push({h,b,c,j,q,x,a,r,ok:x===phi&&a===h+b&&r===rho});
   if(15+b<=15&&phi<=9)selected.push({h,b,c,j,q,x,a,r});
  }
 }
 ok("third scalar all bounded premises",third.length===3&&third.every(r=>r.ok));
 ok("fourth scalar all bounded premises",fourth.length===7&&fourth.every(r=>r.ok));
 ok("actual-bound parameter selector",selected.length===2&&selected.every(r=>r.h===0&&r.b===0&&r.c===0&&r.q===1&&r.x===6+r.j));
 ok("both boundary bits explicitly survive selection",eq(selected.map(r=>r.j),[0,1]));
 ok("retained scalar evidence exact",eq(third,I.scalar_evidence.third)&&eq(fourth,I.scalar_evidence.fourth)&&eq(selected,I.scalar_evidence.selected));
 let gsecond=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)gsecond.push((x+1)%10+(11+a)%10);
 ok("growing head two cannot produce second thirteen",gsecond.every(y=>y<=11&&y!==13));
 ok("all native and publication qualifications retained",I.native_acceptance===false&&API.native_acceptance===false&&API.dependencies.every(d=>d.native_acceptance===false)&&S.includes("SOURCE_ONLY_UNCOMPILED"));
 return{schema:"p196-source-only-author-checks-v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scalar_counts:{third:third.length,fourth:fourth.length,selected:selected.length},native_acceptance:false};
}
