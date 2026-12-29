function verifySource244(input, API, H) {
  const rows=[], add=(name,pass,details)=>{rows.push({name,pass:!!pass,...(details===undefined?{}:{details})});};
  const source=input.source,audit=input.audit,parent=input.parent,phase=input.phase;
  const defs=API.makeDefinitions([input.parent228,parent,source]);
  const canon=a=>JSON.stringify(API.canonicalAst(a));
  const names=["same_lower_four_base_two_existing_exit","same_small_low110_four_six_eleven_base_two_refinement"];
  const expanded=[];
  for(const name of names){
    const d=API.literalDeclaration(source,name),l=API.literalDeclaration(audit,"literal_"+name);
    const bs=API.binders(d.header),ls=API.binders(l.header),used=new Set();
    add(name+" exact seventeen binders",bs.length===17&&ls.length===17);
    for(let i=0;i<bs.length;i++){
      add(name+" binder name "+i,bs[i].name===ls[i].name);
      add(name+" expanded binder type "+bs[i].name,canon(API.expand(bs[i].type,defs,used))===canon(ls[i].type));
    }
    const wanted=API.expand(API.parseLean(d.result),defs,used),actual=API.parseLean(l.result);
    add(name+" complete expanded result",canon(wanted)===canon(actual));
    const app="  exact "+name+"\n    "+bs.map(x=>x.name).join(" ");
    add(name+" exact ordered full application",audit.includes(app));
    expanded.push({name,binders:bs.map(x=>x.name),used_definitions:[...used].sort(),expanded_source_result:API.canonicalAst(wanted),literal_result:API.canonicalAst(actual)});
  }
  const child=API.literalDeclaration(source,names[1]),old=API.literalDeclaration(parent,"same_small_low110_four_six_eleven_lower_finite_exit");
  const cb=API.binders(child.header),ob=API.binders(old.header);
  for(let i=0;i<ob.length;i++){
    add("unchanged original242 caller name "+i,cb[i].name===ob[i].name);
    add("unchanged original242 caller type "+ob[i].name,canon(cb[i].type)===canon(ob[i].type));
  }
  const result=API.parseLean(child.result);
  add("entire previous242 conclusion retained as first conjunct",result.k==="op"&&result.op==="∧"&&canon(result.a)===canon(API.parseLean(old.result)));
  add("same existing selected witness obtained from previous parent",source.includes("obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩ :=\n    previous.2 qFour uSix qEleven"));
  add("all five prefix/witness fields forwarded unchanged",source.includes("exact ⟨finish,afterStart,finishRoom,allFrames,laterNines,refined.1,refined.2⟩"));
  add("generic retains full original selected exit",API.parseLean(API.literalDeclaration(source,names[0]).result).a.k==="app"&&source.includes("  refine ⟨state,?_⟩\n  intro uTwelve"));
  add("base2 selected by exact existing U=base+10 equality",source.includes("base_of_twelve base (U j) uSum uTwelve"));
  add("other exit alternatives retained in original state",source.includes("LowerFourMatchedExit P U W L finish ∧"));
  function decls(s){const m=[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];return m.map((x,i)=>({name:x[1],raw:s.slice(x.index,m[i+1]?.index??s.indexOf("\n#check",x.index)).trim()}));}
  const sd=decls(source),pd=decls(parent);
  for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"]){
    const a=sd.find(x=>x.name===n),b=pd.find(x=>x.name===n);
    add("zero-credit helper whole body "+n,!!a&&!!b&&a.raw===b.raw);
  }
  const q=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  const wanted=names.flatMap(n=>["#check "+n,"#print axioms "+n]);
  const wantedAudit=names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]);
  q(source).forEach((x,i)=>add("ordered source query "+i,x===wanted[i]));
  q(audit).forEach((x,i)=>add("ordered literal query "+i,x===wantedAudit[i]));
  add("four source/four audit output commands",q(source).length===4&&q(audit).length===4);
  add("sole import242",JSON.stringify(source.match(/^import .*$/gm))===JSON.stringify(["import OneEightLow111FourLowerFiniteExit"]));
  add("audit sole import current core",JSON.stringify(audit.match(/^import .*$/gm))===JSON.stringify(["import OneEightLow111FourBaseTwoLowerOne"]));
  add("no native_decide/sorry/admit/axiom declarations",!/\b(?:native_decide|sorry|admit|axiom)\b/.test(source));
  add("no unavailable Nat.reduceEq spelling",!/\bNat\.reduceEq\b/.test(source));
  add("no by_contra spelling",!/\bby_contra\b/.test(source));
  add("no extra predecessor A parameter",cb.every(x=>x.name!=="A"));
  add("correct exact room helper application in first future step",source.includes("room_after_nonhead P W k hP room hP0 pNotHead"));
  add("correct exact room helper application in next future step",source.includes("room_after_nonhead P W n hP room hP0 pNotHead"));
  add("matched-phase exact supplier application",source.includes("same_matched_ancestor_phase_step P U W j 2\n    hP room hGrowP hPU (by decide) matchedTwo"));
  add("lower-phase exact supplier application",source.includes("same_lower_ancestor_phase_step P U W k hP room hGrowP hPU lower"));
  add("actual current T row uses hT/hcT",source.includes("row_ng T L k hT kL hcT"));
  add("actual next T row uses hT/hcT",source.includes("row_ng T L n hT nL hcT"));
  add("actual current R row uses hR/hcR",source.includes("row_ng R L k hR kL hcR"));
  add("actual next R row uses hR/hcR",source.includes("row_ng R L n hR nL hcR"));
  add("closed source whole readback",input.source_readback.whole&&input.source_readback.exact&&input.source_readback.git_blob_sha1===H.fingerprint(source).git_blob_sha1);
  add("closed audit whole readback",input.audit_readback.whole&&input.audit_readback.exact&&input.audit_readback.git_blob_sha1===H.fingerprint(audit).git_blob_sha1);
  const custom=new Set([...new Set(expanded.flatMap(x=>x.used_definitions))]);
  for(const n of custom)add("full literal contains no opaque "+n,!new RegExp("\\b"+n+"\\b").test(audit));
  const scalar=[];
  for(let u=1;u<=18;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
    const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;
    if(Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===0&&Math.floor((r+c)/10)===0)scalar.push({u,a,b,c,t,r,q});
  }
  add("new finite row sample forces U1",scalar.length===7&&scalar.every(x=>x.u===1));
  add("new finite row sample matches exact formulas",scalar.every(x=>x.t===3+x.a&&x.r===6+2*x.a+x.b&&x.q===12+4*x.a+2*x.b+x.c));
  const futures=scalar.map(row=>{const next=[];for(let u=9;u<=18;u++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const t=u%10+(u+x)%10,r=t%10+(t+y)%10,q=r%10+(r+z)%10;
    if(Math.floor((u+x)/10)===row.a&&Math.floor((t+y)/10)===row.b&&Math.floor((r+z)/10)===row.c)next.push({u,t,r,q,x,y,z});
  }return{current:row,next};});
  add("Q12/13/14 have no allowed following Lower-phase scalar row",futures.filter(x=>x.current.q<15).every(x=>x.next.length===0));
  add("remaining correlated values exactly15/16/17/18",JSON.stringify(futures.filter(x=>x.next.length).map(x=>x.current.q))===JSON.stringify([15,16,17,18]));
  const fifteen=futures.find(x=>x.current.q===15);
  add("Q15 actual next Lower9/T18 family",fifteen.next.length===4&&fifteen.next.every(x=>x.u===9&&x.t===18&&x.r===16+x.y&&x.q===12+2*x.y+x.z&&x.x===0));
  return{schema:"p196-source244-current-author-data-v1",scope:"new source and literal interfaces only; no Lean/provider/old-suite execution",rows,passed:rows.filter(x=>x.pass).length,total:rows.length,failures:rows.filter(x=>!x.pass),expanded,scalar:{scope:"new bounded local row arithmetic sanity check; not a global counterexample or Lean acceptance",initial_rows:scalar,future_rows:futures}};
}