function verifySource245(input,API,H){
 const rows=[],add=(name,pass,details)=>rows.push({name,pass:!!pass,...details===undefined?{}:{details}});
 const s=input.source,a=input.audit,p=input.parent,defs=API.makeDefinitions([input.parent228,p,s]),canon=x=>JSON.stringify(API.canonicalAst(x));
 const names=["same_lower_four_small_base_existing_exit","same_small_low110_four_six_eleven_small_base_refinement"],expanded=[];
 for(const n of names){
  const x=API.literalDeclaration(s,n),y=API.literalDeclaration(a,"literal_"+n),bs=API.binders(x.header),cs=API.binders(y.header),used=new Set();
  add(n+" seventeen complete binders",bs.length===17&&cs.length===17);
  for(let i=0;i<bs.length;i++){
   add(n+" binder name "+i,bs[i].name===cs[i].name);
   add(n+" complete expanded binder "+bs[i].name,canon(API.expand(bs[i].type,defs,used))===canon(cs[i].type));
  }
  const target=API.expand(API.parseLean(x.result),defs,used),literal=API.parseLean(y.result);
  add(n+" complete expanded result",canon(target)===canon(literal));
  add(n+" ordered full application",a.includes("  exact "+n+"\n    "+bs.map(b=>b.name).join(" ")));
  expanded.push({name:n,binders:bs.map(b=>b.name),used_definitions:[...used].sort(),expanded_source_result:API.canonicalAst(target),literal_result:API.canonicalAst(literal)});
 }
 const now=API.literalDeclaration(s,names[1]),old=API.literalDeclaration(p,"same_small_low110_four_six_eleven_lower_finite_exit"),bs=API.binders(now.header),cs=API.binders(old.header);
 for(let i=0;i<bs.length;i++){add("original17 caller name "+i,bs[i].name===cs[i].name);add("original17 caller type "+bs[i].name,canon(bs[i].type)===canon(cs[i].type));}
 const result=API.parseLean(now.result);
 add("entire existing242 conclusion first conjunct",result.k==="op"&&result.op==="∧"&&canon(result.a)===canon(API.parseLean(old.result)));
 add("selected finish comes from exact previous witness",s.includes("obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩ :=\n    previous.2 qFour uSix qEleven"));
 add("same finish and all prefix fields forwarded",s.includes("exact ⟨finish,afterStart,finishRoom,allFrames,laterNines,refined.1,refined.2⟩"));
 add("whole selected parent state retained",s.includes("  refine ⟨state,?_⟩\n  intro uValues"));
 function decls(t){const ms=[...t.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,i)=>({name:m[1],raw:t.slice(m.index,ms[i+1]?.index??t.indexOf("\n#check",m.index)).trim()}));}
 const sd=decls(s),pd=decls(p),r244=decls(input.source244);
 for(const n of ["row_bit","row_high","row_low","row_ng"])add("exact zero-credit row helper "+n,sd.find(x=>x.name===n)?.raw===pd.find(x=>x.name===n)?.raw);
 add("exact zero-credit isolated244 scalar helper",sd.find(x=>x.name==="low100_high000_forces_one")?.raw===r244.find(x=>x.name==="low100_high000_forces_one")?.raw);
 const upper=API.literalDeclaration(input.accepted197,"same_head_ten_upper_reflected_zero"),ub=API.binders(upper.header);
 add("accepted upper supplier has exact13 arguments",ub.length===13);
 add("accepted upper source admission joins exact full source",input.admission.status==="THREE_PASS_COMPONENT"&&input.admission.source_binding.git_blob_sha1===H.fingerprint(input.accepted197).git_blob_sha1);
 add("accepted upper supplier exact application order",s.includes("same_head_ten_upper_reflected_zero\n      P U W L k hP hU hLW hGrowP hPU hP0 room (upperAtMaximum maximum)"));
 add("accepted upper proof is not copied",!s.includes("upper_wrong_reflected_step")&&!s.includes("same_head_ten_transient_finite_positive_exit"));
 const queries=t=>t.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
 const sq=names.flatMap(n=>["#check "+n,"#print axioms "+n]),aq=names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]);
 queries(s).forEach((v,i)=>add("ordered source query "+i,v===sq[i]));queries(a).forEach((v,i)=>add("ordered audit query "+i,v===aq[i]));
 add("four source/four audit queries",queries(s).length===4&&queries(a).length===4);
 add("exact two imports242 and accepted197",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import OneEightLow111FourLowerFiniteExit","import HeadTenTransientReflectedCarries"]));
 add("audit only imports current source",JSON.stringify(a.match(/^import .*$/gm))===JSON.stringify(["import OneEightLow111FourSmallBaseFutureFilter"]));
 add("no axioms or bypass tactic",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s));
 add("no unavailable Nat.reduceEq",!/\bNat\.reduceEq\b/.test(s));
 add("no by_contra",!/\bby_contra\b/.test(s));
 add("no added A ancestor binder",bs.every(x=>x.name!=="A"));
 add("no extra next-row room premise",!s.includes("k+1<W"));
 add("actual current free incoming a/b/c are separate",s.includes("let a := carry U (L-k)\n  let b := carry T (L-k)\n  let c := carry R (L-k)"));
 add("actual outgoing reflected x/y/z are separate",s.includes("let x := carry U (L-(k+1))\n  let y := carry T (L-(k+1))\n  let z := carry R (L-(k+1))"));
 add("future current T row hT/hcT",s.includes("row_ng T L k hT kL hcT"));
 add("future current R row hR/hcR",s.includes("row_ng R L k hR kL hcR"));
 add("matched supplier same selected tuple",s.includes("same_matched_ancestor_phase_step P U W j base\n    hP room hGrowP hPU baseNine matched"));
 add("Lower phase is retained",s.includes("(LowerMismatch P W k ∧ U k+1=base)"));
 add("Upper phase retains actual reflected zero",s.includes("(UpperMismatch P W k ∧ U k=base+10 ∧ x=0)"));
 add("source whole immutable readback",input.source_readback.whole&&input.source_readback.exact&&input.source_readback.git_blob_sha1===H.fingerprint(s).git_blob_sha1);
 add("audit whole immutable readback",input.audit_readback.whole&&input.audit_readback.exact&&input.audit_readback.git_blob_sha1===H.fingerprint(a).git_blob_sha1);
 for(const n of new Set(expanded.flatMap(x=>x.used_definitions)))add("literal fully expands "+n,!new RegExp("\\b"+n+"\\b").test(a));
 const scalar=[];
 for(let base=0;base<=1;base++)for(let u=0;u<=base+10;u++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
  const phase=u===base+10?"Upper":(base===1&&u===0?"Lower":"Matched"),nextBase=phase==="Matched"?u-base:null;
  if(phase==="Matched"&&(nextBase<0||nextBase>9))continue;
  if(phase==="Upper"&&x!==0)continue;
  const t=(u+1)%10+(u+x)%10,r=t%10+(t+y)%10,q=r%10+(r+z)%10;
  const A=Math.floor((u+x)/10),B=Math.floor((t+y)/10),C=Math.floor((r+z)/10);
  if(A>1||B>1||C>1)continue;
  scalar.push({base,u,t,r,q,a:A,b:B,c:C,x,y,z,phase,nextBase,currentQ:8*base+4*A+2*B+C+2,lowAfter:[Math.floor((u+1)/10),Math.floor(t/10),Math.floor(r/10)]});
 }
 add("new scalar rows preserve a0 or actual100",scalar.every(r=>r.a===0||(r.a===1&&r.b===0&&r.c===0)));
 add("new current-Q bounds",scalar.every(r=>r.currentQ>=8*r.base+2&&r.currentQ<=8*r.base+6));
 for(const [base,q]of [[0,7],[0,8],[0,9],[1,15],[1,16],[1,17]])add("excluded local currentQ "+base+"/"+q,!scalar.some(r=>r.base===base&&r.currentQ===q));
 add("minimum successor U at most1 and low000",scalar.filter(r=>r.currentQ===8*r.base+2).every(r=>r.u<=1&&r.lowAfter.every(v=>v===0)));
 add("maximum successor low100",scalar.filter(r=>r.currentQ===8*r.base+6).every(r=>JSON.stringify(r.lowAfter)==="[1,0,0]"));
 add("maximum exact three correlated scalar forms",scalar.filter(r=>r.currentQ===8*r.base+6).every(r=>(r.u===9&&r.x===1&&r.t===0&&r.r===r.y&&r.q===2*r.y+r.z)||(r.u===10&&r.t===1+r.x&&r.r===2+2*r.x+r.y&&r.q===4+4*r.x+2*r.y+r.z)||(r.base===1&&r.u===11&&r.x===0&&r.t===3&&r.r===6+r.y&&r.q===12+2*r.y+r.z)));
 add("exact zero-credit isolated244 width helper",sd.find(x=>x.name==="inside_extended")?.raw===r244.find(x=>x.name==="inside_extended")?.raw);
 return{schema:"p196-source245-current-author-comparisons-v1",scope:"New current source/literal joins and bounded scalar sanity only; no Lean/old-suite execution.",rows,total:rows.length,passed:rows.filter(r=>r.pass).length,failures:rows.filter(r=>!r.pass),expanded,scalar:{qualification:"Local compatibility sanity under the accepted upper-reflected cut; not global realizability or a native theorem check.",rows:scalar}};
}