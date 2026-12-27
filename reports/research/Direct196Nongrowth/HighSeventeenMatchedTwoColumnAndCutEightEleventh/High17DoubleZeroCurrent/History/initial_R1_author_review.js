function reviewHigh17DoubleZero(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[];const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 for(const f of input.files)U.exactPin(f.raw,f.pin,f.role);
 const by=role=>input.files.find(f=>f.role===role).raw;
 const g=by("generic"),ga=by("generic_audit"),a=by("actual"),aa=by("actual_audit");
 const gi=input.generic_build,ai=input.actual_build;
 for(const [kind,src,au,b,arity]of [["generic",g,ga,gi,8],["actual",a,aa,ai,7]]){
  const insertion="\n"+b.helpers+"\n"+b.declaration+"\n\n#print axioms "+b.endpoint+"\n";
  ok(src.replace(insertion,"")===b.parentSource.raw,kind+" complete source inverse");
  ok(au.startsWith(b.parentAudit.raw),kind+" complete parent audit retained");
  const sig=U.signature(src,b.endpoint);
  ok(sig.names.length===arity,kind+" exact full arity");
  ok(au.includes("exact "+b.module+"."+b.endpoint+" "+sig.names.join(" ")),kind+" fully applied imported audit");
  ok(!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(src.replace(/^#print axioms.*$/gm,"")),kind+" no escape");
  ok(!/\\bby_contra\\b/.test(src)&&src.includes("apply Classical.byContradiction"),kind+" explicit contradiction term availability");
  const prior=kind==="generic"?"high_seventeen_zero_forward_guard_profiles":"actual_high_seventeen_zero_guard_profiles";
  ok(U.decl(src,prior)===U.decl(b.parentSource.raw,prior),kind+" literal prior public theorem");
 }
 const gs=U.signature(g,gi.endpoint),as=U.signature(a,ai.endpoint);
 ok(JSON.stringify(gs.names)===JSON.stringify(["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9"]),"generic exact eight input names");
 ok(JSON.stringify(as.names)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]),"actual original seven callers");
 ok(gs.binderText.includes("12≤L"),"generic room12 explicit");
 ok(as.binderText.includes("9≤W")&&!as.binderText.includes("Guard"),"actual room9 and no guard caller");
 ok(as.returnType.includes("Palindrome (orbit 196 (t+7)) →"),"same original future palindrome");
 ok(as.returnType.includes("columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →"),"same three coefficients conclusion-side");
 ok(gs.returnType.includes("iterPairs f L 7=(N+1,s)")&&as.returnType.includes("iterPairs ff W 7=(N+1,s)"),"whole actual iterate retained");
 for(const i of[7,8,10])ok(gs.returnType.includes("DoubleLowGuard (s "+i+")"),"same generic guard "+i);
 ok(!gs.returnType.includes("DoubleLowGuard (s 9)")&&!gs.returnType.includes("DoubleLowGuard (s 11)"),"no extra ninth or eleventh guard");
 ok(a.includes("(columnSum f W) W hAdm hRoom12 hPrefix hF7 hF8 hF9"),"all eight physical arguments supplied");
 ok(a.includes("(hGuards 7 (by omega)) (hGuards 8 (by omega)) (hGuards 10 (by omega))"),"same actual transport supplies all guards");
 for(const n of["nongrowing_columns_congr","actual_seven_step_guards"])ok(U.decl(a,n)===U.decl(ai.parentSource.raw,n),"literal complete "+n);
 for(const w of[9,10,11])ok(a.includes("W="+w),"width "+w+" excluded internally");
 const d10=[];
 for(let x=8;x<=9;x++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++){
  const low=Math.floor((x+1)/10),u=2*x+1+db-10*low;
  if(x+db<=9&&u>=0&&u+ub<=9)d10.push({d10:x,dback11:db,u10:u,uback11:ub});
 }
 ok(JSON.stringify(d10)===JSON.stringify([{d10:9,dback11:0,u10:9,uback11:0}]),"bounded tenth-column affine equations force unique ports");
 const d11=[];
 for(let x=0;x<=9;x++)for(let db=0;db<=1;db++){
  const low=Math.floor((x+1)/10),u=2*x+1+db-10*low;
  if(x+db<=9&&u>=0&&u<=4)d11.push({d11:x,dback12:db,u11:u});
 }
 ok(d11.length>0&&d11.every(x=>x.d11<=1),"bounded eleventh-column affine equations force d11 at most1");
 const f10=[];
 for(let f=0;f<=18;f++)for(let fb=0;fb<=1;fb++)for(let ab=0;ab<=1;ab++)for(let eb=0;eb<=1;eb++){
  const bf=Math.floor((f+fb)/10),av=f%10+bf,ba=Math.floor((av+ab)/10),ev=av%10+ba,be=Math.floor((ev+eb)/10),dv=ev%10+8+be;
  if(dv===9)f10.push({f10:f,fback11:fb,a10:av,aback11:ab,e10:ev,eback11:eb});
 }
 const set=k=>[...new Set(f10.map(x=>x[k]))].sort((x,y)=>x-y);
 ok(JSON.stringify(set("f10"))==="[1,9,10,18]","growing tenth-column equations give four possibilities");
 ok(JSON.stringify(set("a10"))==="[1,9,10]","intermediate tenth-column values");
 ok(JSON.stringify(set("e10"))==="[1,10]","last growing tenth-column values");
 ok(JSON.stringify([...new Set(f10.filter(x=>x.a10!==1).map(x=>x.f10))].sort((x,y)=>x-y))==="[9,18]","excluding a10 one leaves exact stated f10 cases");
 ok(g.includes("have hE11Positive : 1≤e 11")&&g.includes("have hEOut11Zero : output e 11=0")&&g.includes("have hEBack11Zero : backCarry e (L+2) 11=0"),"Lean contradiction excludes a10 one");
 return {schema:"p196-high17-double-zero-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:7,findings_detail:["Both complete prior public theorems and audits are retained.","The physical endpoint has exactly eight callers.","The actual endpoint retains exactly seven callers and derives width12 internally.","Only the SAME guards7/8/10 are used.","The d10 and d11 interval implications match the written Lean equations.","The growing-column possibilities agree with the final disjunction.","No compiler result or global P196 resolution is claimed."],interval_traces:{d10,d11,f10},source_pins:{generic:H.textPin(g),actual:H.textPin(a)},native:0,global_conclusion:false};
}
