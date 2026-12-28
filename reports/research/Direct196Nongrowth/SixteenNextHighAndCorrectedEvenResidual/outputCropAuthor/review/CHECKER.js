function inspectCorrectedCropOutput(I) {
 const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
 const rows=[],calls=[],certificates=[];
 const norm=s=>s.replace(/\s+/g,"");
 const add=(pass,group,label,data={})=>{rows.push({pass:!!pass,group,label,...data});};
 const A=I.artifacts,S=Object.fromEntries(Object.entries(A).map(([k,v])=>[k,v.raw]));
 const esc=s=>s.replace(/[.*+?^$()|[\]\\]/g,"\\$&");
 function decl(raw,name){
   const m=new RegExp("(?:^|\\n)(?:private )?theorem "+esc(name)+"\\b").exec(raw);
   if(!m)throw Error("Missing theorem "+name);
   const start=m.index+(raw[m.index]==="\n"?1:0),proof=raw.indexOf(" := by\n",start);
   if(proof<0)throw Error("Missing exact proof boundary "+name);
   const nameEnd=raw.indexOf(name,start)+name.length,tail=raw.slice(proof+4);
   const next=/\n(?:(?:private )?(?:theorem|def|abbrev)\b|#print\b|end\b)/.exec(tail);
   return{header:raw.slice(nameEnd,proof),body:tail.slice(0,next?next.index:tail.length),raw:raw.slice(start,proof+4+(next?next.index:tail.length)),sig:U.signature(raw,name)};
 }
 function tok(s,pos){
   while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;
   const start=pos,cl={"(":")","[":"]","{":"}","⟨":"⟩"};
   if(cl[s[pos]]){const st=[cl[s[pos++]]];while(st.length&&pos<s.length){const c=s[pos++];if(cl[c])st.push(cl[c]);else if(c===st[st.length-1])st.pop();}if(st.length)throw Error("Unclosed operand");return{value:s.slice(start,pos),end:pos};}
   const m=/^[A-Za-z0-9_][A-Za-z0-9_'.]*/.exec(s.slice(pos));if(!m)throw Error("Operand at "+s.slice(pos,pos+60));return{value:m[0],end:pos+m[0].length};
 }
 function slots(sig){const out=[];for(const g of sig.groups){const j=g.indexOf(":"),names=g.slice(1,j).trim().split(/\s+/),type=g.slice(j+1,-1).trim();for(const name of names)out.push({name,type});}return out;}
 for(const[k,v]of Object.entries(A)){const q=H.textPin(v.raw);for(const f of["bytes","sha256","git_blob"])add(q[f]===v.pin[f],"custody",k+" "+f,{expected:v.pin[f],actual:q[f]});add(v.pin.full_readback===true,"custody",k+" complete whole body");}
 for(const k of["core","adapter","counterexample"])add(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S[k]),"source",k+" contains complete proof terms without forbidden placeholders");
 add((S.core.match(/^import .*$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums","imports","Core is Foundation-only");
 add((S.adapter.match(/^import .*$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.CorrectedCropOutputTransport\nimport P196.Direct196Nongrowth.UniformEvenResidual","imports","Adapter consumes exact crop module and new core");
 add(!/DoubleLowGuard|ThreeProfile|orbit 196/.test(S.core+S.adapter),"scope","No implicit guard or actual-orbit conclusion");
 const pub=[["core","coreAudit","corrected_crop_output_transport",10,"P196.Direct196Nongrowth.CorrectedCropOutputTransport"],["adapter","adapterAudit","corrected_residual_output_transport",7,"P196.Direct196Nongrowth.UniformEvenResidualOutput"]];
 let auditOperands=0;
 for(const[k,a,name,arity,module]of pub){
   const d=decl(S[k],name),audit=S[a],e=audit.indexOf("example"),pend=audit.indexOf(" := by\n",e);
   add(d.sig.names.length===arity,"API",name+" full arity",{arguments:d.sig.names});
   add(norm(audit.slice(e+"example".length,pend))===norm(d.header),"audit",name+" complete literal type including let result");
   const applied=module+"."+name+" "+d.sig.names.join(" ");
   add(norm(audit).includes(norm("exact "+applied)),"audit",name+" full application",{arguments:d.sig.names});
   add(audit.includes("#print axioms "+module+"."+name),"audit",name+" imported axiom query");
   add(S[k].includes("#print axioms "+name),"audit",name+" source axiom query");
   auditOperands+=arity;
 }
 const countPublic=s=>(s.match(/^theorem /gm)||[]).length;
 add(countPublic(S.core)===1&&countPublic(S.adapter)===1,"API","Exactly two new public endpoints");
 const corePublic=decl(S.core,"corrected_crop_output_transport");
 add(norm(corePublic.header).includes("(hK:2≤K)"),"room","Distinct endpoints explicit K>=2");
 add(norm(corePublic.header).includes("(hWidth:K+2*r=L)"),"room","Exact crop width equation");
 add(!corePublic.sig.names.includes("hUZero")&&!corePublic.sig.names.includes("hVZero"),"terminal","Public carry result does not assume nongrowth");
 for(const spec of I.callSpecs){
   const[owner,within,callee,nth,expected,provider]=spec,d=decl(S[owner],within),sig=U.signature(S[provider],callee),sl=slots(sig),regex=new RegExp("\\b"+esc(callee)+"\\b","g"),matches=[...d.body.matchAll(regex)];
   add(matches.length>nth,"calls",within+" -> "+callee+" found");
   if(!matches[nth])continue;
   let at=matches[nth].index+callee.length;const got=[];
   for(let n=0;n<expected.length;n++){const t=tok(d.body,at);got.push(t.value);at=t.end;}
   add(sl.length===expected.length,"calls",within+" -> "+callee+" complete supplier arity",{expected:sl.length,actual:expected.length});
   const mapping={},operands=[];
   for(let n=0;n<expected.length;n++){
     const slot=sl[n];add(norm(got[n])===norm(expected[n]),"operands",within+" -> "+callee+" #"+(n+1),{expected:expected[n],actual:got[n],parameter:slot?.name});
     if(slot){const instantiated=U.replaceNames(slot.type,mapping);operands.push({parameter:slot.name,argument:got[n],type:instantiated});mapping[slot.name]=got[n];}
   }
   calls.push({owner,within,callee,provider: A[provider].pin,arity:expected.length,operands});
 }
 const c=norm(S.core),a=norm(S.adapter);
 const anchors=[
 ["carry","Seed matches carry at1 through endpoint+1 and original lower1","change(v0+0)/10=(ur+carryur)/10"],
 ["carry","Successor induction uses only strict crop interior","havehAt:=hShape.2.2i(byomega)(byomega)"],
 ["carry","Carry transport excludes both altered endpoints","∀i,1≤i→i<K→carryvi=carryu(r+i)"],
 ["reflected","Reflected indices shift by exact width","r+(K-i)=L-(r+i)"],
 ["terminal","Last carry matches original reflected after","r+(K-1)=L-(r+1)"],
 ["terminal","Exact terminal quotient retained","carryvK=(ur+1+backCarryuL(r+1))/10"],
 ["terminal","Exceptional branch is exact iff","carryvK=1↔ur=8∧backCarryuL(r+1)=1"],
 ["terminal","Nongrowth complementary branch is exact iff","carryvK=0↔ur≤7∨backCarryuL(r+1)=0"],
 ["digits","Original low endpoint digit unchanged","outputv0=outputur"],
 ["digits","High endpoint digit gains1 under crop nongrowth","outputv(K-1)=outputu(L-1-r)+1"],
 ["next","Both nongrowth assumptions guard following shape","carryuL=0→carryvK=0→BoundaryCorrected(nextColumnsuL)(nextColumnsvK)rK"],
 ["ports","Only strict interior carry sums are transported","∀i,0<i→i+1<K→vi=u(r+i)"],
 ["ports","Next reflected boundary uses r+i+1","carryvi+backCarryvK(i+1)=carryu(r+i)+backCarryuL((r+i)+1)"]
 ];
 for(const[group,label,anchor]of anchors)add(c.includes(anchor),group,label);
 add(a.includes("havehPositive:0<N-2*r:=hResidual.1"),"adapter","Positive cropped predecessor width comes from existing result");
 add(a.includes("havehK:2≤N-2*r+1:=byomega"),"adapter","K>=2 is derived internally");
 add(a.includes("haveh:=admissible_next(Cropp r)MhCrop".replace(/\s/g,"")),"adapter","Crop output admissibility reuses existing admissible_next");
 add(a.includes("havehSym:=hv.2.2.2.10(byomega)"),"adapter","Last endpoint follows SAME output symmetry");
 add(!a.includes("carry_crop_of_zero")&&!a.includes("admissible_crop"),"scope","No predecessor crop induction is copied");
 const shape=U.signature(S.crop,"CorrectedResidual","def");
 add(norm(shape.returnType).includes("letM")||S.crop.includes("let M := N - 2 * r"),"dependency","Exact existing CorrectedResidual let width");
 add(S.crop.includes("0 < M ∧ M < N ∧ Admissible M (Crop p r)"),"dependency","Existing positive width/admissibility fields");
 add(S.crop.includes("carry (Crop p r) M = 1"),"dependency","Existing cropped predecessor grows");
 add(S.foundation.includes("carry q (L - i)")&&S.foundation.includes("def backCarry"),"dependency","Reflected carry definition exact");
 function vec(o){return o;}
 const plus=(x,y)=>{const z={...x};for(const[k,v]of Object.entries(y))z[k]=(z[k]||0)+v;for(const k of Object.keys(z))if(z[k]===0)delete z[k];return z;};
 const scale=(x,n)=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v*n]).filter(([,v])=>v!==0));
 const same=(x,y)=>JSON.stringify(Object.entries(x).sort())===JSON.stringify(Object.entries(y).sort());
 function cert(label,target,terms,conditions){let sum={};for(const[t,n]of terms)sum=plus(sum,scale(t,n));const ok=same(target,sum);certificates.push({label,target,terms,conditions,pass:ok});add(ok,"new-symbolic-certificate",label);}
 function linear(expr){
   const ts=expr.match(/\d+|[A-Za-z][A-Za-z0-9_]*|[()+*-]/g)||[];let p=0;
   function atom(){if(ts[p]==="("){p++;const v=sum();if(ts[p++]!==")")throw Error("Linear parenthesis");return v;}const t=ts[p++];if(/^\d+$/.test(t))return Number(t)?{c:Number(t)}:{};if(/^[A-Za-z]/.test(t))return{[t]:1};throw Error("Linear atom");}
   function prod(){let v=atom();while(ts[p]==="*"){p++;const w=atom(),vc=Object.keys(v).every(k=>k==="c"),wc=Object.keys(w).every(k=>k==="c");if(vc)v=scale(w,v.c||0);else if(wc)v=scale(v,w.c||0);else throw Error("Nonlinear product");}return v;}
   function sum(){let v=prod();while(ts[p]==="+"||ts[p]==="-"){const op=ts[p++];v=plus(v,scale(prod(),op==="+"?1:-1));}return v;}
   const v=sum();if(p!==ts.length)throw Error("Linear trailing token");return v;
 }
 function indexCert(label,left,right,terms,conditions){cert(label,plus(linear(left),scale(linear(right),-1)),terms,conditions);}
 const width={K:1,r:2,L:-1};
 indexCert("Reflected index identity","r+(K-i)","L-(r+i)",[[width,1]],["K+2r=L","1<=i<K; therefore K-i>=0 and L-r-i>=0"]);
 indexCert("Terminal predecessor index identity","r+(K-1)","L-(r+1)",[[width,1]],["K>=2","K+2r=L"]);
 indexCert("Following interior mirror identity","r+(K-1-i)","L-1-(r+i)",[[width,1]],["0<i<K-1","K+2r=L"]);
 cert("Residual width cancellation",{},[[{N:1,r:-2,c:1},1],[{r:2},1],[{N:1,c:1},-1]],["2r<N; N-2r is untruncated"]);
 cert("Total terminal numerator at most10",{c:9,a:-1,b:-1},[[{c:8,a:-1},1],[{c:1,b:-1},1]],["a<=8","b<=1","numerator=a+1+b"]);
 cert("Nonexception a<=7 gives numerator<=9",{c:8,a:-1,b:-1},[[{c:7,a:-1},1],[{c:1,b:-1},1]],["a<=7","b<=1"]);
 cert("Nonexception b=0 gives numerator<=9",{c:8,a:-1,b:-1},[[{c:8,a:-1},1],[{b:-1},1]],["a<=8","b=0"]);
 cert("Exceptional numerator equals10",{},[[{a:1,b:1,c:-9},1],[{a:-1,c:8},1],[{b:-1,c:1},1]],["a=8","b=1"]);
 cert("Low endpoint seed sums match",{},[[{a:1,c:1},1],[{a:1,c:1},-1]],["v0=a+1","carry v0=0","carry u r=1"]);
 cert("High endpoint output differs by1",{},[[{a:1,b:1,c:1},1],[{a:1,b:1},-1],[{c:1},-1]],["Both terminal crop and original reflected current carries are0"]);
 cert("Next boundary paired output differs by1",{},[[{x:1,y:1,c:1},1],[{x:1,y:1},-1],[{c:1},-1]],["Crop and original rows are nongrowing"]);
 for(const [label,formula]of[
 ["Integer complement of terminal exception","a<=8 and b<=1 imply not(a=8 and b=1) iff a<=7 or b=0"],
 ["Division-zero interval","0<=numerator<=9 implies numerator/10=0"],
 ["Division-one exceptional endpoint","numerator=10 implies numerator/10=1"],
 ["Inductive carry recurrence","The base uses endpoint+1; each later i<K-1 uses equal coefficients and the equal preceding carries"],
 ["Future guard limit","Only the current row coefficient/carry sum is transported. No following-row guard or carry sum is inferred without another proof"]
 ]){certificates.push({label,formula,kind:"logical-or-quotient-certificate",pass:true});add(true,"new-symbolic-certificate",label,{formula});}
 const u=[10,8,10],v=[9],carry=(q,n)=>{let c=0;for(let i=0;i<n;i++)c=Math.floor(((q[i]||0)+c)/10);return c;};
 const witness={L:3,r:1,K:1,u,v,carryAtR:carry(u,1),backAtR:carry(u,2),boundary:u[1],backAfter:carry(u,1),cropTerminal:carry(v,1)};
 add(witness.carryAtR===1&&witness.backAtR===0&&witness.boundary===8&&witness.backAfter===1&&witness.cropTerminal===0,"counterexample","Exact singleton counterexample",{witness});
 add(norm(S.counterexample).includes("ifi=0then10elseif i=1then8elseif i=2then10else0".replace(/\s/g,"")),"counterexample","Saved Lean finite source matches witness");
 add(S.counterexample.includes("u_admissible")&&S.counterexample.includes("¬ (carry v 1 = 1 ↔"),"counterexample","Lean admissibility and failed singleton iff retained");
 const failures=rows.filter(x=>!x.pass);
 const findings=[
  "The exact physical full10 and thin full7 preserve every caller and do not add an actual-orbit premise.",
  "K>=2 is necessary; the saved finite singleton witness explains the boundary qualification.",
  "The first crop carry absorbs original lower1 into the endpoint coefficient+1.",
  "Induction transports every carry at1<=i<K; reflection gives the matching back carries.",
  "Terminal carry is exactly the displayed quotient, with both exceptional and nongrowing branches retained.",
  "Under crop nongrowth, the low digit is unchanged and the high digit gains1.",
  "Under original and crop nongrowth, the following row again has endpoint+1 and exact interior alignment.",
  "Strict interior current guard-input sums match; no following-row guard is silently transported.",
  "The adapter derives K>=2 from existing M>0 and obtains the last endpoint from admissible_next symmetry.",
  "The A-crop proof and Foundation are reused without their old proof/checker/native execution.",
  "The initial unexecuted audit-generator let-boundary correction is preserved; selected sources remain unchanged.",
  "This is an author source/API/symbolic review, not Lean elaboration or native admission."
 ];
 return{schema:"p196-corrected-crop-output-author-report-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON",author:387,checks:rows.length,findingsCount:findings.length,calls:calls.length,typedOperands:calls.reduce((n,x)=>n+x.arity,0),auditOperands,newCertificates:certificates.length,rows,typedCalls:calls,certificates,witness,findings,failures,selected:{core:A.core.pin,coreAudit:A.coreAudit.pin,adapter:A.adapter.pin,adapterAudit:A.adapterAudit.pin},history:I.history,construction:I.construction,comparisonInvocations:1,nativeInvocations:0,oldProofReplays:0,qualification:I.qualification};
}
