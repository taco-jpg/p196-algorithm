function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],bindings=[],certificates=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,certificates};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw),p={git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};for(const k of Object.keys(p))check(name+" "+k,p[k]===a.pin[k]);}
 for(const[k,a]of Object.entries(O))exact(k,a);
 for(const k of["parentSource","parentAudit","parentComplete","parentAuthor","parentGuardedComplete","parentUniformPeer","parentUniformPeerComplete","foundation"])exact(k,I[k]);
 const E=JSON.parse(O.edits.raw);
 check("whole parent source forward",I.parentSource.raw.slice(0,-E.oldEnd.length)+E.newEnd===O.source.raw);
 check("whole parent source inverse",O.source.raw.slice(0,-E.newEnd.length)+E.oldEnd===I.parentSource.raw);
 check("whole parent audit forward",I.parentAudit.raw+E.auditSuffix===O.audit.raw);
 check("whole parent audit inverse",O.audit.raw.slice(0,-E.auditSuffix.length)===I.parentAudit.raw);
 bind("same exact imports",O.source.raw.split("\n").filter(x=>x.startsWith("import ")).join("\n"),I.parentSource.raw.split("\n").filter(x=>x.startsWith("import ")).join("\n"));
 const pd=P.decl(O.source.raw,"theorem "+I.pointName),gd=P.decl(O.source.raw,"theorem "+I.globalName),old=P.decl(I.parentSource.raw,"theorem global_not_nine_fifteen_nine_guarded_exit_upper");
 bind("full9 header",pd.header,I.pieces.pointHeader);bind("full9 body",pd.body,I.pieces.pointProof);
 bind("full8 header",gd.header,I.pieces.globalHeader);bind("full8 body",gd.body,I.pieces.globalProof);
 check("full9 caller order",pd.names.join(",")===I.pointArguments.join(","));
 check("full8 caller order",gd.names.join(",")===I.globalArguments.join(","));
 bind("full9 original phase premise",pd.groups.find(x=>x.names.includes("hInitial")).type,"p 3=9*backCarry p N 3");
 bind("full9 same first-exit premise",pd.groups.find(x=>x.names.includes("hExit")).type,"UniformNineIncomingExitAt p u N j");
 bind("full9 whole transition callback",pd.groups.find(x=>x.names.includes("hMap")).type,"∀ i,i<N+1→nextColumns p N i=u i");
 check("no scalar phase or new guard premise",!pd.names.some(n=>["hEven","hOdd","hGuard","hUBackNext","hPhase","hExtraRoom"].includes(n)));
 function defBody(s,name){const a=s.indexOf("def "+name+" "),b=s.indexOf(":=",a),e=s.indexOf("\n\n",b);if(a<0||b<0)throw Error("definition "+name);return s.slice(b+2,e<0?undefined:e).trim();}
 bind("new parity definition exact",defBody(O.source.raw,"UniformNineIncomingParity"),defBody(I.pieces.definition+"\n","UniformNineIncomingParity"));
 const exitFields=P.spine(P.prop(defBody(I.parentSource.raw,"UniformNineIncomingExitAt")));
 check("old first-exit10 groups",exitFields.length===10);
 bind("first-exit origin4",exitFields[0].raw,"4≤j");bind("first-exit same strict room",exitFields[1].raw,"j+1<N");
 bind("current matched inlet",exitFields[6].raw,"ZeroNineIncomingAt p N j");
 const z=P.spine(P.prop(defBody(I.parentSource.raw,"ZeroNineIncomingAt")));
 check("two matched inlet fields",z.length===2);bind("matched lower equality",z[1].raw,"carry p k=backCarry p N(k-1)");
 const strip=exitFields[7];check("strip forall",strip.kind==="forall");let sb=strip.body;
 bind("strip lower range",sb.left.raw,"4≤k");sb=sb.right;bind("strip strict exit range",sb.left.raw,"k<j");sb=sb.right;
 const sf=P.spine(sb);check("four strip fields",sf.length===4);bind("strip output9",sf[0].raw,"u k=9");bind("strip same incoming inlet",sf[3].raw,"ZeroNineIncomingAt p N k");
 const parity=P.prop(defBody(O.source.raw,"UniformNineIncomingParity"));
 check("parity forall plus exhaustive disjunction",parity.kind==="and"&&parity.left.kind==="forall"&&parity.right.kind==="or");
 bind("all-index phase equation",parity.left.raw,"∀ k,4≤k→k≤j→p(k-1)=9*(k%2)+9*backCarry p N(k-1)");
 const ev=P.spine(parity.right.left),od=P.spine(parity.right.right),ze=P.spine(exitFields[8].right),ne=P.spine(exitFields[9].right);
 check("even9 odd3 exact fields",ev.length===9&&od.length===3&&ze.length===8&&ne.length===2);
 bind("even complement",ev[0].raw,"j%2=0");bind("odd complement",od[0].raw,"j%2=1");
 for(let k=0;k<ze.length;k++)bind("whole existing even exit field"+k,ev[k+1].raw,ze[k].raw);
 for(let k=0;k<ne.length;k++)bind("whole existing odd free-phase field"+k,od[k+1].raw,ne[k].raw);
 const inc=P.prop(defBody(I.parentSource.raw,"NineIncoming"));
 bind("same canonical incoming initial projection",P.project(inc,[2,1,1]).raw,"p 3=9*backCarry p N 3");
 function branch(result){const p=P.prop(result);check("same outer shape",p.kind==="and"&&p.right.kind==="exists");
 bind("same head",p.left.raw,"ExistingHeadRefinement t ell W d e g");bind("same pL witnesses",p.right.binders,"(p:Nat→Nat)(L:Nat)");
 bind("same whole earlier history",p.right.body.left.raw,"EarlierHistory t W g p L");
 let x=p.right.body.right;for(const g of["columnSum g W 0=11","carry (columnSum p L) L=0","carry (T (columnSum p L) L) L=0","carry (R (columnSum p L) L) L=0","columnSum g W 1=2","columnSum p L 2=15"]){check("same actual arrow",x.kind==="arrow");bind("same actual guard "+g,x.left.raw,g);x=x.right;}return x;}
 const ob=branch(old.result),nb=branch(gd.result);bind("same original8 domain",gd.domain,old.domain);bind("whole old branch grouped",nb.left.raw,ob.raw);
 const oa=ob.right,na=nb.right;bind("same U3nine restriction",na.left.raw,oa.left.raw);bind("same incoming aNj",na.right.binders,oa.right.binders);
 check("whole witness result plus parity",na.right.body.kind==="and");
 bind("whole old witness result literal",na.right.body.left.raw,oa.right.body.raw);
 bind("new parity on exact same words",na.right.body.right.raw,"UniformNineIncomingParity (columnSum a N)(columnSum p L) N j");
 check("only original8 and inherited room",gd.names.length===8&&!gd.names.includes("hParity"));
 const f=I.foundation.raw,ng=P.decl(f,"theorem next_column_overflow_interior"),ca=P.decl(f,"theorem canonical_admissible");
 check("existing growing full7",ng.names.length===7);check("canonical full4",ca.names.length===4);
 bind("growing positive room",ng.groups.find(x=>x.names.includes("hi0")).type,"0<i");
 bind("growing strict room",ng.groups.find(x=>x.names.includes("hi")).type,"i<L");
 bind("growing entire symmetry",ng.groups.find(x=>x.names.includes("hs")).type,"∀ j,j<L→q j=q(L-1-j)");
 bind("growing clock",ng.groups.find(x=>x.names.includes("hc")).type,"carry q L=1");
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 function call(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" operand"+k,a.out[k],v));return a.after;}
 call("point Foundation growing7",pd.body,"next_column_overflow_interior",["p","N","(k-1)","(by omega)","(by omega)","hp.2.2.2.1","hGrow"]);
 call("same callback2",pd.body,"hMap",["(k-1)","(by omega)"],pd.body.indexOf("rw [hMap"));
 call("strict induction4",pd.body,"ih",["(k-1)","(by omega)","(by omega)","(by omega)"],pd.body.indexOf("have hPrevious :="));
 call("previous matched3",pd.body,"hMatched",["(k-1)","(by omega)","(by omega)"],pd.body.indexOf("have hBefore :="));
 call("current matched3",pd.body,"hMatched",["k","hk","hkj"],pd.body.indexOf("have hCurrent :="));
 call("strip initial3",pd.body,"hStrip",["k","hk","(by omega)"],pd.body.indexOf("exact (hStrip"));
 call("strip previous3",pd.body,"hStrip",["(k-1)","(by omega)","(by omega)"],pd.body.indexOf("have hNineAt :="));
 call("exit phase3",pd.body,"hPhase",["j","hFour","(Nat.le_refl j)"],pd.body.indexOf("have hAtPhase :="));
 call("zero-base consequence1",pd.body,"hZero",["hPreviousZero"],pd.body.indexOf("exact Or.inl"));
 call("nine-base consequence1",pd.body,"hNine",["hPreviousNine"],pd.body.indexOf("exact Or.inr"));
 call("actual whole parent8",gd.body,"global_not_nine_fifteen_nine_guarded_exit_upper",I.globalArguments);
 call("same branch6",gd.body,"hBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen"],gd.body.indexOf("have hOld :="));
 call("same chosen exit1",gd.body,"hOld.2",["hNine"],gd.body.indexOf("obtain ⟨a"));
 call("actual incoming canonical4",gd.body,"NormalizationBridge.canonical_admissible",["(orbit 196 (t-7))","a","N","ha"]);
 call("actual parity9",gd.body,I.pointName,["(columnSum a N)","(columnSum p L)","N","j","haAdm","hGrow","hMap","hInitial","hExit"]);
 for(const t of["induction k using Nat.strongRecOn with","by_cases hStart : k = 4","rw [hPreviousIndex] at hPrevious","simpa only [hPreviousIndex] using hBefore.2","rw [hPreviousIndex, hNextIndex, hBackIndex] at hGrowth","rw [hMap (k - 1) (by omega), hNineAt, hBeforeLow, hCurrent.2] at hGrowth","k % 2 + (k - 1) % 2 = 1","exact Or.inl ⟨hEven, hZero hPreviousZero⟩","exact Or.inr ⟨hOdd, hNine hPreviousNine⟩"])check("proof structure "+t,nf(pd.body).includes(nf(t)));
 for(const t of["refine ⟨hOld, ?_⟩","obtain ⟨a, N, j, hWhole⟩ := hOld.2 hNine","hIncoming.2.1.1","exact ⟨a, N, j, ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩, hParity⟩"])check("SAME witness composition "+t,nf(gd.body).includes(nf(t)));
 function norm(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 function add(a,b,k=1){const o={...a};for(const[n,v]of Object.entries(b))o[n]=(o[n]||0)+k*v;return norm(o);}
 function scale(a,k){return norm(Object.fromEntries(Object.entries(a).map(([n,v])=>[n,k*v])));}
 function linear(name,target,equations,weights){let r={};for(let k=0;k<equations.length;k++)r=add(r,equations[k],weights[k]);const residue=add(r,target,-1);check(name,Object.keys(residue).length===0);certificates.push({name,method:"unbounded exact linear combination",target,equations,weights,residue});}
 const growth={c:9,B:9,H:9,P:-1,Previous:-1},previous={Previous:1,r:-9,H:-9},adjacent={q:1,r:1,c:-1};
 linear("alternating phase identity",{P:1,q:-9,B:-9},[growth,previous,adjacent],[-1,-1,-9]);
 linear("even inlet identity",{P:1,B:-9},[{P:1,q:-9,B:-9},{q:1}], [1,9]);
 linear("odd inlet identity",{P:1,c:-9,B:-9},[{P:1,q:-9,B:-9},{q:1,c:-1}],[1,9]);
 const k={c:5,a:1},j=add(k,{b:1}),N=add(j,{c:2,cRoom:1});
 function same(name,l,r){linear(name,{},[add(l,r,-1)],[1]);}
 function nonneg(name,e){const ok=Object.values(norm(e)).every(v=>v>=0);check(name,ok);certificates.push({name,method:"nonnegative Nat slack certificate",coordinates:"k=5+a,j=k+b,N=j+2+cRoom; all slacks Nat",expression:norm(e)});}
 same("predecessor twice index",add(k,{c:-2}),add(add(k,{c:-1}),{c:-1}));
 same("next predecessor index",add(add(k,{c:-1}),{c:1}),k);
 same("reflected predecessor index",add(add(N,add(k,{c:-1}),-1),{c:1}),add(N,add(k,{c:-2}),-1));
 nonneg("previous index at least4",add(k,{c:-5}));
 nonneg("previous index below j",add(j,k,-1));
 nonneg("previous index positive",add(k,{c:-2}));
 nonneg("previous index below N",add(N,k,-1));
 nonneg("reflection index is natural",add(N,k,-1));
 for(const r of[0,1]){const a={z:2,c:r},next=add(a,{c:1}),quotient=r===0?{z:1}:{z:1,c:1},rem=1-r;same("adjacent parity quotient branch"+r,next,add(scale(quotient,2),{c:rem}));check("adjacent parity complement"+r,r+rem===1);certificates.push({name:"adjacent parity complement"+r,method:"two exhaustive Euclidean remainder cases; quotient remains arbitrary",previousRemainder:r,nextRemainder:rem,sum:r+rem});}
 check("initial index4",4-1===3&&4%2===0);certificates.push({name:"initial phase",index:4,previous:3,remainder:0});
 const firstAudit=P.decl(E.auditSuffix,"example"),secondStart=E.auditSuffix.indexOf("example",E.auditSuffix.indexOf("example")+7),secondAudit=P.decl(E.auditSuffix.slice(secondStart),"example");
 bind("point full audit domain",firstAudit.domain,pd.domain);bind("point full audit result",firstAudit.result,pd.result);
 call("point audit9",firstAudit.body,I.namespace+"."+I.pointName,I.pointArguments);
 bind("actual full audit domain",secondAudit.domain,gd.domain);bind("actual full audit result",secondAudit.result,gd.result);
 call("actual audit8",secondAudit.body,I.namespace+"."+I.globalName,I.globalArguments);
 check("no proof escape",! /\b(?:sorry|admit|native_decide|run_tac)\b/.test(E.newEnd));
 check("no new unavailable find",! /Nat\.find/.test(E.newEnd));
 check("no classifier enumeration",! /\b(?:interval_cases|fin_cases)\b/.test(E.newEnd));
 return {schema:"uniform-exit-parity-author-v1",status:"PASS_UNIFORM_EXIT_PARITY_SOURCE_ONLY_UNCOMPILED",checks:checks.length,typedBindings:bindings.length,certificates,results:checks,bindings,source:O.source.pin,audit:O.audit.pin,fullArities:[9,8],sourceConstructions:1,successfulComparisons:1,nativeInvocations:0,oldClassifiersReplayed:0,qualification:I.qualification};
}