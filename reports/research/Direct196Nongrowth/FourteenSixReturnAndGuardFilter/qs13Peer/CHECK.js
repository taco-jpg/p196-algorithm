const {H,U}=new Function(input.records.utilities.raw+"return {H,U};")();
const checks=[],math=[],calls=[],norm=s=>s.replace(/\s+/g,"").replace(/：/g,":");
function ok(v,label,detail){if(!v)throw Error(label+(detail===undefined?"":" :: "+JSON.stringify(detail)));checks.push({label,pass:true,...(detail===undefined?{}:{detail})});}
function eq(a,b,label){ok(JSON.stringify(a)===JSON.stringify(b),label);}
for(const [k,r]of Object.entries(input.records)){const pin=H.textPin(r.raw);eq(pin,r.pin,"input exact pin "+k);}
const source=input.records.source.raw,audit=input.records.audit.raw,donor=input.records.donor.raw,foundation=input.records.foundation.raw;
const metadata=JSON.parse(input.records.metadata.raw),author=JSON.parse(input.records.author_report.raw),authorRepro=JSON.parse(input.records.author_reproduction.raw);
const authorRun=JSON.parse(input.records.author_execution.raw),donorPeer=JSON.parse(input.records.donor_peer.raw);
const mod="P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles",name="fourteen_six_growing_return_profiles",fqn=mod+"."+name;
eq(input.records.source.pin.git_blob,"8059b9f2bfc8a3765fe28a076dfd41ab585a6e48","selected source identity");
eq(input.records.audit.pin.git_blob,"db72a71e3cac8daaf894be8c8d39c22cae2399c2","selected audit identity");
eq(input.records.donor.pin.git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c","literal-helper donor identity");
eq(input.records.foundation.pin.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2","accepted Foundation source identity");
eq(donorPeer.source,input.records.donor.pin,"donor source/peer exact binding");
eq([donorPeer.checks,donorPeer.findings],[549,16],"closed donor evidence reused");
eq(input.scope.reuse.old_source_suite_execution,false,"no donor suite execution");
eq(metadata.module,mod,"module");
eq(metadata.endpoint,name,"endpoint");
eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"],"literal Foundation-only import");
eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[mod],"literal imported audit");
ok(source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"all required source namespaces open");
ok(audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"all required audit namespaces open");
ok(source.includes("namespace "+mod)&&source.endsWith("end "+mod+"\n"),"exact namespace boundaries");
eq([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[name],"one public theorem");
eq([...source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["back_bit","nongrowing_balance","growing_balance","column_constraints"],"only four old private helpers");
for(const n of ["back_bit","nongrowing_balance","growing_balance","column_constraints"]){
 eq(U.decl(source,n),U.decl(donor,n),"literal entire reused helper "+n);
 const pin=H.textPin(U.decl(source,n));math.push({kind:"reused_helper",name:n,pin,authority:input.records.donor_peer.pin,executed:false});
}
const sig=U.signature(source,name),asig=U.signature(audit,"audit_"+name),body=U.decl(source,name);
const expectedNames=["q","s","N","i","hq","hs","hRoom","hGrow","hPrevMap","hMap","hQBefore","hSBefore","hChoices"];
eq(sig.names,expectedNames,"all13 source binders");eq(asig.names,expectedNames,"all13 audit binders");
eq(norm(sig.source_type),norm(asig.source_type),"complete public/audit type");
eq(norm(sig.source_type),norm(metadata.complete_type),"complete metadata/public type");
const expectedGroups=[
"(q s : Nat → Nat)","(N i : Nat)","(hq : Admissible N q)","(hs : Admissible (N+1) s)",
"(hRoom : 1<i ∧ i<N)","(hGrow : carry q N=1)",
"(hPrevMap : nextColumns q N (i-1)=s (i-1))","(hMap : nextColumns q N i=s i)",
"(hQBefore : q (i-2)=14)","(hSBefore : s (i-2)=6)",
"(hChoices : (q (i-1)=9 ∧ (q i=1 ∨ q i=2)) ∨ (q (i-1)=17 ∧ q i=18) ∨ (q (i-1)=18 ∧ q i=9))"];
eq(sig.groups.map(norm),expectedGroups.map(norm),"exact caller groups/no added guard or later room");
function strip(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let d=0,full=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){full=false;break;}}if(!full)break;s=s.slice(1,-1).trim();}return s;}
function split(s,op){s=strip(s);let d=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(d===0&&s[i]===op){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;}
const top=split(sig.returnType,"∧");
const common=["carry q (i-1)=1","carry q i=1","backCarry q N (i-2)=1","carry s (i-1)=0","backCarry s (N+1) (i-2)=0"];
eq(top.length,6,"five shared fields plus exact alternatives");common.forEach((v,i)=>eq(norm(strip(top[i])),norm(v),"shared field "+i));
const branches=split(top[5],"∨"),fields=branches.map(x=>split(x,"∧"));
eq(branches.length,3,"three outer alternatives");fields.forEach((f,i)=>eq(f.length,11,"complete alternative field count "+i));
const expected=[
["q (i-1)=9","q i=1 ∨ q i=2","carry q (i+1)=0","backCarry q N (i-1)=0","backCarry q N i=0","s (i-1)=4","s i=q i+10","carry s i=0","carry s (i+1)=1","backCarry s (N+1) (i-1)=0","backCarry s (N+1) i=1"],
["q (i-1)=17","q i=18","carry q (i+1)=1","backCarry q N (i-1)=1","backCarry q N i=1","s (i-1)=13","s i=17","carry s i=1","carry s (i+1)=1","backCarry s (N+1) (i-1)=1","backCarry s (N+1) i=1"],
["q (i-1)=18","q i=9","carry q (i+1)=1","backCarry q N (i-1)=1","backCarry q N i=backCarry q N (i+1)","s (i-1)=14","s i=8+backCarry q N i","carry s i=1","carry s (i+1)=backCarry q N i","backCarry s (N+1) (i-1)=1"]];
expected.forEach((row,i)=>row.forEach((v,j)=>eq(norm(strip(fields[i][j])),norm(v),"retained branch field "+i+"."+j)));
const nested=split(fields[2][10],"∨"),nestedExpected=[
["backCarry q N i=0","backCarry q N (i+1)=0","s i=8","carry s (i+1)=0","backCarry s (N+1) i=0"],
["backCarry q N i=1","backCarry q N (i+1)=1","s i=9","carry s (i+1)=1","backCarry s (N+1) i=backCarry s (N+1) (i+1)"]];
eq(nested.length,2,"two and only two reflected-Q alternatives");
nested.forEach((s,i)=>{const f=split(s,"∧");eq(f.length,5,"nested field count "+i);f.forEach((v,j)=>eq(norm(strip(v)),norm(nestedExpected[i][j]),"nested field "+i+"."+j));});
function terms(s){const a=[];let t="",d=0;for(const c of s.trim()){if("([{".includes(c))d++;if(")]}".includes(c))d--;if(/\s/.test(c)&&d===0){if(t){a.push(t);t="";}}else t+=c;}if(t)a.push(t);return a;}
const auditLine=audit.split("\n").find(l=>l.trim().startsWith("exact "+fqn+" "));
ok(!!auditLine,"one actual applied audit call");eq(terms(auditLine.trim().slice(("exact "+fqn+" ").length)),expectedNames,"all13 exact audit arguments");
for(const [label,raw]of [["source",source],["audit",audit]]){
 eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn],"exact axiom query "+label);
 const cleaned=raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(cleaned),"no proof hole/unsafe shortcut "+label);
 ok(raw.includes("set_option autoImplicit false"),"explicit binders "+label);
}
const callRows=[
["hQBeforeC","column_constraints",["q","N","(i-2)","hq","(by omega)"]],
["hQPrevC","column_constraints",["q","N","(i-1)","hq","(by omega)"]],
["hQNowC","column_constraints",["q","N","i","hq","hRoom.2"]],
["hSBeforeC","column_constraints",["s","(N+1)","(i-2)","hs","(by omega)"]],
["hSPrevC","column_constraints",["s","(N+1)","(i-1)","hs","(by omega)"]],
["hSNowC","column_constraints",["s","(N+1)","i","hs","(by omega)"]],
["hBalancePrev","growing_balance",["q","N","(i-1)","hq","(by omega)","(by omega)","hGrow"]],
["hBalanceNow","growing_balance",["q","N","i","hq","(by omega)","hRoom.2","hGrow"]]];
for(const [out,fn,args]of callRows){
 const line=body.split("\n").find(l=>l.includes("have "+out+" := "+fn+" "));ok(!!line,"actual helper call "+out);
 const got=terms(line.slice(line.indexOf(fn+" ")+fn.length+1));eq(got.length,U.signature(source,fn).names.length,"complete helper arity "+out);
 got.forEach((v,j)=>eq(norm(v),norm(args[j]),"same-argument "+out+"."+j));calls.push({out,fn,args:got});
}
eq(calls.reduce((s,c)=>s+c.args.length,0),44,"all44 helper operands");
const typed=[...body.matchAll(/\bhave\s+(\w+)\s*:(?!=)\s*([\s\S]*?)\s*:=/g)].map(m=>({name:m[1],type:m[2].trim()}));
eq(typed.length,35,"all35 typed local proof facts");
const before=body.slice(0,body.indexOf("  rcases hChoices with hSmall | hLarge | hNine\n  ·"));
const commonFacts=[
["hTwoNext","(i-2)+1=i-1"],["hOneNext","(i-1)+1=i"],["hOnePrev","(i-1)-1=i-2"],
["hQLPrev","carry q (i-1)=1"],["hQBBefore","backCarry q N (i-2)=1"],["hQLNow","carry q i=1"],["hSLPrev","carry s (i-1)=0"],["hSBBefore","backCarry s (N+1) (i-2)=0"]];
commonFacts.forEach(([n,t])=>ok(before.includes("have "+n+" : "+t+" := by"),"shared typed inference "+n));
for(const s of [
"rw [hTwoNext] at hQBeforeC hSBeforeC","rw [hOneNext] at hQPrevC hSPrevC",
"rw [hPrevMap,hOneNext,hOnePrev,hQBefore,hQLPrev,hQLNow,hQBBefore] at hBalancePrev",
"rw [hMap,hQLNow] at hBalanceNow",
"refine ⟨hQLPrev,hQLNow,hQBBefore,hSLPrev,hSBBefore,?_⟩",
"rcases hChoices with hSmall | hLarge | hNine",
"by_cases hZero : backCarry q N i=0",
"exact Or.inl ⟨hZero,by omega,by omega,by omega,by omega⟩",
"exact Or.inr ⟨hOne,by omega,by omega,by omega,by omega⟩"])
 ok(body.includes(s),"literal proof index/case step "+s);
const pieces=body.split(/\n  · obtain ⟨hQPrev,hQNow⟩ := /).slice(1);
eq(pieces.length,3,"three complete proof arms");
const goalsByArm=[
[["hQLNext","carry q (i+1)=0"],["hQBNow","backCarry q N i=0"],["hQBPrev","backCarry q N (i-1)=0"],["hSPrev","s (i-1)=4"],["hSNow","s i=q i+10"],["hSLNow","carry s i=0"],["hSLNext","carry s (i+1)=1"],["hSBNow","backCarry s (N+1) i=1"],["hSBPrev","backCarry s (N+1) (i-1)=0"]],
[["hQLNext","carry q (i+1)=1"],["hQBNow","backCarry q N i=1"],["hQBPrev","backCarry q N (i-1)=1"],["hSPrev","s (i-1)=13"],["hSNow","s i=17"],["hSLNow","carry s i=1"],["hSLNext","carry s (i+1)=1"],["hSBNow","backCarry s (N+1) i=1"],["hSBPrev","backCarry s (N+1) (i-1)=1"]],
[["hQLNext","carry q (i+1)=1"],["hQBPrev","backCarry q N (i-1)=1"],["hQBNow","backCarry q N i=backCarry q N (i+1)"],["hSPrev","s (i-1)=14"],["hSNow","s i=8+backCarry q N i"],["hSLNow","carry s i=1"],["hSLNext","carry s (i+1)=backCarry q N i"],["hSBPrev","backCarry s (N+1) (i-1)=1"],["hOne","backCarry q N i=1"]]];
goalsByArm.forEach((g,i)=>g.forEach(([n,t])=>ok(pieces[i].includes("have "+n+" : "+t+" := by omega"),"branch typed inference "+i+"."+n)));
const tuple="⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,\n      hSLNow,hSLNext,hSBPrev,";
ok(pieces[0].includes("exact Or.inl "+tuple+"hSBNow⟩"),"first return tuple uses current/previous carries correctly");
ok(pieces[1].includes("exact Or.inr (Or.inl "+tuple+"hSBNow⟩)"),"second return tuple correctly injected");
ok(pieces[2].includes("refine Or.inr (Or.inr "+tuple+"?_⟩)"),"third return tuple preserves nested reflected choice");
const constraintsExpected=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
eq(split(U.signature(source,"column_constraints").returnType,"∧").map(norm),constraintsExpected.map(norm),"all nine actual carry constraints");
eq(norm(U.signature(source,"growing_balance").returnType),norm("nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i"),"actual growing balance orientation");
for(const n of ["carry_bounded","column_equation","output_bounded","back_column_equation","next_column_no_overflow","next_column_overflow_interior"])ok(new RegExp("^theorem "+n+"\\b","m").test(foundation),"reused Foundation public symbol "+n);

function P(v){if(typeof v==="number"||typeof v==="bigint")return v===0||v===0n?{}:{$:BigInt(v)};const o={};for(const[k,n]of Object.entries(v||{}))if(BigInt(n)!==0n)o[k]=BigInt(n);return o;}
function add(...ps){const o={};for(const p of ps)for(const[k,v]of Object.entries(P(p)))o[k]=(o[k]||0n)+v;return P(o);}
function scale(k,p){const o={};for(const[v,n]of Object.entries(P(p)))o[v]=BigInt(k)*n;return P(o);}
function sub(a,b){return add(a,scale(-1,b));}
function W(p){return Object.fromEntries(Object.entries(P(p)).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,Number(v)]));}
function variable(n){return P({[n]:1});}
function interval(p,rs){let lo=0n,hi=0n;for(const[k,v]of Object.entries(P(p))){if(k==="$"){lo+=v;hi+=v;continue;}if(!rs[k])throw Error("missing range "+k);const a=BigInt(rs[k][0]),b=BigInt(rs[k][1]);if(a>b)throw Error("invalid range "+k);lo+=v*(v<0n?b:a);hi+=v*(v<0n?a:b);}return [lo,hi];}
function ident(label,l,r){eq(W(l),W(r),"universal affine identity "+label);math.push({kind:"affine_identity",label,left:W(l),right:W(r)});}
function nonneg(label,p){ok(Object.entries(P(p)).every(([,v])=>v>=0n),"all-Nat coefficient certificate "+label);math.push({kind:"unbounded_nonnegative_polynomial",label,polynomial:W(p),variables:"arbitrary natural numbers"});}
function quotient(label,num,result,rs){const n=P(num),q=P(result),rem=sub(n,scale(10,q)),bounds=interval(rem,rs),qb=interval(q,rs);ok(qb[0]>=0n,"quotient candidate nonnegative "+label);ok(bounds[0]>=0n&&bounds[1]<=9n,"universal quotient remainder "+label);math.push({kind:"universal_integer_quotient",label,numerator:W(n),quotient:W(q),remainder:W(rem),domains:rs,remainder_bounds:bounds.map(Number),proof:"10*quotient + remainder = numerator; quotient nonnegative and 0 <= remainder <= 9. Euclidean quotient is unique."});}
const z=variable("z"),r=variable("r"),I=add(z,2),N=add(z,r,3);
nonneg("1<i from i=z+2",sub(I,2));nonneg("i<N from N=i+r+1",sub(sub(N,I),1));
ident("(i-2)+1=i-1",add(z,1),sub(I,1));
ident("(i-1)+1=i",add(sub(I,1),1),I);
ident("(i-1)-1=i-2",sub(sub(I,1),1),z);
for(const [label,w,j]of [["Q before",N,z],["Q previous",N,sub(I,1)],["Q current",N,I],["S before",add(N,1),z],["S previous",add(N,1),sub(I,1)],["S current",add(N,1),I]])nonneg(label+" index < width",sub(sub(w,j),1));
nonneg("previous growing index positive",sub(sub(I,1),1));nonneg("current growing index positive",sub(I,1));
nonneg("Q next carry within width, no strict later room",sub(N,add(I,1)));
quotient("common Q14 lower previous",add(14,variable("ell")),1,{ell:[0,1]});
quotient("common Q14 reflected before",add(14,variable("b")),1,{b:[0,1]});
quotient("common S6 lower previous",add(6,variable("ell")),0,{ell:[0,1]});
quotient("common S6 reflected before",add(6,variable("b")),0,{b:[0,1]});
quotient("all Qprevious choices force current low1",add(variable("x"),1),1,{x:[9,18]});
const profiles=[
{label:"previous9/current1-or2",qp:P(9),qn:variable("x"),qln:P(0),qbp:P(0),qbn:P(0),qba:variable("b"),sp:P(4),sn:add(variable("x"),10),sln:P(0),sla:P(1),sbp:P(0),sbn:P(1),sba:variable("c"),domains:{x:[1,2],b:[0,1],c:[0,1]},unfixed:["Q reflected following b","S reflected following c"]},
{label:"previous17/current18",qp:P(17),qn:P(18),qln:P(1),qbp:P(1),qbn:P(1),qba:variable("b"),sp:P(13),sn:P(17),sln:P(1),sla:P(1),sbp:P(1),sbn:P(1),sba:variable("c"),domains:{b:[0,1],c:[0,1]},unfixed:["Q reflected following b","S reflected following c"]},
{label:"previous18/current9/reflected0",qp:P(18),qn:P(9),qln:P(1),qbp:P(1),qbn:P(0),qba:P(0),sp:P(14),sn:P(8),sln:P(1),sla:P(0),sbp:P(1),sbn:P(0),sba:variable("c"),domains:{c:[0,1]},unfixed:["S reflected following c"]},
{label:"previous18/current9/reflected1",qp:P(18),qn:P(9),qln:P(1),qbp:P(1),qbn:P(1),qba:P(1),sp:P(14),sn:P(9),sln:P(1),sla:P(1),sbp:P(1),sbn:variable("c"),sba:variable("c"),domains:{c:[0,1]},unfixed:["S current and following reflected carries equal c, with c free"]}
];
const profilesOut=[];
for(const p of profiles){
 const label=p.label;
 quotient(label+" Q ordinary previous",add(p.qp,1),1,p.domains);
 quotient(label+" Q ordinary current",add(p.qn,1),p.qln,p.domains);
 quotient(label+" Q reflected current",add(p.qn,p.qba),p.qbn,p.domains);
 quotient(label+" Q reflected previous",add(p.qp,p.qbn),p.qbp,p.domains);
 ident(label+" previous SAME growth equation",add(p.sp,20),add(p.qp,15,p.qbp));
 ident(label+" current SAME growth equation",add(p.sn,scale(10,add(p.qln,p.qbp))),add(p.qn,p.qp,1,p.qbn));
 quotient(label+" S ordinary previous",p.sp,p.sln,p.domains);
 quotient(label+" S ordinary current",add(p.sn,p.sln),p.sla,p.domains);
 quotient(label+" S reflected current",add(p.sn,p.sba),p.sbn,p.domains);
 quotient(label+" S reflected previous",add(p.sp,p.sbn),p.sbp,p.domains);
 profilesOut.push({label,domains:p.domains,unfixed:p.unfixed,Q:{previous:W(p.qp),current:W(p.qn),next_low:W(p.qln),back_previous:W(p.qbp),back_current:W(p.qbn),back_next:W(p.qba)},S:{previous:W(p.sp),current:W(p.sn),low_current:W(p.sln),low_next:W(p.sla),back_previous:W(p.sbp),back_current:W(p.sbn),back_next:W(p.sba)}});
}
const t=variable("t");
quotient("combined last row QbackNow=QbackNext",add(9,t),t,{t:[0,1]});
ident("combined last row SAME S current",add(add(8,t),20),add(9,18,1,t));
quotient("combined last row SnextLow=QbackNow",add(9,t),t,{t:[0,1]});
ok(!fields[0].join(" ").includes("backCarry q N (i+1)"),"first row does not fix Q following reflected carry");
ok(!fields[1].join(" ").includes("backCarry q N (i+1)"),"second row does not fix Q following reflected carry");
eq(norm(nestedExpected[1][4]),norm("backCarry s (N+1) i=backCarry s (N+1) (i+1)"),"last S reflected equality keeps both values free");
const authorCerts=author.scalar_certificates;eq(authorCerts.length,35,"saved author35 certificate custody");
const validatedAuthorCertificates=[];
for(const c of authorCerts){
 if(c.kind==="integer_quotient"){
  const rem=sub(P(c.numerator),scale(10,P(c.result))),ri=interval(rem,c.ranges),qi=interval(P(c.result),c.ranges);
  eq(W(rem),W(c.remainder),"saved certificate exact remainder "+c.label);
  eq(ri.map(Number),c.remainder_interval,"saved certificate exact interval "+c.label);
  ok(ri[0]>=0n&&ri[1]<=9n&&qi[0]>=0n,"saved certificate universal validity "+c.label);
  validatedAuthorCertificates.push({label:c.label,kind:c.kind,valid:true});
 }else if(c.kind==="affine_identity"){
  eq(W(c.left),W(c.right),"saved certificate affine equality "+c.label);
  validatedAuthorCertificates.push({label:c.label,kind:c.kind,valid:true});
 }else throw Error("unexpected certificate kind "+c.kind);
}
const correction=JSON.parse(input.records.author_correction.raw);
eq(correction.classification,"CHECKER_ONLY","author correction classification retained");
eq(input.records.author_checker_original.raw.split(correction.exact_before).length,2,"one exact author parser edit");
eq(input.records.author_checker_original.raw.replace(correction.exact_before,correction.exact_after),input.records.author_checker_selected.raw,"complete forward author-only parser repair");
eq(input.records.author_checker_selected.raw.replace(correction.exact_after,correction.exact_before),input.records.author_checker_original.raw,"complete inverse author-only parser repair");
eq(author.check_count,194,"historical author194 reused");eq(author.finding_count,12,"historical author12 retained");
eq([authorRun.author_invocations,authorRun.failed_author_invocations,authorRun.selected_author_invocations],[2,1,1],"historical successful/failed author counts retained");
eq([authorRepro.construction.source_corrections,authorRepro.construction.audit_corrections],[0,0],"candidate pair no source or audit correction");
eq(authorRepro.independent_review,"PENDING","historical independent-pending label remains literal");
eq(authorRepro.source.git_blob,input.records.source.pin.git_blob,"author manifest source binding");
eq(authorRepro.audit.git_blob,input.records.audit.pin.git_blob,"author manifest audit binding");
eq(authorRepro.files.length,16,"complete original16-member author manifest retained");
const findings=[
"The exact new public endpoint has13 explicit callers. Only Q/S admissibility,1<i<N,Q growth,two SAME local maps,Q(i-2)=14,S(i-2)=6,and the three input alternatives are required.",
"Source imports only P196.Foundations.LychrelDigitSums; all four open namespaces and the fully qualified public export/audit query are present.",
"The four private helpers are byte-identical to reviewed4d074. Closed549/16 authority is reused; no helper proof suite or author program is executed.",
"The literal audit has the full public type and applies every one of the13 binders in the exact order.",
"Six constraint calls and two growing-balance calls use44 exact operands, keeping Q widthN and S widthN+1.",
"All index obligations are proved symbolically by i=z+2,N=i+r+1 for arbitrary natural z,r. No next-column strict room is silently added.",
"Explicit hTwoNext/hOneNext/hOnePrev rewrites align all Q/S constraints and the previous growing equation before omega.",
"Q14 fixes the preceding lower/reflected carries1; S6 fixes the preceding lower/reflected carries0.",
"All Qprevious alternatives force current lower1, yielding previous balance Sprev+20=Qprev+15+QbackPrev.",
"Qprevious9/current1-or2 forces Sprevious4/current11-or12 and the exact ordinary/reflected ports; the following Q reflected bit remains free.",
"Qprevious17/current18 forces Sprevious13/current17 with the stated ports; the following Q reflected bit remains free.",
"Qprevious18/current9 retains t=QbackNow=QbackNext, gives Sprevious14/current8+t, and sets SnextLow=t.",
"When t=0,SreflectedCurrent=0; when t=1,SreflectedCurrent=SreflectedNext remains an unfixed bit.",
"Fresh exact BigInt affine identities and Euclidean-remainder certificates verify the source branches for all permitted parameter values, without width/orbit enumeration.",
"The saved35 author certificates are independently checked as algebraic evidence; the selected author checker is not executed.",
"The one historical binder-parser failure and its exact forward/inverse repair are retained. Neither candidate source nor audit is changed.",
"All three nested conjunction/disjunction constructions use the correct field order and preserve the SAME functions and free ports.",
"This is independent source/API/math review only. No Lean compilation, imported-audit execution, native admission, actual196 occurrence, new guard, or actual24 change is claimed."
];
return {
 schema:"p196-fourteen-six-growing-return-independent-source-review-v1",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:"Support388",
 source:input.records.source.pin,audit:input.records.audit.pin,module:mod,public:name,
 checks,check_count:checks.length,findings,finding_count:findings.length,
 counts:{public_arities:[13],helper_calls:8,helper_arguments:44,audit_arguments:13,local_typed_facts:35,common_fields:5,outer_alternatives:3,nested_reflected_alternatives:2,fresh_symbolic_records:math.filter(x=>x.kind!=="reused_helper").length,saved_author_certificates_validated:35},
 caller_groups:sig.groups,complete_public_type:sig.source_type,helper_calls:calls,typed_source_facts:typed,
 new_symbolic_evidence:math,correlated_profiles:profilesOut,saved_author_certificate_validation:validatedAuthorCertificates,
 reused:{donor_source:input.records.donor.pin,donor_peer:input.records.donor_peer.pin,checks:549,findings:16,old_suite_replayed:false,foundation:input.records.foundation.pin},
 history:{author_report:input.records.author_report.pin,author_execution:input.records.author_execution.pin,author_failed_checker:input.records.author_checker_original.pin,author_failure:input.records.author_failure.pin,author_parser_correction:input.records.author_correction.pin,author_selected_checker:input.records.author_checker_selected.pin,source_corrections:0,audit_corrections:0},
 reviewer_actions:{candidate_edits:0,old_author_or_proof_suite_executions:0,solver_executions:0,orbit_or_word_enumerations:0,native_executions:0,host_executions:0,actual24_edits:0}
};
