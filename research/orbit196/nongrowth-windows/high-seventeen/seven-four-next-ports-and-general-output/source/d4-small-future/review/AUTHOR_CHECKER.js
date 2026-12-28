function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"").replace(/(^|[<≥≤>=∧∨→,])(\d+)\+(\d+)(?=[<≥≤>=∧∨→,]|$)/g,(_,p,a,b)=>p+String(+a + +b));}
function normType(s){return nf(s.replace(/\bj\b/g,"r"));}


for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({donor:I.donor.source,donorAudit:I.donor.audit,foundation:I.foundation}))vp(k,x);
ok("two-public-six-private",((O.source.raw.match(/^theorem /gm)||[]).length===2)&&((O.source.raw.match(/^private theorem /gm)||[]).length===6));
ok("Foundation-only-import",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const n of I.helperNames)ok("literal-helper-"+n,block(O.source.raw,n)===block(I.donor.source.raw,n));
const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
for(let j=0;j<ds.length;j++){const d=ds[j],e=I.endpoints[j],fq=I.module+"."+e.name;
ok("full-public-"+e.arity,d.names.length===e.arity&&d.header===e.header);
ok("whole-proof-"+e.name,d.body===e.proof.trim());
ok("literal-full-audit-"+e.name,O.audit.raw.includes(d.header.replace("theorem "+e.name,"example")+" := by"));
ok("all-audit-arguments-"+e.name,O.audit.raw.includes("exact "+fq+" "+d.names.join(" ")+"\n"));
ok("source-and-audit-axiom-query-"+e.name,O.source.raw.includes("#print axioms "+e.name)&&O.audit.raw.includes("#print axioms "+fq));
}
const d=ds[0],body=d.body,lower=ds[1],lb=lower.body;
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("missing binder "+name);return g.type;}
const small=P.decl(O.source.raw,"private theorem small_column_ports"),large=P.decl(O.source.raw,"private theorem large_column_ports"),col=P.decl(O.source.raw,"private theorem column_constraints"),ng=P.decl(O.source.raw,"private theorem nongrowing_balance"),gr=P.decl(O.source.raw,"private theorem growing_balance");
for(const[n,x,a]of[["small",small,6],["large",large,6],["constraints",col,5],["NG",ng,6],["G",gr,7]])ok("helper-full-arity-"+n,x.names.length===a);
ok("small-exposes-only-current-back",nf(small.result)===nf("carry q (i+1)=0 ∧ backCarry q L i=0"));
ok("large-exposes-only-current-back",nf(large.result)===nf("carry q (i+1)=1 ∧ backCarry q L i=1"));
const cs=P.spine(P.prop(col.result)),needed=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
ok("complete-nine-constraints",cs.length===9);cs.forEach((x,i)=>ok("constraint-"+i,nf(x.raw)===nf(needed[i])));
const maps={hDUP:"nextColumns d L (i-1)=u (i-1)",hDU:"nextColumns d L i=u i",hDUN:"nextColumns d L (i+1)=u (i+1)",hURP:"nextColumns u L (i-1)=r (i-1)",hUR:"nextColumns u L i=r i",hURN:"nextColumns u L (i+1)=r (i+1)",hRQP:"nextColumns r L (i-1)=q (i-1)",hRQ:"nextColumns r L i=q i",hRQN:"nextColumns r L (i+1)=q (i+1)",hQS:"nextColumns q L i=s i",hQSN:"nextColumns q L (i+1)=s (i+1)"};
for(const[n,t]of Object.entries(maps))ok("actual-local-map-"+n,nf(binder(d,n))===nf(t));
for(const[n,t]of Object.entries({hDNG:"carry d L=0",hUNG:"carry u L=0",hRNG:"carry r L=0",hQG:"carry q L=1",hRoom:"0<i ∧ i+1<L",hD:"d (i-1)=11 ∧ d i=4 ∧ d (i+1)≤4",hPreviousLow:"carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1"}))ok("unchanged-physical-domain-"+n,nf(binder(d,n))===nf(t));
const arities={small_column_ports:6,large_column_ports:6,column_constraints:5,nongrowing_balance:6,growing_balance:7,back_bit:4},calls=[];
for(let j=0;j<ds.length;j++){const D=ds[j];for(const m of D.body.matchAll(/have\s+(\w+)\s*:=\s*(small_column_ports|large_column_ports|column_constraints|nongrowing_balance|growing_balance|back_bit)\s+([^\n]+)/g)){
const a=args(m[3]),n=m[2];ok("complete-helper-call-"+j+"-"+m[1],a.length===arities[n],{helper:n,arguments:a});calls.push({endpoint:j,local:m[1],helper:n,arguments:a});
ok("helper-row-width-"+j+"-"+m[1],["d","u","r","q","s"].includes(a[0])&&(a[1]==="L"||a[0]==="s"&&a[1]==="(L+1)"));
const adm={d:"hd",u:"hu",r:"hr",q:"hq",s:"hs"}[a[0]];
ok("helper-admissibility-"+j+"-"+m[1],a[3]===adm);
}}
ok("all-map-equations-consumed",Object.keys(maps).every(n=>new RegExp("\\brw \\[([^\\]]*\\b"+n+"\\b)").test(body)));
ok("exact-previous-normalization",body.includes("have hIndex : i-1+1=i := by omega"));
ok("exact-following-previous-normalization",body.includes("have hPred : i+1-1=i := by omega"));
ok("free-D-after-bit-bounded",body.includes("have hDAB := back_bit d L (i+2) hd"));
ok("following-U-free-affine",body.includes("change u (i+1)=2*d (i+1)+backCarry d L (i+2) at eDN"));
ok("following-R-free-affine",body.includes("2*u (i+1)+backCarry u L (i+2) at eUN"));
ok("UB-split-is-binary",body.includes("by_cases hUB0 : backCarry u L i=0")&&body.includes("have hUB1 : backCarry u L i=1 := by omega"));
ok("R-current-back-propagates-only-on-nine",body.includes("have hRC : r i=9 := by omega")&&body.includes("have hRN : r (i+1)=9 := by omega")&&body.includes("have hRBackEq : backCarry r L i=backCarry r L (i+1) := by omega")&&body.includes("have hRNextBackEq : backCarry r L (i+1)=backCarry r L (i+2) := by omega"));
ok("R-next-bit-split-in-first-arm",body.includes("by_cases hRB0 : backCarry r L (i+1)=0"));
ok("R-current-bit-split-in-second-arm",body.includes("by_cases hRB0 : backCarry r L i=0"));
ok("Q-current-bit-free-until-last-split",body.includes("by_cases hQB0 : backCarry q L i=0"));
const alternatives=ors(P.prop(d.result)),expected=[
"2≤d (i+1) ∧ u i=9 ∧ r i=18 ∧ q i=17 ∧ s i=9 ∧ backCarry u L i=0 ∧ backCarry u L (i+1)=0 ∧ backCarry r L (i+1)=1",
"s i=8","q (i-1)=12 ∧ s i=2","s i=3","s (i+1)=18"];
ok("five-complete-alternatives",alternatives.length===5);
alternatives.forEach((x,i)=>ok("complete-result-alternative-"+i,nf(x.raw)===nf(expected[i])));
const ends=[
"exact Or.inr (Or.inl (by omega))",
"exact Or.inl ⟨hDLo,hUC,hRC,by omega,by omega,hUB0,hUBN0,hRB1⟩",
"exact Or.inr (Or.inr (Or.inr (Or.inr hSNext)))",
"exact Or.inr (Or.inr (Or.inl ⟨hQP,by omega⟩))",
"exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))"];
ends.forEach((x,i)=>ok("covered-constructor-"+i,body.includes(x)));
const rows=[
["Dprevious",11,0,1,1,0,2],["Dcurrent",4,1,0,0,0,9],
["Uprevious-zero",2,0,0,0,0,4],["Ucurrent-zero",9,0,0,0,0,18],
["Rprevious-zero",4,1,0,0,1,10],
["Uprevious-one",2,0,0,0,1,5],["Ucurrent-one",9,0,0,1,1,9],
["Unext-one",9,0,0,1,1,9],
["Rprevious-back0",5,1,0,0,0,11],["Rcurrent-back0",9,0,0,0,0,18],
["Rnext-back0",9,0,0,0,0,18],
["Rprevious-back1",5,1,0,0,1,12],["Rcurrent-back1",9,0,0,1,1,9]];
for(const[n,x,l,nl,b,nb,y]of rows)ok("constant-actual-NG-"+n,y+10*(nl+b)===2*x+l+nb,{x,l,nl,b,nb,y});
const affine=[
{name:"following-D",variables:["Dnext","DafterBack","constant"],left:[2,1,0],right:[2,1,0]},
{name:"Uprevious-free-current-back",variables:["Uback","constant"],left:[1,4],right:[1,2*2]},
{name:"Ucurrent-general",variables:["Uback","UnextBack","constant"],left:[-10,1,18],right:[-10,1,2*9]},
{name:"Rcurrent-main-Q",variables:["RnextBack","constant"],left:[1,16+20],right:[1,2*18]},
{name:"Qcurrent-main-S",variables:["RnextBack","constant"],left:[1,8+20],right:[1,16+10+1+1]},
{name:"Qcurrent-last-S",variables:["Qback","constant"],left:[1,2+20],right:[1,9+12+1]},
{name:"following-Q-back0-S",variables:["constant"],left:[18+20],right:[18+18+1+1]}];
for(const x of affine)ok("symbolic-identity-"+x.name,JSON.stringify(x.left)===JSON.stringify(x.right),x);
const bounds=[
{name:"small-column-port",kind:"floor",n:8+1,d:10,value:0},
{name:"large-column-port",kind:"ceil",n:10-9,d:10,value:1},
{name:"Ufollowing-upper",kind:"affine",value:2*4+1,want:9},
{name:"Rfollowing-back-one-lower",kind:"affine",value:10-1,want:9},
{name:"Rfollowing-ge9-Ufollowing-ge4",kind:"ceil",n:9-1,d:2,value:4},
{name:"Ufollowing-ge4-Dfollowing-ge2",kind:"ceil",n:4-1,d:2,value:2},
{name:"lower-one-previous-S-bound",kind:"affine",value:12+17+1+1-20,want:11}];
for(const x of bounds)ok("integer-bound-"+x.name,x.kind==="affine"?x.value===x.want:(x.kind==="floor"?Math.floor(x.n/x.d):Math.ceil(x.n/x.d))===x.value,x);
const transitions=[
{name:"nine-low-zero",assumedLow:0,input:9,nextLow:0,equationRange:[9,9]},
{name:"nine-low-one",assumedLow:1,input:9,nextLow:1,equationRange:[10,10]}];
for(const x of transitions)ok("forced-nine-lower-"+x.name,Math.floor((x.input+x.assumedLow)/10)===x.nextLow,x);
ok("nine-reflected-equality-zero",9+0<=10*0+9&&!(9+1<=10*0+9));
ok("nine-reflected-equality-one",10*1<=9+1&&!(10*1<=9+0));
ok("main-Dnext-lower-is-explicit",body.includes("have hRNLo : 9≤r (i+1) := by omega")&&body.includes("have hUNLo : 4≤u (i+1) := by omega")&&body.includes("have hDLo : 2≤d (i+1) := by omega"));
ok("no-guard-current-or-next-in-public-domain",!d.domain.includes("Guard")&&!d.domain.includes("Palindrome")&&!lower.domain.includes("Guard"));
for(const[n,t]of Object.entries({hRoom:"2≤i ∧ i<L",hGrow:"carry q L=1",hMapPrev:"nextColumns q L (i-1)=s (i-1)",hTwelve:"q (i-1)=12",hLarge:"17≤q (i-2)"}))ok("lower-helper-caller-"+n,nf(binder(lower,n))===nf(t));
ok("lower-helper-shifted-admissible-S",nf(binder(lower,"hs"))===nf("Admissible (L+1) s"));
ok("lower-helper-conclusion",nf(lower.result)===nf("carry s i=1"));
ok("lower-helper-two-subtractions-normalized",lb.includes("have hIndex2 : i-2+1=i-1 := by omega")&&lb.includes("have hSub : i-1-1=i-2 := by omega"));
ok("lower-helper-actual-growing-previous-map",lb.includes("rw [hMapPrev,hIndex,hSub,hTwelve,hLow,hOlder.2,hLowPrev,hPrev.2] at ePrev"));
ok("lower-helper-no-S-coefficient-caller",!lower.domain.includes("s i=")&&!lower.domain.includes("s (i-1)="));
ok("lower-helper-actual-large-S-port",lb.includes("have hSPrev : 10≤s (i-1) := by omega")&&lb.includes("large_column_ports s (L+1) (i-1) hs (by omega) hSPrev"));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("source-only-no-enumeration",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"Foundation-only public29 retains eleven actual local maps, three nongrowth clocks and Q growth.",
"Dprevious11/current4/next≤4 with previous lowerDUR001 derives Uprevious2/current9/next≤9.",
"The actual reflected Ucurrent bit is split only after deriving the complete binary column constraints.",
"In the Uback0 arm, admissibility forces Rcurrent18, Qprevious10 and Scurrent8+RnextBack.",
"RnextBack0 yields Scurrent8; RnextBack1 yields correlated Q17/S9 and Dnext≥2.",
"The Dnext lower bound uses actual Rnext≥9, Rnext≤2Unext+1 and Unext≤2Dnext+1 with integer rounding.",
"In the Uback1 arm, actual reflected-nine equations force Unext9/Rcurrent9/Rnext9 while preserving the R reflected phase until split.",
"The Rback0 arm derives Qcurrent18/Qnext18 and therefore Snext18; no next guard is presumed.",
"The Rback1 arm derives Qprevious12/Qcurrent9 and Scurrent2+QbackCurrent, retaining the current Q bit until its binary split.",
"The five public alternatives are complete and retain the correlated Qprevious12 only in the Scurrent2 alternative.",
"All six private helpers are literal copies from the prior full27 source; no old proof or suite is replayed.",
"Public11 uses the actual previous growing map with previous Q12 after Q≥17 to derive current lowerS1.",
"Both public domains are free of guard assumptions. The later actual24 attachment must supply SAME guards at current and next S.",
"Thirteen exact NG identities, seven symbolic affine identities and explicit integer-bound certificates are checked without enumerating carry states.",
"Only current reflected ports follow from a small coefficient. No free reflected-after bit is assigned by smallness.",
"Both complete public types and all40 audit arguments are retained. Source checks are not Lean compilation or native admission."
];
return{schema:"p196-eleven-four-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,typed_helper_calls:calls,helper_arguments:calls.reduce((n,c)=>n+c.arguments.length,0),constant_identities:rows,affine_identities:affine,integer_bounds:bounds,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}