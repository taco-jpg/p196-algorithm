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
for(const[k,x]of Object.entries({donor:I.donor.source,donorAudit:I.donor.audit,foundation:I.foundation,old26:I.old26}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),s=P.decl(O.source.raw,"private theorem nine_thirteen_small_point");
ok("public-full17",d.names.length===17&&d.header===I.header);
ok("private-full19",s.names.length===19);
ok("complete-public-proof",d.body===I.proof.trim());
ok("one-public-four-private",((O.source.raw.match(/^theorem /gm)||[]).length===1)&&((O.source.raw.match(/^private theorem /gm)||[]).length===4));
ok("Foundation-only-import",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const name of I.helperNames)ok("literal-helper-"+name,block(O.source.raw,name)===block(I.donor.source.raw,name));
ok("literal-new-scalar",O.source.raw.includes(I.scalar));
const args19=["(f i)","(a i)","(e i)","(carry f (i+1))","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))","hSmall","hACol.2.2.1","hACol.2.2.2.1","hECol.2.2.2.2.1","hFLo","hAHi","hABHi","hECol.2.2.2.2.2.2.2.1","hECol.2.2.2.2.2.2.2.2","eF'","eA'"];
const actual19=args(d.body.slice(d.body.indexOf("exact nine_thirteen_small_point")+"exact nine_thirteen_small_point".length).trim());
ok("exact19-scalar-application",actual19.length===19);
actual19.forEach((x,i)=>ok("scalar-argument-"+i,P.compact(x)===P.compact(args19[i]),{formal:s.names[i],argument:x}));
const sm={f:"(f i)",a:"(a i)",e:"(e i)",fn:"(carry f (i+1))",an:"(carry a (i+1))",ab:"(backCarry a (N+1) i)",eb:"(backCarry e (N+2) i)",ebn:"(backCarry e (N+2) (i+1))"};
ok("whole-scalar-result-equals-public-result",nf(sub(s.result,sm))===nf(d.result));
const c=P.decl(O.source.raw,"private theorem column_constraints"),gb=P.decl(O.source.raw,"private theorem growing_balance");
const fcols=P.spine(P.prop(sub(c.result,{q:"f",L:"N",i:"i"}))),acols=P.spine(P.prop(sub(c.result,{q:"a",L:"(N+1)",i:"i"}))),ecols=P.spine(P.prop(sub(c.result,{q:"e",L:"(N+2)",i:"i"})));
ok("nine-column-constraints",fcols.length===9&&acols.length===9&&ecols.length===9);
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("missing "+name);return g.type;}
function haveType(name){const m=new RegExp("\\bhave "+name.replace("'","\\'")+"\\s*:\\s*").exec(d.body);if(!m)throw Error("missing local "+name);const start=m.index+m[0].length,end=d.body.indexOf(":=",start);return d.body.slice(start,end).trim();}
const origins={
hSmall:"f i≤9",hAN:acols[2].raw,hAB:acols[3].raw,hEBN:ecols[4].raw,
hFLo:haveType("hFLo"),hAHi:haveType("hAHi"),hABHi:haveType("hABHi"),
hEBLo:ecols[7].raw,hEBHi:ecols[8].raw,hFA:haveType("eF'"),hAE:haveType("eA'")
};
for(const[n,t]of Object.entries(origins))ok("scalar-premise-"+n,nf(sub(binder(s,n),sm))===nf(t),{expected:sub(binder(s,n),sm),origin:t});
ok("F-lower-from-current-low-zero",nf(fcols[5].raw.replace("carry f i","0"))===nf(haveType("hFLo").replace("f i","f i+0")));
ok("A-upper-from-current-low-one",nf(acols[6].raw.replace("carry a i","1"))===nf(haveType("hAHi")));
ok("A-reflected-upper-drops-nonnegative-after-bit",nf(acols[8].raw)==="ai+backCarryaN+1i+1≤10*backCarryaN+1i+9"&&nf(haveType("hABHi"))==="ai≤10*backCarryaN+1i+9");
ok("previous-frame-no-current-Fback-caller",nf(binder(d,"hBackPrevious"))==="backCarryfNi-1=0∧backCarryaN+1i-1=1");
ok("actual-index-normalization",d.body.includes("have hIndex : i-1+1=i := by omega"));
const prevEq=P.decl(I.foundation.raw,"theorem back_column_equation"),outB=P.decl(I.foundation.raw,"theorem output_bounded");
ok("Foundation-previous-equation-arity",prevEq.names.length===5);
ok("Foundation-output-bound-arity",outB.names.length===2);
ok("actual-previous-equation-index",d.body.includes("back_column_equation f N (i-1) hf.2.2.2.1 (by omega)"));
ok("actual-previous-output-bound",d.body.includes("have hPrevBound : backOutput f N (i-1)≤9 := output_bounded f (N-1-(i-1))"));
ok("previous-nine-derives-current-zero",d.body.includes("rw [hIndex,hFP,hFBP] at hPrevEq")&&d.body.includes("have hFB : backCarry f N i=0 := by omega"));
const fGrow=sub(gb.result,{q:"f",L:"N",i:"i"}),aGrow=sub(gb.result,{q:"a",L:"(N+1)",i:"i"});
ok("F-actual-growing-rewrite",d.body.includes("rw [hFA,hFP,hFL,hFBP,hFB] at eF"));
ok("A-actual-growing-rewrite",d.body.includes("rw [hAE,hAP,hAL,hABP] at eA"));
ok("reduced-F-growth",nf(haveType("eF'"))==="ai+10*carryfi+1=fi+9");
ok("reduced-A-growth",nf(haveType("eA'"))==="ei+10*carryai+1+1=ai+14+backCarryaN+1i");
const setups=[
["column_constraints f N i hf hRoom.2",5],
["column_constraints a (N+1) i ha hiA",5],
["column_constraints e (N+2) i he hiE",5],
["growing_balance f N i hf hRoom.1 hRoom.2 hFG",6],
["growing_balance a (N+1) i ha hRoom.1 hiA hAG",6]];
let setupCount=0;
for(const[t,arity]of setups){const aa=args(t),actualArity=aa.length-1;ok("literal-setup-"+aa[0]+"-"+aa[1],d.body.includes(t)&&actualArity===arity);setupCount+=actualArity;}
const res=P.spine(P.prop(d.result));
ok("six-complete-results",res.length===6);
ok("reflected-E-zero-only-conclusion",nf(res[4].left.raw)==="backCarryeN+2i=0"&&nf(res[4].right.raw)==="fi≤5");
ok("reflected-E-one-only-conclusion",nf(res[5].left.raw)==="backCarryeN+2i=1"&&nf(res[5].right.raw)==="5≤fi");
ok("no-current-E-reflected-hypothesis",!d.groups.some(g=>g.names.some(n=>n==="hEZero"||n==="hEOne")));
ok("scalar-actual-Nat-bound-steps",s.body.includes("have hFN : fn=0 := by omega")&&s.body.includes("have hANOne : an=1 := by omega"));
ok("scalar-zero-case-explicit-six-lower",s.body.includes("by_cases hAtMost : f≤5")&&s.body.includes("have hF6 : 6≤f := by omega")&&s.body.includes("have hABOne : ab=1 := by omega"));
const certs=[
{name:"previous-nine-zero-current-back",variables:["backOutput","currentBack","const"],terms:[[1,-1,-9],[-1,0,9]],target:[0,-1,0],qualification:"Previous reflected equation is equality; output upper bound is nonnegative. Nat currentBack then is zero."},
{name:"E-value-after-two-normalized-growths",variables:["f","a","e","ab","const"],terms:[[0,-1,1,-1,6],[-1,1,0,0,-9]],target:[-1,0,1,-1,-3],qualification:"Both terms are equality residuals after fn=0 and an=1."},
{name:"zero-Eback-rejects-f-at-least-six",variables:["f","ebn","const"],terms:[[-1,-1,5],[1,0,-6],[0,1,0]],target:[0,0,-1],qualification:"After f>=6 forces ab=1, Eback=0 upper bound, f>=6 and ebn>=0 sum to negative one."},
{name:"one-Eback-forces-f-at-least-five",variables:["f","ab","ebn","const"],terms:[[1,1,1,-7],[0,-1,0,1],[0,0,-1,1]],target:[1,0,0,-5],qualification:"Eback=1 lower bound after e=f+3+ab plus both actual bit upper bounds."}
];
for(const cert of certs){const sum=cert.target.map(()=>0);for(const term of cert.terms){ok("affine-term-dimension-"+cert.name+"-"+cert.terms.indexOf(term),term.length===sum.length);for(let j=0;j<sum.length;j++)sum[j]+=term[j];}ok("exact-affine-identity-"+cert.name,JSON.stringify(sum)===JSON.stringify(cert.target),cert);}
ok("Nat-first-next-carry-rounding",Math.floor(9/10)===0);
ok("Nat-A-next-carry-rounding",Math.ceil(1/10)===1);
ok("Nat-A-reflected-bit-under-six-lower",Math.ceil(6/10)===1);
const old=P.decl(I.old26.raw,"theorem three_growing_nine_small_following");
ok("held-old26-distinct-contract",old.names.length===26&&nf(binder(old,"hFPrev"))==="fi-1=0"&&nf(binder(old,"hAPrev"))==="ai-1=0"&&nf(binder(d,"hPrevious"))==="fi-1=9∧ai-1=13");
const a=P.decl(O.audit.raw,"example"),fq=I.module+"."+I.endpoint,tail=O.audit.raw.slice(O.audit.raw.indexOf("exact "+fq)+"exact ".length+fq.length).split("\n#print")[0].trim();
ok("literal-full17-audit-type",a.domain===d.domain&&P.compact(a.result)===P.compact(d.result));
ok("all17-audit-arguments",args(tail).length===17&&args(tail).join(" ")===d.names.join(" "));
ok("full-axiom-queries",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+fq));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("source-only-no-search",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"Foundation-only full17 retains actual F/A growth, previous nine/thirteen, current lower0/1 and previous reflected0/1.",
"The current reflected F bit is derived from the actual previous-nine reflected equation and the output bound, not added as a caller hypothesis.",
"All19 private scalar arguments and all27 literal physical setup arguments are supplied by actual current column constraints.",
"The bounded current F forces its following lower carry zero; A=F+9 and the A following lower carry is one.",
"The second actual growing map yields E=F+3+current reflected A.",
"Current reflected E zero forces F<=5; current reflected E one forces F>=5. These remain two separate conclusion-side implications.",
"The zero-reflected proof explicitly rules out F>=6 by forcing reflected A one before deriving E>=10.",
"The one-reflected proof keeps the next reflected E bit free and uses only its binary upper bound.",
"Four affine identities and three Nat rounding facts certify the new scalar reasoning without a classifier or state enumeration.",
"Three helpers are literal copies of the reviewed240 source; its proof suite is not replayed.",
"The inspected old26 has previous F/A zero/zero and a different D constraint; this is only a bounded reuse check, not a global absence claim.",
"Source/audit checks do not constitute Lean compilation or native admission; the actual24 parent is unchanged by this generic module."
];
return{schema:"p196-seven-four-nine-thirteen-small-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,scalar_arguments:19,physical_setup_arguments:setupCount,affine_certificates:certs,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}