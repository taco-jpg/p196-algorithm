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
for(const[n,x]of Object.entries({donor:I.donor.source,donorAudit:I.donor.audit,foundation:I.foundation}))vp(n,x);
const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
ok("Foundation-only-import",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ok("two-public-four-private",(O.source.raw.match(/^theorem /gm)||[]).length===2&&(O.source.raw.match(/^private theorem /gm)||[]).length===4);
for(const[k,x]of[["source",O.source],["audit",O.audit]])ok("complete-namespaces-"+k,x.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const n of I.helperNames)ok("literal-helper-"+n,block(O.source.raw,n)===block(I.donor.source.raw,n));
for(let j=0;j<ds.length;j++){const d=ds[j],e=I.endpoints[j],fq=I.module+"."+e.name;
ok("arity-"+j,d.names.length===e.arity);ok("whole-header-"+j,d.header===e.header);ok("whole-proof-"+j,d.body===e.proof.trim());
ok("literal-audit-"+j,O.audit.raw.includes(d.header.replace("theorem "+e.name,"example")+" := by"));
ok("complete-audit-call-"+j,O.audit.raw.includes("exact "+fq+" "+d.names.join(" ")+"\n"));
ok("both-axiom-queries-"+j,O.source.raw.includes("#print axioms "+e.name)&&O.audit.raw.includes("#print axioms "+fq));}
const binder=(D,n)=>D.groups.find(g=>g.names.includes(n)).type;
for(const[j,n,t]of [
[0,"hRoom","0<i ∧ i+1<L"],[0,"hLower","carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1"],
[0,"hBack","backCarry d L i=0 ∧ backCarry u L i=0 ∧ backCarry r L i=1"],[0,"hPreviousQ","q (i-1)=17"],[0,"hTwo","d i=2"],[0,"hNoEight","s i≠8"],
[1,"hRoom","0<i ∧ i<N"],[1,"hPrevious","f (i-1)=7 ∧ a (i-1)=16 ∧ e (i-1)=11"],
[1,"hLower","carry f i=0 ∧ carry a i=1 ∧ carry e i=1"],[1,"hBackPrevious","backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=1"],[1,"hDLower","9≤d i"]])ok("exact-domain-"+j+"-"+n,nf(binder(ds[j],n))===nf(t));
for(const[j,n,x,y,w]of[[0,"hDU","d","u","L"],[0,"hUR","u","r","L"],[0,"hRQ","r","q","L"],[0,"hQS","q","s","L"],[1,"hFA","f","a","N"],[1,"hAE","a","e","(N+1)"],[1,"hED","e","d","(N+2)"]])ok("SAME-map-"+j+"-"+n,nf(binder(ds[j],n))===nf("nextColumns "+x+" "+w+" i="+y+" i"));
for(const[j,n,x,w,v]of[[0,"hDNG","d","L",0],[0,"hUNG","u","L",0],[0,"hRNG","r","L",0],[0,"hQG","q","L",1],[1,"hFG","f","N",1],[1,"hAG","a","(N+1)",1],[1,"hEG","e","(N+2)",1]])ok("clock-"+j+"-"+n,nf(binder(ds[j],n))===nf("carry "+x+" "+w+"="+v));
const counts={column_constraints:5,nongrowing_balance:6,growing_balance:7},calls=[];
for(let j=0;j<ds.length;j++)for(const m of ds[j].body.matchAll(/have\s+(\w+)\s*:=\s*(column_constraints|nongrowing_balance|growing_balance)\s+([^\n]+)/g)){
const aa=args(m[3]),w=j===0?"L":({f:"N",a:"(N+1)",e:"(N+2)"})[aa[0]];
ok("complete-helper-call-"+j+"-"+m[1],aa.length===counts[m[2]]&&aa[1]===w&&aa[3]==={d:"hd",u:"hu",r:"hr",q:"hq",f:"hf",a:"ha",e:"he"}[aa[0]],{helper:m[2],arguments:aa});
calls.push({endpoint:j,local:m[1],helper:m[2],arguments:aa});
}
ok("sixteen-full-calls",calls.length===16);
ok("all91-helper-arguments",calls.reduce((n,c)=>n+c.arguments.length,0)===91);
const fields0=["backCarry d L (i+1)=1","9≤d (i+1)","u i=5","r i=10+backCarry u L (i+1)","q i=1+2*backCarry u L (i+1)+backCarry r L (i+1)","s i=9+2*backCarry u L (i+1)+backCarry r L (i+1)","carry q (i+1)=0","backCarry q L i=0"],f0=P.spine(P.prop(ds[0].result));
ok("first8-correlated-fields",f0.length===8);f0.forEach((x,i)=>ok("first-field-"+i,nf(x.raw)===nf(fields0[i])));
const f1=P.spine(P.prop(ds[1].result)),common=["carry a (i+1)=1","backCarry a (N+1) i=1","carry e (i+1)=0","backCarry e (N+2) i=0"];
ok("second-four-common-plus-choice",f1.length===5);common.forEach((x,i)=>ok("second-common-"+i,nf(f1[i].raw)===nf(x)));
const rows=ors(f1[4]);ok("four-complete-rows",rows.length===4);
const rowvals=[[2,9,7,9,0,0],[3,10,8,10,0,0],[11,9,7,9,1,1],[12,10,8,10,1,1]];
rows.forEach((row,j)=>{const f=P.spine(row),v=rowvals[j],ex=["f i="+v[0],"a i="+v[1],"e i="+v[2],"d i="+v[3],"carry f (i+1)="+v[4],"backCarry f N i="+v[5]];ok("row-width-"+j,f.length===6);f.forEach((x,k)=>ok("row-"+j+"-field-"+k,nf(x.raw)===nf(ex[k])));});
ok("first-free-after-bits",!ds[0].result.includes("backCarry u L (i+1)=")&&!ds[0].result.includes("backCarry r L (i+1)="));
ok("second-no-next-reflection-assignment",!ds[1].result.includes("backCarry f N (i+1)=")&&!ds[1].result.includes("backCarry a (N+1) (i+1)=")&&!ds[1].result.includes("backCarry e (N+2) (i+1)="));
ok("no-next-S-guard",!ds.some(x=>/Guard|s \(i\+1\)|Palindrome/.test(x.domain)));
ok("no-stronger-room",binder(ds[1],"hRoom")==="0<i ∧ i<N");
ok("first-next-D-admissible-index",ds[0].body.includes("column_constraints d L (i+1) hd hRoom.2"));
ok("current-small-S-branch-proved",ds[0].body.includes("have hSEight : s i=8 := by omega")&&ds[0].body.includes("hNoEight hSEight"));
ok("four-rows-use-explicit-actual-F-bit-split",ds[1].body.includes("by_cases hZero : carry f (i+1)=0")&&ds[1].body.includes("rcases hACases with hNine | hTen"));
ok("all45-audit-arguments",ds.reduce((n,x)=>n+x.names.length,0)===45);
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw+O.audit.raw)));
ok("source-only",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"Full25 uses actual current D/U/R/Q lower0011 and reflectedD/U/R001 with previousQ17.",
"The D reflected-next zero case forces S8; only the explicit current no-eight premise excludes it.",
"Current reflected-next D1 yields nextD>=9 by the next admissible column, not by a tail choice.",
"U/R reflected-next bits remain free in all three affine R/Q/S outputs.",
"Full20 uses actual growing widths N/N+1/N+2 and complete previous7/16/11 ports.",
"CurrentD>=9 gives four correlated F/A/E/D rows2/9/7/9,3/10/8/10,11/9/7/9,12/10/8/10.",
"No outgoing reflected-after bit of the three growing inputs is fixed by a small current coefficient.",
"All45 audit arguments and sixteen helper calls/91 arguments are literal and complete.",
"Four private helpers are literal from the selected independently-reviewed4700 donor.",
"Every source/audit opens DecimalDigits,FoldedDecimal,DecimalZeroGap.",
"The intended actual join must derive lowerU20 from the SAME prior U19->R19 map; it is not added to original24 callers.",
"Root's D3 actual successor remains separate; this package mutates no actual24 source.",
"Static source validation is not Lean compilation or native admission."
];
return{schema:"p196-seven-four-seven-following-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,helper_calls:calls,helper_arguments:91,audit_arguments:45,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}