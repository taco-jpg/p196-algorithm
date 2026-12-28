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
for(const[j,n,t]of[
[0,"hi","i<W"],[0,"hLower","carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=1"],
[0,"hBack","backCarry k W i=0 ∧ backCarry j W i=1 ∧ backCarry c W i=0 ∧ backCarry b W i=1"],
[0,"hChoices","f i=2 ∨ f i=3 ∨ f i=11 ∨ f i=12"],
[1,"hRoom","0<i ∧ i<N"],[1,"hPrevious","m (i-1)=9"],[1,"hLower","carry m i=0"],
[1,"hPreviousBack","backCarry m N (i-1)=1"],[1,"hBack","backCarry m N i=1"],[1,"hChoices","k i=5 ∨ k i=6"]
])ok("complete-caller-"+j+"-"+n,nf(binder(ds[j],n))===nf(t));
for(const[n,q]of Object.entries({hKNG:"k",hJNG:"j",hCNG:"c",hBNG:"b"}))ok("actual-NG-"+n,nf(binder(ds[0],n))===nf("carry "+q+" W=0"));
for(const[n,x,y]of[["hKJ","k","j"],["hJC","j","c"],["hCB","c","b"],["hBF","b","f"]])ok("SAME-map-"+n,nf(binder(ds[0],n))===nf("nextColumns "+x+" W i="+y+" i"));
ok("mixed-current-growing-map",nf(binder(ds[1],"hMK"))===nf("nextColumns m N i=k i")&&nf(binder(ds[1],"hGrow"))===nf("carry m N=1"));
ok("no-extra-F-admissibility",!ds[0].domain.includes("Admissible W f"));
ok("no-extra-K-admissibility",!ds[1].domain.includes("Admissible N k"));
const counts={column_constraints:5,nongrowing_balance:6,growing_balance:7},calls=[];
for(let j=0;j<ds.length;j++)for(const m of ds[j].body.matchAll(/have\s+(\w+)\s*:=\s*(column_constraints|nongrowing_balance|growing_balance)\s+([^\n]+)/g)){
const aa=args(m[3]);ok("helper-call-"+j+"-"+m[1],aa.length===counts[m[2]]&&aa[1]===(j===0?"W":"N")&&aa[2]==="i"&&aa[3]==={k:"hk",j:"hj",c:"hc",b:"hb",m:"hm"}[aa[0]],{helper:m[2],arguments:aa});calls.push({endpoint:j,local:m[1],helper:m[2],arguments:aa});}
ok("ten-full-helper-calls",calls.length===10);ok("all56-helper-arguments",calls.reduce((s,x)=>s+x.arguments.length,0)===56);
const fields=P.spine(P.prop(ds[0].result));ok("four-common-plus-four-row-choice",fields.length===5);
for(const[j,t]of ["carry k (i+1)=0","carry j (i+1)=1","carry c (i+1)=0","carry b (i+1)=1"].entries())ok("complete-common-"+j,nf(fields[j].raw)===nf(t));
const rows=ors(fields[4]),values=[[2,5,12,5,10,1,1,0,1],[3,5,12,5,11,1,1,1,0],[11,6,13,7,15,0,1,1,0],[12,6,13,7,15,0,1,1,1]];
ok("four-complete-branches",rows.length===4);
rows.forEach((r,j)=>{const f=P.spine(r),v=values[j],expected=["f i="+v[0],"k i="+v[1],"j i="+v[2],"c i="+v[3],"b i="+v[4],"backCarry k W (i+1)="+v[5],"backCarry j W (i+1)="+v[6],"backCarry c W (i+1)="+v[7],"backCarry b W (i+1)="+v[8]];ok("nine-fields-"+j,f.length===9);f.forEach((x,k)=>ok("row-"+j+"-field-"+k,nf(x.raw)===nf(expected[k])));
const [out,k,jn,c,b,kb,jb,cb,bb]=v;ok("row-"+j+"-KJ-balance",jn===2*k+1+kb);ok("row-"+j+"-JC-balance",c+20===2*jn+jb);ok("row-"+j+"-CB-balance",b===2*c+cb);ok("row-"+j+"-BF-balance",out+20===2*b+1+bb);});
const mix=P.spine(P.prop(ds[1].result));ok("mixed-common-plus-two-phases",mix.length===3&&nf(mix[0].raw)===nf("m i=k i+10")&&nf(mix[1].raw)===nf("carry m (i+1)=1"));
const mr=ors(mix[2]);ok("both-M-phases",mr.length===2&&nf(mr[0].raw)===nf("k i=5 ∧ m i=15")&&nf(mr[1].raw)===nf("k i=6 ∧ m i=16"));
ok("mixed-incoming-ports-kept-distinct",nf(binder(ds[1],"hLower"))===nf("carry m i=0")&&nf(binder(ds[1],"hPreviousBack"))===nf("backCarry m N (i-1)=1"));
ok("no-misapplied-offset14",!O.source.raw.includes("physical_matched_growing_offset"));
ok("no-following-M-reflected-choice",!ds[1].result.includes("backCarry m N (i+1)="));
ok("no-ray-or-guard",!O.source.raw.includes("ray_impossible")&&!ds.some(x=>/Guard|Palindrome/.test(x.domain)));
ok("explicit-integer-branching",ds[0].body.includes("rcases hChoices with hTwo | hThree | hEleven | hTwelve")&&ds[0].body.includes("by_cases hZero : carry j (i+1)=0")&&ds[0].body.includes("by_cases hZero : carry k (i+1)=0"));
ok("no-next-room-added",!ds[0].domain.includes("i+1<W")&&!ds[1].domain.includes("i+1<N"));
ok("all36-audit-arguments",ds.reduce((s,x)=>s+x.names.length,0)===36);
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw+O.audit.raw)));
ok("source-only-no-old-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=["Full23 keeps current lower1001/reflected0101 and four actual nongrowing maps.","F current2/3/11/12 determines four complete K/J/C/B rows with every reflected-after bit retained.","All cases share following lower0101; no current small coefficient is used to assign an unrelated following reflected bit.","K/J current values are5/12 or6/13, preserving the difference between F2 andF3 and between F11 andF12.","Full13 uses the mixed lowerM0/previous reflectedM1/current reflectedM1 inlet explicitly.","The mixed growing equation gives M=K+10 and following lowerM1, hence both M15/M16 alternatives.","No constraint is placed on the following reflectedM bit.","Accepted equal-inlet offset14 is intentionally not invoked because its hypotheses do not match this mixed phase.","No ray, palindrome or future guard is assumed in either public endpoint.","All36 audit arguments and ten helper calls/56 arguments are complete.","All four helpers are literal from selected4700; its prior823 proof scope is reused, not replayed.","Source-only checks are distinct from native Lean admission."];
return{schema:"p196-seven-four-seven-older-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,helper_calls:calls,helper_arguments:56,audit_arguments:36,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}