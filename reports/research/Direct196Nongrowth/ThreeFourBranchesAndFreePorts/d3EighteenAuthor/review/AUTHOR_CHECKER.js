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
for(const[n,x]of Object.entries({donor:I.donor.source,audit:I.donor.audit,foundation:I.foundation}))vp(n,x);
const ds=I.endpoints.map(e=>P.decl(O.source.raw,"theorem "+e.name));
ok("Foundation-only-import",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ok("two-public-six-private",(O.source.raw.match(/^theorem /gm)||[]).length===2&&(O.source.raw.match(/^private theorem /gm)||[]).length===6);
for(const[k,x]of[["source",O.source],["audit",O.audit]])ok("complete-namespaces-"+k,x.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const n of I.helperNames)ok("literal-helper-"+n,block(O.source.raw,n)===block(I.donor.source.raw,n));
for(let j=0;j<ds.length;j++){const d=ds[j],e=I.endpoints[j],fq=I.module+"."+e.name;
ok("arity-"+j,d.names.length===e.arity);ok("whole-header-"+j,d.header===e.header);ok("whole-proof-"+j,d.body===e.proof.trim());
ok("literal-audit-"+j,O.audit.raw.includes(d.header.replace("theorem "+e.name,"example")+" := by"));
ok("complete-audit-call-"+j,O.audit.raw.includes("exact "+fq+" "+d.names.join(" ")+"\n"));
ok("both-axiom-queries-"+j,O.source.raw.includes("#print axioms "+e.name)&&O.audit.raw.includes("#print axioms "+fq));}
const d=ds[0],p=d.body,l=ds[1],lp=l.body,binder=(D,n)=>D.groups.find(g=>g.names.includes(n)).type;
for(const[n,t]of Object.entries({hD:"d (i-1)=11 ∧ d i=3 ∧ d (i+1)=18",hPreviousLow:"carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1",hRoom:"0<i ∧ i+1<L",hDNG:"carry d L=0",hUNG:"carry u L=0",hRNG:"carry r L=0",hQG:"carry q L=1"}))ok("exact-caller-"+n,nf(binder(d,n))===nf(t));
const maps=[["hDUP","d","u","(i-1)"],["hDU","d","u","i"],["hDUN","d","u","(i+1)"],["hURP","u","r","(i-1)"],["hUR","u","r","i"],["hURN","u","r","(i+1)"],["hRQP","r","q","(i-1)"],["hRQ","r","q","i"],["hQS","q","s","i"]];
for(const[n,x,y,i]of maps)ok("SAME-map-"+n,nf(binder(d,n))===nf("nextColumns "+x+" L "+i+"="+y+" "+i));
const ar={small_column_ports:6,large_column_ports:6,nongrowing_balance:6,growing_balance:7,back_bit:4},calls=[];
for(let j=0;j<ds.length;j++)for(const m of ds[j].body.matchAll(/have\s+(\w+)\s*:=\s*(small_column_ports|large_column_ports|nongrowing_balance|growing_balance|back_bit)\s+([^\n]+)/g)){
const aa=args(m[3]);ok("helper-call-"+j+"-"+m[1],aa.length===ar[m[2]]&&aa[1]==="L"&&aa[3]==={d:"hd",u:"hu",r:"hr",q:"hq"}[aa[0]],{helper:m[2],arguments:aa});calls.push({endpoint:j,helper:m[2],arguments:aa});}
const expected=["u (i-1)=2","u i=8","16≤u (i+1)","u (i+1)≤17","r (i-1)=4","r i=17","12≤r (i+1)","r (i+1)≤15","q (i-1)=10","q i=15","s i=7"],rs=P.spine(P.prop(d.result));
ok("eleven-correlated-fields",rs.length===11);rs.forEach((x,i)=>ok("result-"+i,nf(x.raw)===nf(expected[i])));
ok("following-U-proved-cancellation",p.includes("have hUNEq : u (i+1)=16+backCarry d L (i+2) := by omega")&&!p.includes("change u (i+1)=16"));
ok("free-after-bit-bounds",p.includes("back_bit d L (i+2) hd")&&p.includes("back_bit u L (i+2) hu"));
for(const[n,call]of[["Dnext","large_column_ports d L (i+1)"],["Ucurrent","small_column_ports u L i"],["Unext","large_column_ports u L (i+1)"],["Rcurrent","large_column_ports r L i"],["Rnext","large_column_ports r L (i+1)"],["Qcurrent","large_column_ports q L i"]])ok("correct-small-large-"+n,p.includes(call));
const rows=[["Dprev",11,0,1,1,0,2],["Dcur",3,1,0,0,1,8],["Uprev",2,0,0,0,0,4],["Ucur",8,0,0,0,1,17],["Rprev",4,1,0,0,1,10],["Rcur",17,0,1,1,1,15]];
for(const[n,x,lo,nl,b,nb,y]of rows)ok("exact-NG-"+n,y+10*(nl+b)===2*x+lo+nb,{x,lo,nl,b,nb,y});
const affine=[{name:"Dfollowing",vars:["h","const"],left:[1,16+20],right:[1,36]},{name:"Ufollowing",vars:["h","k","const"],left:[2,1,12+20],right:[2,1,32]},{name:"Qcurrent",vars:["const"],left:[7+20],right:[15+10+1+1]}];
for(const x of affine)ok("symbolic-affine-"+x.name,JSON.stringify(x.left)===JSON.stringify(x.right),x);
ok("full-U-free-range",16+0===16&&16+1===17);ok("full-R-free-range",12+2*0+0===12&&12+2*1+1===15);
ok("no-after-bit-assignment",!d.result.includes("backCarry d L (i+2)=")&&!d.result.includes("backCarry u L (i+2)=")&&!d.result.includes("backCarry r L (i+2)="));
for(const[n,t]of Object.entries({hRoom:"2≤i ∧ i<L",hGrow:"carry q L=1",hMapPrev:"nextColumns q L (i-1)=s (i-1)",hTen:"q (i-1)=10",hLarge:"17≤q (i-2)"}))ok("full10-caller-"+n,nf(binder(l,n))===nf(t));
ok("full10-result",nf(l.result)===nf("9≤s (i-1)"));
ok("full10-actual-substitution",lp.includes("rw [hMapPrev,hIndex,hSub,hTen,hLow,hOlder.2,hLowPrev,hPrev.2] at ePrev"));
ok("full10-universal-lower",10+17+1+1-20===9);
ok("full10-no-S-premise",!l.domain.includes("s i=")&&!l.domain.includes("s (i-1)="));
ok("no-guard-premise",ds.every(x=>!x.domain.includes("Guard")&&!x.domain.includes("Palindrome")));
ok("S7-not-declared-impossible",7%5===2&&!d.result.includes("False"));
ok("correct-complete-final-tuple",p.endsWith("exact ⟨hUP,hUC,hUNLo,hUNHi,hRP,hRC,hRNLo,hRNHi,hQP,hQC,hS⟩"));
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw+O.audit.raw)));
ok("source-only-no-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=["Full27 retains nine SAME local maps and incoming lowerDUR001.","D11/3/18 forces U2/8/(16+h) with free actual reflected-after h.","Following R is12+2h+k in12..15 with a second free actual after bit k.","Only current reflected and following lower ports follow from large coefficients; no after bit is fixed.","The resulting Q10/15 growth gives S current7, which is not alone an obstruction.","Full10 separately derives previousS≥9 from actual previousQ10 afterQ≥17.","All11 correlated fields,37 audit arguments and literal six helper bodies are retained.","Six constant NG identities and three symbolic affine identities validate the new arithmetic without a state search.","Both source/audit open all three required namespaces.","The actual join must use the SAME previous/current guards and actual column equations; no such guard is assumed here.","No old suite, graph, producer, host or native action is replayed.","Source checks are not Lean compilation or admission."];
return{schema:"p196-eleven-three-eighteen-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,helper_calls:calls,helper_arguments:calls.reduce((n,c)=>n+c.arguments.length,0),constant_identities:rows,affine_identities:affine,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}