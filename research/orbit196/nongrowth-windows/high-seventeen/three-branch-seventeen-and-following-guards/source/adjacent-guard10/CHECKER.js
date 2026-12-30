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
vp("Foundation",I.foundation);vp("Double",I.double);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example"),b=d.body,full=I.module+"."+I.endpoint;
ok("full10",d.names.length===10&&d.names.join(" ")==="s v L i hs hRoom hPrevious hSeven hPreviousGuard hGuard");
ok("complete-header-literal",d.header===I.header);
ok("complete-proof-literal",b===I.proof.trim());
ok("complete-audit-type",a.result==="∀ "+d.domain+", "+d.result);
ok("full10-applied-audit",O.audit.raw.includes("exact "+full+" "+d.names.join(" ")));
ok("source-audit-axiom-queries",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+full));
ok("ordinary-two-imports",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(I.imports.map(x=>"import "+x)));
ok("required-namespaces-open",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&O.audit.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
const binder=n=>d.groups.find(g=>g.names.includes(n)).type;
ok("only-S-admissibility",nf(binder("hs"))===nf("Admissible L s")&&!d.domain.includes("Admissible L v"));
ok("exact-positive-current-room",nf(binder("hRoom"))===nf("0<i ∧ i<L"));
ok("no-next-room-premise",!nf(d.domain).includes("i+1<L"));
ok("previous-only-lower-bound",nf(binder("hPrevious"))===nf("9≤s (i-1)"));
ok("current-seven",nf(binder("hSeven"))===nf("s i=7"));
const guardPrev="_root_.Direct196Nongrowth.DoubleLowGuard (s (i-1)) (carry s (i-1)+backCarry s L ((i-1)+1)) (carry v (i-1)+backCarry v L ((i-1)+1))";
const guardCurrent="_root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+backCarry s L (i+1)) (carry v i+backCarry v L (i+1))";
ok("full-correlated-previous-guard",nf(binder("hPreviousGuard"))===nf(guardPrev));
ok("full-correlated-current-guard",nf(binder("hGuard"))===nf(guardCurrent));
const calls=[
{name:"backCarry_bounded",arity:4,start:"backCarry_bounded s",end:"\n  have hHigh",args:["s","L","(i+1)","hs.2.2.1"]},
{name:"back_column_equation",arity:5,start:"back_column_equation s",end:"\n  have hBackZero",args:["s","L","i","hs.2.2.2.1","hRoom.2"]},
{name:"column_equation",arity:2,start:"column_equation s (i-1)",end:"\n  rw [hIndex",args:["s","(i-1)"]},
{name:"output_bounded",arity:2,start:"output_bounded s",end:"\n  have hPreviousNine",args:["s","(i-1)"]}];
for(const[j,x]of calls.entries()){const D=P.decl(I.foundation.raw,"theorem "+x.name),at=b.indexOf(x.start),end=b.indexOf(x.end,at),aa=args(b.slice(at+x.name.length,end));ok("complete-Foundation-call-"+j,D.names.length===x.arity&&aa.length===x.arity&&aa.join(" ")===x.args.join(" "));}
const back=P.decl(I.foundation.raw,"theorem backCarry_bounded"),eq=P.decl(I.foundation.raw,"theorem back_column_equation"),lo=P.decl(I.foundation.raw,"theorem column_equation"),out=P.decl(I.foundation.raw,"theorem output_bounded");
ok("Foundation-backbit",nf(back.result)===nf("backCarry q L i≤1"));
ok("Foundation-back-equation",nf(eq.result)===nf("backOutput q L i+10*backCarry q L i=q i+backCarry q L (i+1)"));
ok("Foundation-low-equation",nf(lo.result)===nf("output q i+10*carry q (i+1)=q i+carry q i"));
ok("Foundation-output-nine",nf(out.result)===nf("output q i≤9"));
ok("guard-seven-carry-condition",I.double.raw.includes("(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)")&&7%5===2);
ok("guard-seven-rewrite-only-at-current-row",b.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hSeven] using hGuard"));
ok("current-low-zero-from-nonnegative-sum",b.includes("have hZero := hGuardSeven.1")&&b.includes("have hLowZero : carry s i=0 := by"));
ok("current-back-zero-from-current-seven-and-next-bit-bound",7+1<10&&b.includes("have hBackZero : backCarry s L i=0 := by omega"));
ok("predecessor-index-normalized",b.includes("have hIndex : i-1+1=i := by omega")&&b.includes("rw [hIndex,hLowZero] at hLow"));
ok("previous-nine-and-lower-zero-derived",b.includes("have hPreviousNine : s (i-1)=9 := by omega")&&b.includes("have hPreviousLow : carry s (i-1)=0 := by omega"));
ok("guard-nine-zero-inlet-impossible",I.double.raw.includes("(a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))")&&9%5===4&&0!==1&&0!==2);
ok("same-current-back-pulled-to-previous-guard",b.includes("hPreviousNine,hPreviousLow,hBackZero] at hPreviousGuard"));
ok("no-raw-seven-residue-exclusion",!b.includes("double_guard_excludes_three"));
ok("no-growing-or-nongrowing-assumption",!d.domain.includes("nextColumns")&&!d.domain.includes("carry s L"));
ok("no-private-proof-copy",(O.source.raw.match(/^private theorem /gm)||[]).length===0);
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw))&&!(/\b(sorry|admit|axiom)\b/.test(O.audit.raw)));
ok("source-only",I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"The complete full10 statement requires only S-admissibility, a positive in-range current index, previous coefficient at least nine, current seven, and the exact two adjacent DoubleLowGuards.",
"No V-admissibility, growing/nongrowing clock, transition map, next-index room or tail assumption is introduced.",
"The current-seven guard forces the actual lower/current-next-reflected sum zero; nonnegativity gives lowerS_i zero.",
"The actual backward equation at i and the next reflected bit bound force current reflectedS_i zero. No next reflected bit is inferred from a small current coefficient.",
"After the valid predecessor-index normalization, the ordinary column equation and output bound force previous coefficient nine and previous lower carry zero.",
"The previous coefficient-nine guard then has its first carry sum zero, which is impossible. The other guard's V carry sum remains unrestricted beyond its original predicate.",
"All thirteen Foundation arguments and all ten applied audit arguments are checked; the exact imported guard definition is retained.",
"The source generalizes only the final adjacent-guard argument of bdf8; it does not replay any growing-row supplier, census or native action.",
"Two complete builds and reports are compared separately. These are source/structural checks, not Lean compilation or admission."
];
return{schema:"p196-adjacent-seven-guard-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,calls,foundation_arguments:13,audit_arguments:10,native:0,source_corrections:0,audit_corrections:0,old_suite_replay:0};
}
