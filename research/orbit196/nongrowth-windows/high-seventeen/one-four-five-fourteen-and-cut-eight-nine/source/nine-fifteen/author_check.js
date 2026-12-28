function check(I){
const H=new Function(I.hash_helper+";return{utf8,gitBlob,sha256};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,project};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const B=I.build_input,O=I.outputs,checks=[],findings=[];const eq=(x,y)=>P.compact(x)===P.compact(y);
function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
for(const[n,o]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(z=>pin(o.raw)[z]===o.pin[z]),o.pin);
const decls={};
for(const key of ["future","older"]){
 const x=B[key],d=P.decl(O[key+"_source"].raw,"theorem "+x.endpoint),a=P.decl(O[key+"_audit"].raw,"example");
 decls[key]=d;
 ok(key+"-arity",d.names.length===x.arity,d.names);
 ok(key+"-full-domain",eq(d.domain,x.domain),pin(d.domain));
 ok(key+"-full-conclusion",eq(d.result,x.result),pin(d.result));
 ok(key+"-exact-proof",eq(d.body,x.proof),pin(d.body));
 ok(key+"-literal-audit-domain",eq(a.domain,d.domain),pin(a.domain));
 ok(key+"-literal-audit-conclusion",eq(a.result,d.result),pin(a.result));
 ok(key+"-all-audit-arguments",eq(a.body,"by exact "+x.module+"."+x.endpoint+" "+d.names.join(" ")),d.names);
 ok(key+"-axiom-print",O[key+"_source"].raw.includes("#print axioms "+x.endpoint)&&O[key+"_audit"].raw.includes("#print axioms "+x.module+"."+x.endpoint),"Axiom check remains native pending.");
 ok(key+"-fixed-options",O[key+"_source"].raw.includes(B.settings),pin(B.settings));
 ok(key+"-ordinary-Lean",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O[key+"_source"].raw),"No unproved or unsupported tactic.");
}
for(const key of ["future","older"]){
 const names=key==="future"?["back_bit","growing_balance","column_constraints"]:["back_bit","nongrowing_balance","column_constraints"];
 for(const n of names)ok(key+"-literal-helper-"+n,block(O[key+"_source"].raw,"private theorem "+n)===block(B.helper_donor.raw,"private theorem "+n),pin(block(B.helper_donor.raw,"private theorem "+n)));
}

const db=decls.older.body,df=decls.future.body;
ok("complete-growth10-call",P.compact(db).includes(P.compact("growing_next_bound_of_matched_previous m k N i 2 hm hMG hMK hRoom hMatched")),"SAME matched base2.");
ok("complete-NG21-call",P.compact(db).includes(P.compact("three_nongrowing_outputs_from_small_high_pair k j c b (N+1) (i+1) hk hj hc hKNG hJNG hCNG hKJ hJC hCB (by omega) (by omega) hKL hJL hKB hJB")),"Exact existing21.");
ok("K-bound-explicit-index",db.includes("change k (i+1)+backCarry m N i≤2+10 at hBound"),"Typed normalization.");
ok("old-small-high-excludes14",db.includes("have hKBound : k (i+1)≤12 := by omega")&&db.includes("have hKNine : k (i+1)=9 := by omega"),"Existing9or14 result.");
for(const q of ["k","j","c","b"])ok("older-normalized-column-"+q,db.includes("change "+q+" (i+1)≤18"),q);
for(const q of ["f","a","e"])ok("future-normalized-column-"+q,df.includes("change "+q+" (i+1)≤18"),q);
ok("C-B-actual-map",db.includes("rw [hCB] at hCEq")&&db.includes("b (i+1)=1+backCarry c (N+1) (i+2)"),"LowC1/backC0.");
ok("B-F-actual-map",db.includes("rw [hBF] at hBEq")&&db.includes("f (i+1)=2*b (i+1)+backCarry b (N+1) (i+2)"),"LowB0/backB0.");
for(const [h,map]of [["hFEq","hFA"],["hAEq","hAE"],["hEEq","hED"]])ok("actual-three-growth-"+map,df.includes("rw [hPrevious,"+map+"] at "+h),"SAME i+1 point.");
for(const [name,eqn]of [["hAExact","a (i+1)=f (i+1)+3"],["hEExact","e (i+1)=f (i+1)+12"],["hDExact","d (i+1)=f (i+1)+8"]])ok("new-identity-"+name,df.includes("have "+name+" : "+eqn+" := by omega"),eqn);
ok("older-result-fields",P.spine(P.prop(decls.older.result)).length===10,decls.older.result);
ok("future-result-fields",P.spine(P.prop(decls.future.result)).length===12,decls.future.result);
ok("full27-current-ports",decls.older.domain.includes("m i≤2+9*backCarry m N i")&&decls.older.domain.includes("carry c (i+1)=1 ∧ carry b (i+1)=0"),"Both matched M2/11 phases remain possible.");
ok("full20-previous-ports",decls.future.domain.includes("f i=12 ∧ backCarry f L i=1 ∧ carry f (i+1)=1")&&decls.future.domain.includes("a i=9 ∧ e i=14")&&decls.future.domain.includes("2≤f (i+1) ∧ f (i+1)≤5"),"No added tail premise.");
function aud(s,n){for(const m of s.matchAll(/(?:^|\n)example\b/g)){const a=P.decl(s.slice(m.index+(m[0][0]==="\n"?1:0)),"example");if(a.body.includes(n))return a;}throw Error("audit "+n);}
for(const [src,au,n,arity]of [[B.bounds,B.bounds_audit,"growing_next_bound_of_matched_previous",10],[B.bounds,B.bounds_audit,"three_nongrowing_outputs_from_small_high_pair",21],[B.root_return,B.root_return_audit,"after_fifteen_nine_twelve_thirteen",29],[B.support_small,B.support_small_audit,"nongrowing_three_zero_backs_small",18]]){
 const d=P.decl(src.raw,"theorem "+n),a=aud(au.raw,n);ok("bound-public-API-"+n,d.names.length===arity&&eq(d.domain,a.domain)&&eq(d.result,a.result),src.pin);
}
ok("future-Foundation-only",O.future_source.raw.split("\n").filter(s=>s.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","Only three-growth identity is new.");
const rows=[];
for(const x of [2,3,4,5])for(const bf of [0,1])for(const ba of [0,1])for(const be of [0,1]){
 const cF=Math.floor((x+bf)/10),lF=Math.floor((x+1)/10),a=x+13+cF-10*(lF+1);
 const cA=Math.floor((a+ba)/10),lA=Math.floor(a/10),e=a+9+cA-10*lA;
 const cE=Math.floor((e+be)/10),lE=Math.floor((e+1)/10),d=e+15+cE-10*(lE+1);
 const r={f:x,freeAfter:[bf,ba,be],a,e,d,back:[cF,cA,cE],low:[lF,lA,lE]};
 ok("explicit-four-values-free-bits-"+rows.length,a===x+3&&e===x+12&&d===x+8&&cF===0&&cA===0&&cE===1&&lF===0&&lA===0&&lE===1,r);rows.push(r);
}
for(const bc of [0,1])for(const bb of [0,1])ok("explicit-older-two-bits-"+bc+"-"+bb,2<=2*(1+bc)+bb&&2*(1+bc)+bb<=5,{B:1+bc,F:2*(1+bc)+bb});

for(const[n,o]of Object.entries({foundation:B.foundation,donor:B.helper_donor,bounds:B.bounds,bounds_audit:B.bounds_audit,root_return:B.root_return,root_return_audit:B.root_return_audit,support_small:B.support_small,support_small_audit:B.support_small_audit}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
for(const text of [
"Author-only ordinary source review; no Lean execution.",
"Complete older27 and future20 domains/results have literal imported audits.",
"Root10 and Root21 are reused unchanged, not re-proved.",
"Knext is at most12; the existing9or14 alternative therefore leaves9.",
"SAME actual NG equations yield Cnext0,Bnext1or2,Fnext2..5.",
"All four reflected C/B bit choices remain; no M phase is chosen.",
"The three-growth leaf has Fprevious12,Aprevious9,Eprevious14 and original actual carries.",
"It derives A=F+3,E=F+12,D=F+8, with next reflected0/0/1 and lower0/0/1.",
"The32 checks evaluate four already-derived values and eight free bit assignments; they do not run a census or producer.",
"Existing Root29 and Support18 are bound as future composition APIs only.",
"Actual24 F14four/five is not asserted by this generic pair; that attachment remains separate.",
"All six helper declarations are literal donor copies with no duplicate mathematical credit.",
"No hypothetical tail, whole-word realization, or actual196 occurrence is claimed.",
"No native, host, original-provider, ref, old graph, or old suite action occurred."
])findings.push({text});
return{schema:"p196-fifteen-twelve-next-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,rows,source:{future:O.future_source.pin,older:O.older_source.pin},audit:{future:O.future_audit.pin,older:O.older_audit.pin},native:0};
}