"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],callRecords=[],scalarRecords=[];
function ck(p,label,detail){checks.push({label,pass:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(label);}
function eq(a,b,label){ck(a===b,label,a===b?undefined:{actual:a,expected:b});}
const norm=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g," ").trim();
function add(a,b,k=1){const r={...a};for(const[n,v]of Object.entries(b))r[n]=(r[n]||0)+k*v;for(const n of Object.keys(r))if(r[n]===0)delete r[n];return r;}
function same(a,b){return [...new Set([...Object.keys(a),...Object.keys(b)])].every(k=>(a[k]||0)===(b[k]||0));}
function mul(a,b){const av=Object.keys(a).filter(k=>k!=="_"),bv=Object.keys(b).filter(k=>k!=="_");if(av.length&&bv.length)throw Error("nonlinear scalar");const c=av.length?b._||0:a._||0,p=av.length?a:b;const out={};for(const[k,v]of Object.entries(p))if(v*c)out[k]=v*c;return out;}
function affine(s,vars){
 const tok=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];eq(tok.join(""),s.replace(/\s/g,""),"affine tokens "+s);let p=0;
 function atom(){const t=tok[p++];if(t==="("){const x=expr();if(tok[p++]!==")")throw Error("scalar paren");return x;}if(/^\d+$/.test(t))return Number(t)?{_:Number(t)}:{};if(!vars.includes(t))throw Error("unknown scalar "+t);return {[t]:1};}
 function term(){let x=atom();while(tok[p]==="*"){p++;x=mul(x,atom());}return x;}
 function expr(){let x=term();while(tok[p]==="+"){p++;x=add(x,term());}return x;}
 const out=expr();eq(p,tok.length,"scalar expression fully consumed");return out;
}
function prop(s,vars){s=norm(s);if(s.includes("≠"))return {logical:s,facts:[]};const m=/^(.*?)\s*(≤|=)\s*(.*?)$/.exec(s);if(!m)throw Error("scalar relation "+s);const l=affine(m[1],vars),r=affine(m[3],vars);return {facts:m[2]==="≤"?[add(r,l,-1)]:[add(l,r,-1),add(r,l,-1)]};}
function unwrap(s){s=s.trim();while(s[0]==="("){let n=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;if(s[i]===")"&&--n===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function split(s,token){s=unwrap(s);let stack=[];const close={")":"(","]":"[","}":"{","⟩":"⟨"};for(let i=0;i<s.length;i++){if(!stack.length&&s.startsWith(token,i))return[s.slice(0,i).trim(),s.slice(i+token.length).trim()];const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("logic delimiter");}return null;}
function project(s,path){for(const p of path){const z=split(s,"∧");if(!z)throw Error("projection");s=z[p-1];}return unwrap(s);}
function conjunctions(s){const z=split(s,"∧");return z?[z[0],...conjunctions(z[1])]:[unwrap(s)];}
function readArgs(src,pos,n){let i=pos;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};while(out.length<n){while(/\s/.test(src[i]||""))i++;const b=i;if("([{⟨".includes(src[i])){const stack=[src[i++]];while(stack.length){const c=src[i++];if(c===undefined)throw Error("argument EOF");if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("argument brackets");}}else{const m=/^[A-Za-z_0-9][A-Za-z_0-9.']*/.exec(src.slice(i));if(!m)throw Error("argument token");i+=m[0].length;}out.push(src.slice(b,i));}return out;}
function call(c,src=input.source){const m=src.indexOf(c.marker);ck(m>=0,c.label+" marker");const p=src.indexOf(c.target,m);ck(p>=0,c.label+" target");const args=readArgs(src,p+c.target.length,c.args.length);args.forEach((x,i)=>eq(norm(x),norm(c.args[i]),c.label+" operand "+(i+1)));callRecords.push({...c,actual_args:args,arity:args.length});}
for(const [label,raw,pin]of [["source",input.source,input.source_pin],["audit",input.audit,input.audit_pin],["donor",input.donor.raw,input.donor.pin],["foundation",input.foundation.raw,input.foundation.pin],["prior independent",input.donor_peer.raw,input.donor_peer.pin]]){
 const p=H.textPin(raw);for(const k of ["bytes","sha256","git_blob"])eq(p[k],pin[k],label+" "+k);
}
const name=input.ledger.endpoint,module=input.ledger.module,sig=U.signature(input.source,name),auditSig=U.signature(input.audit,"","example");
eq(sig.names.length,17,"full17 arity");eq(JSON.stringify(sig.names),JSON.stringify(input.ledger.args),"exact17 caller order");
eq(norm(sig.source_type),norm(input.expected_signature),"complete public17 type");
eq(norm(auditSig.source_type),norm(sig.source_type),"complete applied imported audit type");
eq((input.source.match(/^import .+$/gm)||[]).join("\n"),"import P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds","only parent15 import");
eq((input.audit.match(/^import .+$/gm)||[]).join("\n"),"import "+module,"audit exact module");
ck(input.source.includes("namespace "+module),"full namespace");
ck(input.audit.includes("#print axioms "+module+"."+name),"fully qualified imported query");
eq((input.source.match(/^theorem /gm)||[]).length,1,"one public endpoint");
eq((input.source.match(/^private theorem /gm)||[]).length,8,"three old and five new private helpers");
eq((input.source.match(/^#print axioms /gm)||[]).length,1,"one source query");
eq((input.audit.match(/^#print axioms /gm)||[]).length,1,"one imported query");
ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(norm(input.source).replace(/#print axioms [A-Za-z_.]+/g,"")),"no hole/custom axiom/unsafe");
for(const h of input.literal_helper_names)eq(U.decl(input.source,h),U.decl(input.donor.raw,h),h+" literal existing helper");
const parent=U.signature(input.donor.raw,"nongrowing_one_zero_reflected_bounds");
eq(parent.names.length,15,"parent complete15 API");
const arms=split(project(parent.returnType,[2,2]),"∨");ck(!!arms,"parent retains both alternatives");
eq(norm(project(arms[0],[2,2,1])),"u i ≤ 9","parent first upper9");
eq(norm(project(arms[0],[2,2,2,2,1])),"v i + 10 * carry u (i + 1) = 2 * u i + 1 + carry u (L - (i + 1))","parent exact U balance");
eq(norm(project(arms[0],[2,2,2,2,2,1])),"r i + 10 * (carry v (i + 1) + 1) = 2 * v i + carry v (L - (i + 1))","parent exact V balance");
const nine=split(project(arms[0],[2,2,2,2,2,2]),"→");eq(norm(nine[0]),"u i = 9","parent nine implication premise");
const nineFields=conjunctions(nine[1]);eq(nineFields.length,8,"parent nine implication complete eight fields");eq(norm(nineFields[5]),"r i = 9","exact sixth field Rnine");
eq(norm(project(arms[1],[1])),"carry u (L - i) = 1","other parent arm contradicts retained U reflected0");
for(const c of input.calls)call(c);
call({marker:"  exact",target:module+"."+name,args:input.ledger.args,label:"full17 imported audit"},input.audit);
for(const s of [
 "have hRB : backCarry r L i = 1 := hReflected.2.2",
 "rw [hUL] at hULo hUHi",
 "rw [hVL, Nat.add_zero] at hVLo hVHi",
 "rw [hRL, Nat.add_zero] at hRLo hRHi",
 "rw [hRB] at hRBLo",
 "rw [hRL, hRB, Nat.add_zero] at hREq",
 "rcases hUNinePorts hNine with ⟨_, _, _, _, _, hRNine, _, _⟩",
 "simpa only [hRN] using hREq",
 "simpa only [hUN, Nat.mul_zero, Nat.add_zero] using hUEq",
 "simpa only [hVHigh.2] using hVEq",
 "exact ⟨hUSeven, hUEight, hVHigh.1, hRHigh, hUN, hVHigh.2, hRN,\n      hUFinal, hVFinal, hRFinal⟩"
])ck(norm(input.source).includes(norm(s)),"physical binding: "+s.split("\n")[0]);
const resultFields=conjunctions(sig.returnType);eq(resultFields.length,10,"ten exact conclusion fields");
const expectedFields=["7 ≤ u i","u i ≤ 8","15 ≤ v i","10 ≤ r i","carry u (i + 1) = 0","carry v (i + 1) = 1","carry r (i + 1) = 1","v i = 2 * u i + 1 + carry u (L - (i + 1))","r i + 20 = 2 * v i + carry v (L - (i + 1))","nextColumns r L i + 20 = 2 * r i + carry r (L - (i + 1))"];
resultFields.forEach((f,i)=>eq(norm(f),expectedFields[i],"conclusion field "+(i+1)));
ck(!sig.binderText.includes("i + 1 < L")&&!sig.binderText.includes("0 < i"),"strict current room only");
ck(!sig.binderText.includes("DoubleLowGuard")&&!sig.binderText.includes("Canonical"),"no added guard or actual history");
for(const c of input.scalar_contracts){
 const s=U.signature(input.source,c.name),vars=[],premises={};
 for(const g of s.groups){const p=g.indexOf(":"),ns=g.slice(1,p).trim().split(/\s+/),t=g.slice(p+1,-1).trim();if(t==="Nat")vars.push(...ns);else{eq(ns.length,1,c.name+" one premise binder");premises[ns[0]]=t;}}
 eq(JSON.stringify(vars),JSON.stringify(c.variables),c.name+" exact Nat variables");ck(vars.length<=4,c.name+" at most four Nat variables");
 eq(JSON.stringify(Object.keys(premises)),JSON.stringify(Object.keys(c.expected_premises)),c.name+" complete source premise list");
 let facts=vars.map(v=>({[v]:1}));
 for(const[n,t]of Object.entries(premises)){eq(norm(t),norm(c.expected_premises[n]),c.name+" exact premise "+n);facts.push(...prop(t,vars).facts);}
 eq(norm(s.returnType),norm(c.expected_return),c.name+" exact source result");
 if(c.case_assumption)facts.push(...prop(c.case_assumption,vars).facts);
 const derivations=[];
 for(const st of c.steps){
  let out={};
  if(st.kind==="sum"){for(const[idx,k]of st.terms){ck(Number.isInteger(idx)&&idx>=0&&idx<facts.length,c.name+" existing certificate fact");ck(Number.isSafeInteger(k)&&k>=0,c.name+" nonnegative integer multiplier");out=add(out,facts[idx],k);}}
  else{ck(st.from>=0&&st.from<facts.length,c.name+" rounding fact exists");const f=facts[st.from],d=st.divisor;ck(Number.isSafeInteger(d)&&d>0,c.name+" positive divisor");for(const[k,v]of Object.entries(f)){if(k!=="_")ck(v%d===0,c.name+" divisible variable "+k);out[k]=k==="_"?Math.floor(v/d):v/d;}}
  ck(same(out,st.result),c.name+" exact unbounded affine step",{computed:out,expected:st.result});facts.push(st.result);derivations.push(st);
 }
 let clauses=0;for(const g of c.goals){for(const f of prop(g,vars).facts){ck(facts.some(x=>same(x,f)),c.name+" certified "+g);clauses++;}}
 if(c.mode==="direct")eq(norm(c.goals.join(" ∧ ")),norm(s.returnType),c.name+" all source goals covered");
 else{
  ck(U.decl(input.source,c.name).includes("by_cases hSmall : r ≤ 9"),"R small branch explicit");
  ck(U.decl(input.source,c.name).includes("exact False.elim (hNot hZ)"),"R nine-output contradicts exact caller");
  eq(c.logical_exclusion.type,premises.hNot,"exact non-nine premise");
  eq(c.logical_exclusion.derived,"z = 9","certified output contradiction");
  eq(c.logical_exclusion.else_goal,norm(s.returnType),"Nat complement gives returned lower10");
 }
 scalarRecords.push({name:c.name,variables:vars.length,source_premises:premises,source_result:s.returnType,derivations,certified_goal_clauses:clauses,enumeration:false,old_proof_replay:false});
}
findings.push(
 {topic:"domain",finding:"Full17 retains three SAME-width admissible rows, only i<L, three NG clocks, two current maps, lower100, reflected011 and exact non-nine output. No G admissibility or future guard is required."},
 {topic:"reuse",finding:"The existing public full15 is applied with its first reflected alternative. Its proof is not replayed; Root18/10 is bound and all three private physical helpers are literal."},
 {topic:"reflected_indices",finding:"Public reflected ports are literal carry expressions atL-i andL-(i+1). The reused DecimalZeroGap backCarry definition is exactly that index."},
 {topic:"R_high",finding:"Actual reflectedR1 and its after-bit bound giveR>=9. R9 forces afterRlow0/afterRback1 and output9 through the actual NG balance, contradicting the supplied exclusion."},
 {topic:"U_upper",finding:"The old full15 U9 implication would giveR9, so R>=10 and the retained U<=9 forceU<=8."},
 {topic:"V_high",finding:"The SAME V-to-R balance, ordinary window and free afterVback bit force afterVlow1 andV>=15."},
 {topic:"lower_ports",finding:"U<=8 with incoming lowerU1 forces afterUlow0. R>=10 with its actual ordinary window and bit bound forces afterRlow1. All three after lower carries are011."},
 {topic:"U_lower",finding:"The exact U balance after lowerU0 and V>=15 givesU>=7; no old incoming coefficient bound is used."},
 {topic:"balances",finding:"All three current NG balances are returned after only derived lower-carry substitution. The three following reflected carries remain free."},
 {topic:"remaining_branches",finding:"Both U7 andU8 remain. No extra selectedr6 hypothesis or unconditional original-history exclusion is asserted."},
 {topic:"certificates",finding:"Five new scalar contracts are checked by exact nonnegative affine combinations and integer rounding over all Nat, without finite enumeration or a solver replay."},
 {topic:"qualification",finding:"One source construction and one author comparison only. Lean source/audit compilation, execution, admission and native authority remain unbound."}
);
return U.json({schema:"reflected011-high-exit-author-report-v1",status:"PASS_SOURCE_AUTHOR_UNCOMPILED",source:input.source_pin,audit:input.audit_pin,summary:{checks:checks.length,findings:findings.length,full_arity:17,conclusion_fields:10,calls:callRecords.length,operands:callRecords.reduce((n,c)=>n+c.arity,0),new_all_nat_contracts:scalarRecords.length,affine_steps:scalarRecords.reduce((n,c)=>n+c.derivations.length,0),goal_clauses:scalarRecords.reduce((n,c)=>n+c.certified_goal_clauses,0),source_constructions:1,author_comparisons:1,failed_comparisons:0,source_edits:0,audit_edits:0,old_proof_replays:0,native:null},checks,findings,callRecords,scalarRecords,caller_ledger:input.ledger,qualification:"SOURCE_ONLY_UNCOMPILED; no independent source review or actual/native execution is claimed."});
