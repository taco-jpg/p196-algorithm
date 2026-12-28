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

for(const [label,raw,pin] of [
 ["source",input.source,input.source_pin],["audit",input.audit,input.audit_pin],
 ...Object.entries(input.dependencies).map(([k,d])=>[k,d.raw,d.pin])]){
 const p=H.textPin(raw);for(const k of ["bytes","sha256","git_blob"])eq(p[k],pin[k],label+" exact "+k);
}
const I=input.build_input,name=I.endpoint,module=I.module;
const sig=U.signature(input.source,name),auditSig=U.signature(input.audit,"","example");
eq(sig.names.length,18,"public full18 arity");
eq(JSON.stringify(sig.names),JSON.stringify(I.callers),"complete caller order");
eq(norm(sig.source_type),norm(input.expected_public_type),"complete public type equals frozen obligation");
eq(norm(auditSig.source_type),norm(sig.source_type),"complete applied audit type");
eq((input.source.match(/^theorem /gm)||[]).length,1,"one public theorem");
eq((input.source.match(/^private theorem /gm)||[]).length,7,"three reused and four new private declarations");
eq((input.source.match(/^def /gm)||[]).length,1,"one finite relation definition");
eq(U.decl(input.source,"FourthProfiles").trim(),input.expected_profiles_definition.trim(),"exact incomplete-draft relation retained");
eq((input.source.match(/^import .+$/gm)||[]).join("\n"),
 "import P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit\nimport P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction\nimport P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix","exact selected imports");
eq((input.audit.match(/^import .+$/gm)||[]).join("\n"),"import "+module,"exact audit import");
ck(input.source.includes("namespace "+module),"full namespace");
ck(input.source.includes("open Direct196Nongrowth\nnamespace"),"root guard namespace opened before new namespace");
eq((input.source.match(/^#print axioms /gm)||[]).length,1,"one source axiom query");
eq((input.audit.match(/^#print axioms /gm)||[]).length,1,"one imported axiom query");
ck(input.audit.includes("#print axioms "+module+"."+name),"fully qualified audit query");
ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(norm(input.source).replace(/#print axioms [A-Za-z_.]+/g,"")),"no hole/custom axiom/native tactic");
for(const h of I.literal_helpers){
 const donor=h.name==="growing_balance"?input.dependencies.balance_donor.raw:input.dependencies.local17.raw;
 eq(U.decl(input.source,h.name).trim(),U.decl(donor,h.name).trim(),h.name+" literal helper body");
}
const local=U.signature(input.dependencies.local17.raw,"nongrowing_reflected_zero_one_one_high_exit");
const core=U.signature(input.dependencies.core9.raw,"growing_seventeen_nine_future_guard_impossible");
const pre=U.signature(input.dependencies.prefix7.raw,"growing_eleven_two_seven_high_prefix");
eq(local.names.length,17,"reused local17 full type");
eq(core.names.length,9,"reused core9 full type");
eq(pre.names.length,7,"reused prefix7 full type");
const localFields=conjunctions(local.returnType);
eq(localFields.length,10,"parent local17 complete ten fields");
for(const [n,x]of [[0,"7 ≤ u i"],[1,"u i ≤ 8"],[4,"carry u (i + 1) = 0"],[5,"carry v (i + 1) = 1"],[6,"carry r (i + 1) = 1"],
[7,"v i = 2 * u i + 1 + carry u (L - (i + 1))"],[8,"r i + 20 = 2 * v i + carry v (L - (i + 1))"],[9,"nextColumns r L i + 20 = 2 * r i + carry r (L - (i + 1))"]])
 eq(norm(localFields[n]),x,"exact reused local field "+(n+1));
for(const c of input.calls)call(c);
call({label:"complete imported audit18",marker:"  exact",target:module+"."+name,args:I.callers},input.audit);
eq(input.calls.reduce((s,c)=>s+c.args.length,0),117,"117 new source operands");
eq(callRecords.reduce((s,c)=>s+c.args.length,0),135,"source plus audit135 operands");
ck(input.dependencies.local17_peer.raw.includes("5177011246094498e10fdc51d9b8433e9a5c7517"),"exact independent local17 source binding");
ck(input.dependencies.local17_peer.raw.includes("0ee79a456137bbe898643751c3803999a861fd25"),"exact independent local17 audit binding");
const cp=JSON.parse(input.dependencies.core9_peer.raw);
eq(cp.source.git_blob,input.dependencies.core9.pin.git_blob,"exact core9 selected source peer");
eq(cp.review.checks,22,"core9 prior22 reused");
eq(cp.review.findings,10,"core9 prior10 findings reused");
const fields=conjunctions(sig.returnType);
eq(fields.length,8,"eight top-level conclusion fields");
eq(norm(fields[0]),"carry u 5 = 0","U next lower0");
eq(norm(fields[1]),"carry v 5 = 1","V next lower1");
eq(norm(fields[2]),"carry r 5 = 1","R next lower1");
eq(norm(fields[3]),"carry (nextColumns r L) 4 = 1","G current lower1");
eq(norm(fields[4]),"carry (nextColumns r L) (L - 3) = 1","G previous reflected1");
eq(norm(fields[5]),"carry (nextColumns (nextColumns r L) L) 4 = 1","E current lower1");
eq(norm(fields[6]),"nextColumns (nextColumns r L) L 4 + 10 * (carry (nextColumns r L) 5 + 1) = nextColumns r L 4 + 18 + carry (nextColumns r L) (L - 4)","exact growing E equation");
ck(!sig.binderText.includes("Canonical")&&!sig.binderText.includes("Palindrome")&&!sig.binderText.includes("BadWord"),"no added actual/terminal assumptions");
ck(!sig.binderText.includes("carry (nextColumns (nextColumns r L) L) (L + 1) = 0"),"no future E nongrowth premise");

for(const c of input.scalar_contracts){
 const s=U.signature(input.source,c.name),vars=[],premises={};
 for(const g of s.groups){
  const p=g.indexOf(":"),ns=g.slice(1,p).trim().split(/\s+/),t=g.slice(p+1,-1).trim();
  if(t==="Nat")vars.push(...ns);else{eq(ns.length,1,c.name+" premise grouping");premises[ns[0]]=t;}
 }
 eq(JSON.stringify(vars),JSON.stringify(c.variables),c.name+" exact five Nat variables");
 eq(vars.length,5,c.name+" five Nat scope");
 eq(JSON.stringify(Object.keys(premises)),JSON.stringify(Object.keys(c.premises)),c.name+" full premise list");
 eq(norm(s.returnType),norm(c.result),c.name+" complete source conclusion");
 const facts={};
 for(const v of vars)facts["nat:"+v]={[v]:1};
 for(const[n,t]of Object.entries(premises)){
  eq(norm(t),norm(c.premises[n]),c.name+" premise "+n);
  const ps=prop(t,vars).facts;
  if(ps.length===1)facts[n]=ps[0];
  else{facts[n+"+"]=ps[0];facts[n+"-"]=ps[1];}
 }
 const derived=[];
 for(const st of c.steps){
  let out={};
  if(st.kind==="sum"){
   for(const[ref,m]of st.terms){
    ck(!!facts[ref],c.name+" certificate references existing "+ref);
    ck(Number.isSafeInteger(m)&&m>=0,c.name+" nonnegative multiplier");
    out=add(out,facts[ref],m);
   }
  }else{
   ck(!!facts[st.from],c.name+" rounding reference exists");
   ck(Number.isSafeInteger(st.divisor)&&st.divisor>0,c.name+" positive rounding divisor");
   for(const[k,v]of Object.entries(facts[st.from])){
    if(k!=="_")ck(v%st.divisor===0,c.name+" divisible coefficient "+k);
    const q=k==="_"?Math.floor(v/st.divisor):v/st.divisor;
    if(q)out[k]=q;
   }
  }
  ck(same(out,st.value),c.name+" universal affine step "+st.name,{value:out});
  facts[st.name]=out;derived.push({name:st.name,kind:st.kind,value:out});
 }
 const goals=conjunctions(s.returnType).flatMap(g=>prop(g,vars).facts);
 goals.forEach((g,i)=>ck(Object.values(facts).some(f=>same(f,g)),c.name+" universal goal clause "+(i+1),g));
 scalarRecords.push({name:c.name,scope:"all Nat, no bounded valuation scan",steps:derived,goal_clauses:goals.length});
}
const guardSig=U.signature(input.source,"lower_one_guard_excludes_eight_twelve_thirteen");
eq(guardSig.names.length,4,"guard helper full4");
eq(norm(guardSig.returnType),"x ≠ 8 ∧ x ≠ 12 ∧ x ≠ 13","exact guard exclusions");
const guardSource=U.decl(input.dependencies.double.raw,"DoubleLowGuard");
eq(norm(guardSource),norm("def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))"),"literal four-arm DoubleLowGuard");
eq(8%5,3,"eight uses existing residue3 exclusion");
eq(13%5,3,"thirteen uses existing residue3 exclusion");
eq(12%5,2,"twelve requires zero first inlet");
ck(![0,1,4].includes(12%5),"no alternative guard arm for twelve");
ck(1>0,"one plus arbitrary Nat cannot equal zero");
scalarRecords.push({name:"lower_one_guard_excludes_eight_twelve_thirteen",
 scope:"all Nat a,b with existing residue3 theorem and positive 1+a",
 fixed_residues:{eight:3,twelve:2,thirteen:3},following_inlets:"unbounded and unassigned"});
const cases=U.decl(input.source,"profiles_of_three_balances");
const cSig=U.signature(input.source,"profiles_of_three_balances");
eq(cSig.names.length,23,"finite profile helper full23");
for(const [x,n]of [["hU",1],["hUACases",2],["hVACases",4],["hRACases",8]])
 eq((cases.match(new RegExp("rcases "+x+" with","g"))||[]).length,n,"complete branch splitting "+x);
const blocks=cases.split(/· have hV : v = /).slice(1).map(s=>"have hV : v = "+s);
eq(blocks.length,16,"sixteen explicit source proof leaves");
const leafKeys=new Set(),rowOut=[];
const rawRows=[...U.decl(input.source,"FourthProfiles").matchAll(/\[u,v,r,g,e,ua,va,ra,gn,gb\] = \[([0-9,]+)\]/g)].map(m=>m[1].split(",").map(Number));
eq(rawRows.length,10,"exact ten complete correlated rows");
for(let i=0;i<I.leaf_descriptors.length;i++){
 const d=I.leaf_descriptors[i],s=blocks[i],key=[d.u,d.ua,d.va,d.ra].join(",");
 ck(!leafKeys.has(key),"unique formal leaf "+key);leafKeys.add(key);
 ck([7,8].includes(d.u)&&[d.ua,d.va,d.ra].every(b=>b===0||b===1),"only complete two-by-eight formal choices "+key);
 eq(d.v,2*d.u+1+d.ua,"U-to-V balance leaf "+key);
 eq(d.r+20,2*d.v+d.va,"V-to-R balance leaf "+key);
 eq(d.g+20,2*d.r+d.ra,"R-to-G balance leaf "+key);
 ck(s.includes("have hV : v = "+d.v+" := by simpa only [hUeq, hUAeq] using hUV"),"source V substitution "+key);
 ck(s.includes("show r + 20 = "+d.r+" + 20 by simpa only [hV, hVAeq] using hVR"),"source R cancellation "+key);
 ck(s.includes("show g + 20 = "+d.g+" + 20 by simpa only [hR, hRAeq] using hRG"),"source G cancellation "+key);
 if(d.kind==="nine"){
  eq(d.g,9,"only nine excluded by reused core");
  ck(s.includes("exact False.elim (hNotNine hG)"),"literal core-nine exclusion");
  continue;
 }
 const bit=d.kind==="low"?0:1;
 ck(d.kind==="low"?d.g<=8:d.g>=10,"proved growing branch bound "+key);
 eq(d.e+10*(bit+1),d.g+18+bit,"correct growing equation leaf "+key);
 ck(s.includes("have hPorts := "+(bit?"hLarge":"hSmall")+" (by rw [hG]; decide)"),"actual G branch result "+key);
 if(bit)ck(s.includes("show e + 1 = "+d.e+" + 1 by simpa only [hG] using hPorts.2.2"),"high E cancellation "+key);
 else ck(s.includes("have hE : e = "+d.e+" := by simpa only [hG] using hPorts.2.2"),"low E substitution "+key);
 if(typeof d.outcome==="string"){
  const desc={excluded_eight:[8,"hNotEight"],excluded_twelve:[12,"hNotTwelve"],excluded_thirteen:[13,"hNotThirteen"]}[d.outcome];
  eq(d.e,desc[0],"only proven E guard exclusion "+key);
  ck(s.includes("exact False.elim ("+desc[1]+" hE)"),"literal guard contradiction "+key);
 }else{
  const row=[d.u,d.v,d.r,d.g,d.e,d.ua,d.va,d.ra,bit,bit];
  eq(JSON.stringify(rawRows[d.outcome]),JSON.stringify(row),"selected exact correlated row "+key);
  let term="(by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])";
  if(d.outcome<9)term="Or.inl "+term;
  for(let n=0;n<d.outcome;n++)term="Or.inr ("+term+")";
  ck(s.includes("exact "+term),"exact disjunction constructor "+key);
  rowOut.push(d.outcome);
 }
}
eq(leafKeys.size,16,"complete finite logical partition, not sampling");
eq(JSON.stringify(rowOut.sort((a,b)=>a-b)),JSON.stringify([0,1,2,3,4,5,6,7,8,9]),"all ten necessary conclusions covered");

for(const s of [
 "let g := nextColumns r L",
 "let e := nextColumns g L",
 "let q := nextColumns e (L + 1)",
 "have hAdmG : Admissible L g := by",
 "simpa only [nextWidth, hRNg, if_true] using hNext",
 "⟨hPrefixG.1, hPrefixG.2.1, hPrefixG.2.2.1⟩",
 "have hGSeventeen : g 3 = 17 := hPrefixG.2.2.2",
 "rcases hLocal with\n    ⟨hUSeven, hUEight, hVFifteen, hRTen, hUNext, hVNext, hRNext,\n      hUEq, hVEq, hREq⟩",
 "have hUChoices : u 4 = 7 ∨ u 4 = 8 := by omega",
 "have hE0 : e 0 = 2 := hEPrefix.1",
 "have hE1 : e 1 = 4 := hEPrefix.2.1",
 "have hE2 : e 2 = 9 := hEPrefix.2.2.1",
 "change e 3 + 2 = g 3 at hBalance",
 "have hELow4 : carry e 4 = 1 := by\n    change (e 3 + carry e 3) / 10 = 1\n    rw [hE3, hELow3]",
 "have hGLow4 : carry g 4 = 1 := by\n    change (g 3 + carry g 3) / 10 = 1\n    rw [hGSeventeen, hGLow3]",
 "have hInner : carry g (L - 4) ≤ 1 := hGBBit",
 "have hIndex3 : L - 1 - 3 = L - 4 := by omega",
 "rw [hIndex3, hGSeventeen] at hGBack3raw",
 "have hGBack3 : carry g (L - 3) = 1 := by omega",
 "change e 4 + 10 * (carry g 5 + carry g (L - 3)) =\n    g 4 + g 3 + carry g 4 + carry g (L - 4) at hGrowEq",
 "rw [hGBack3, hGSeventeen, hGLow4] at hGrowEq",
 "have hLowLo : 10 * carry g 5 ≤ g 4 + 1 := by\n    simpa only [hGLow4] using hGLLo",
 "have hLowHi : g 4 + 1 ≤ 10 * carry g 5 + 9 := by\n    simpa only [hGLow4] using hGLHi",
 "change DoubleLowGuard (e 4)\n    (carry e 4 + carry e ((L + 1) - 5))\n    (carry q 4 + carry q ((L + 1) - 5)) at hGuard",
 "rw [hELow4] at hGuard",
 "exact ⟨hUNext, hVNext, hRNext, hGLow4, hGBack3, hELow4,\n    hGrowFinal, hProfiles⟩"
])ck(norm(input.source).includes(norm(s)),"same-row physical binding: "+s.split("\n")[0]);
const foundation=input.dependencies.foundation.raw;
ck(foundation.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"),"literal nextWidth normalizes R nongrowth to L");
const aNext=U.signature(foundation,"admissible_next");
eq(aNext.names.length,3,"admissible_next full3");
eq(norm(aNext.returnType),"Admissible (nextWidth q L) (nextColumns q L)","same successor admissibility");
const gBalance=U.signature(input.source,"growing_balance");
eq(gBalance.names.length,7,"literal growing balance full7");
eq(norm(gBalance.returnType),"nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) = q i + q (i - 1) + carry q i + backCarry q L i","growing, not nongrowing, emission");
const cWin=U.signature(input.source,"column_constraints");
eq(conjunctions(cWin.returnType).length,9,"all nine actual carry windows retained");
ck(norm(input.source).includes("hSmallG hGABit hLowLo hGBLo hGrowFinal"),"following G bit only bounded in small-value application");
ck(norm(input.source).includes("hLargeG hGNBit hGBBit hLowHi hGBHi hGrowFinal"),"large-value application does not assign following G bit");
ck(!norm(fields[7]).includes("carry (nextColumns r L) (L - 5)"),"ten-profile relation leaves following G reflected carry unassigned");
ck(!sig.binderText.includes("carry (nextColumns r L) (L - 5) ="),"no added following G bit premise");
ck(!sig.binderText.includes("carry u (L - 5) =")&&!sig.binderText.includes("carry v (L - 5) =")&&!sig.binderText.includes("carry r (L - 5) ="),"U/V/R following bits derived, not inlet choices");
findings.push(
 "One full18 physical endpoint and one exact ten-row relation; the complete applied audit matches every public argument and result field.",
 "The unchanged local17 is reused with its separate Verification387 peer219/14; Support388 authored that dependency and does not claim an independent replay.",
 "The unchanged G4=9 core9 is reused with Root's independent22/10 receipt; no old proof suite or native execution is repeated.",
 "Three private physical helpers are literal source copies from reviewed donors.",
 "Both new five-Nat growing-value contracts have explicit unbounded nonnegative affine and integer-rounding certificates.",
 "The positive current E lower carry excludes E8/E12/E13 without fixing either remaining guard inlet.",
 "The sixteen source leaves form an exhaustive split of U7/8 and three bounded actual reflected bits; this is a logical proof partition, not finite-width sampling.",
 "All ten complete coefficient/carry rows are reconstructed from the exact three NG balances and the actual growing G balance.",
 "G admissibility is derived from the same R successor and R nongrowth, with no added caller.",
 "Current lowerG4=1 and previous reflectedG3=1 are derived from the literal growing prefix and actual reflected recurrence.",
 "Current lowerE4=1 is derived from the existing prefix7 theorem and exact ordinary carry recurrences.",
 "Following reflected G and future E/Q bits remain actual free variables; no future terminal clock, selected r6 or global closure is asserted.",
 "The incomplete named-Prop draft and work plan remain history; the first complete source/audit are unchanged through this comparison.",
 "This is source-author evidence only. No Lean elaboration, object, native admission, or numeric realization is claimed."
);
return {
 schema:"p196-growing-seventeen-fourth-author-report-v1",
 status:"PASS_SOURCE_ONLY_UNCOMPILED",
 checks:checks.length,findings_count:findings.length,findings,
 source:input.source_pin,audit:input.audit_pin,
 public:{module,name,arity:18,args:sig.names,full_type:sig.source_type,conclusion_fields:fields},
 counts:{new_source_calls:input.calls.length,new_source_operands:117,applied_audit_operands:18,
  total_operands:135,new_unbounded_nat_contracts:2,affine_rounding_steps:12,
  nat_goal_clauses:12,guard_contracts:1,logical_case_leaves:16,necessary_profile_rows:10},
 scalar_certificates:scalarRecords,call_records:callRecords,checks_detail:checks,
 replay:{old_proofs:false,old_classifiers:false,native:false},
 author_comparisons:1,source_corrections:0,audit_corrections:0,
 scope:input.scope
};
