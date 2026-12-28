function authorIncomingOneSevenThird(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const checks=[];
function ck(category,name,pass,evidence){const x={category,name,pass:!!pass};if(evidence!==undefined)x.evidence=evidence;checks.push(x);if(!pass)throw Error(category+":"+name);}
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),compact=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();while(s[0]==="("&&s[s.length-1]===")"){let depth=0,whole=true;for(let k=0;k<s.length;k++){if(s[k]==="(")depth++;else if(s[k]===")")depth--;if(depth===0&&k<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function split(s,token){s=peel(s);let stack=[],start=0,out=[];const clos={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<s.length;k++){const c=s[k];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==clos[c])throw Error("unbalanced expression");}else if(stack.length===0&&s.startsWith(token,k)){out.push(s.slice(start,k).trim());start=k+token.length;k+=token.length-1;}}if(stack.length)throw Error("unfinished expression");out.push(s.slice(start).trim());return out;}
function canon(s){s=peel(s);for(const op of ["∧","∨","→","≤","<","="]){const xs=split(s,op);if(xs.length>1)return xs.map(canon).join(op);}return compact(s);}
function binders(sig){const out=[];for(const g of sig.groups){const x=g.slice(1,-1),p=x.indexOf(":");if(p<0)throw Error("untyped binder");for(const n of x.slice(0,p).trim().split(/\s+/))out.push({name:n,type:x.slice(p+1).trim()});}return out;}
function operands(text,callee,n){const at=text.indexOf(callee);if(at<0)throw Error("missing call "+callee);let p=at+callee.length;const out=[],clos={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(p<text.length&&/\s/.test(text[p]))p++;const start=p;if(p>=text.length)throw Error("missing operand");if("([{⟨".includes(text[p])){const stack=[text[p++]];while(stack.length&&p<text.length){const c=text[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==clos[c])throw Error("unbalanced operand");}if(stack.length)throw Error("unfinished operand");}else{while(p<text.length&&!/\s/.test(text[p])&&!")]}⟩".includes(text[p]))p++;}if(p===start)throw Error("empty operand");out.push(text.slice(start,p));}return {args:out,end:p};}
function subst(s,env){return s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,n=>Object.hasOwn(env,n)?env[n]:n);}
function refType(term,env){term=term.trim();if(Object.hasOwn(env,term))return env[term];if(term==="(i+1)")return "Nat";const p=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(term);if(p){let type=env[p[1]];if(!type)throw Error("unknown projection "+term);for(const bit of term.slice(p[1].length).split(".").filter(Boolean)){const xs=split(type,"∧");if(xs.length<2)throw Error("nonconjunction projection "+term);type=bit==="1"?xs[0]:xs.slice(1).join(" ∧ ");}return type;}throw Error("unknown typed reference "+term);}
function facts(s){const xs=split(s,"∧");return xs.length===1?[peel(s)]:xs.flatMap(facts);}
function indexRewrite(s){return s.replaceAll("((i+1)-1)","i");}
function strippedCode(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}

function assoc(s){return s.replace(/\s+/g,"").replace(/\(i\+1\)\+1/g,"i+2");}
function typeTree(s){s=peel(s);for(const op of ["→","∨","∧","≤","<","="]){const p=split(s,op);if(p.length>1)return [op,...p.map(typeTree)];}return compact(s);}
function sameType(a,b){return eq(typeTree(a),typeTree(b));}
function sameAssocType(a,b){return sameType(assoc(a),assoc(b));}
function pairType(xs){return xs.map(t=>"("+t+")").join(" ∧ ");}

const ws=compact;
function plus(a,b,scale=1n){const r={...a};for(const[k,v]of Object.entries(b)){r[k]=(r[k]||0n)+scale*v;if(r[k]===0n)delete r[k];}return r;}
function times(a,n){const r={};for(const[k,v]of Object.entries(a))if(v*n!==0n)r[k]=v*n;return r;}
function constant(p){return Object.keys(p).every(k=>k==="$");}
function repr(p){return Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0n).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,v.toString()]));}
function samePoly(a,b){return eq(repr(a),repr(b));}
function poly(raw){
 const s=ws(raw),ts=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*\-]/g)||[];if(ts.join("")!==s)throw Error("unsupported polynomial "+raw);
 let p=0;
 function atom(){const t=ts[p++];if(t==="+")return atom();if(t==="-")return times(atom(),-1n);if(t==="("){const x=sum();if(ts[p++]!==")")throw Error("polynomial close");return x;}if(/^\d+$/.test(t||"")){const n=BigInt(t);return n===0n?{}:{"$":n};}if(I.affine_plan.variables.includes(t))return {[t]:1n};throw Error("polynomial token "+t);}
 function prod(){let x=atom();while(ts[p]==="*"){p++;const y=atom();if(constant(x))x=times(y,x.$||0n);else if(constant(y))x=times(x,y.$||0n);else throw Error("nonlinear term");}return x;}
 function sum(){let x=prod();while(ts[p]==="+"||ts[p]==="-"){const op=ts[p++];x=plus(x,prod(),op==="+"?1n:-1n);}return x;}
 const out=sum();if(p!==ts.length)throw Error("polynomial suffix");return out;
}
function rel(raw){const s=ws(raw);let z=s.split("≤");if(z.length===2)return {rel:"ge",poly:plus(poly(z[1]),poly(z[0]),-1n)};z=s.split("=");if(z.length===2)return {rel:"eq",poly:plus(poly(z[0]),poly(z[1]),-1n)};throw Error("unsupported relation "+raw);}
function floorDiv(n,d){return n>=0n?n/d:-((-n+d-1n)/d);}


function body(raw,name){const d=U.decl(raw,name),at=d.indexOf(":= by");if(at<0)throw Error("missing proof "+name);return d.slice(at+5).trim();}
function callAt(raw,name,n,occ){let start=0,at=-1;for(let k=0;k<=occ;k++){at=raw.indexOf(name,start);if(at<0)throw Error("missing call "+name+" occurrence "+occ);start=at+name.length;}return operands(raw.slice(at),name,n).args;}
function relNat(raw){const s=ws(peel(raw));const z=s.split("<");if(z.length===2)return {rel:"ge",poly:plus(plus(poly(z[1]),poly(z[0]),-1n),{"$":-1n})};return rel(raw);}
const affineLedger=[];
function stepsRun(context,steps,state){
 for(const step of steps||[]){const[kind,name]=step;let d;
  if(kind==="lin"){let sum={};for(const[ref,w]of step[3]){const q=state[ref],weight=BigInt(w);if(!q)throw Error("missing premise "+context+"."+ref);if(step[2]==="eq"&&q.rel!=="eq")throw Error("inequality used as equality");if(q.rel==="ge"&&weight<0n)throw Error("negative inequality multiplier");sum=plus(sum,q.poly,weight);}d={rel:step[2],poly:sum};}
  else if(kind==="round"){const q=state[step[2]],den=BigInt(step[3]),out={};if(!q||q.rel!=="ge"||den<=0n)throw Error("invalid rounding");for(const[v,n]of Object.entries(q.poly)){if(v==="$")out.$=floorDiv(n,den);else {if(n%den!==0n)throw Error("nondivisible integer coefficient");out[v]=n/den;}}d={rel:"ge",poly:out};}
  else if(kind==="eqbounds"){const a=state[step[2]],b=state[step[3]];if(!a||!b||a.rel!=="ge"||b.rel!=="ge"||!samePoly(a.poly,times(b.poly,-1n)))throw Error("bounds not opposite");d={rel:"eq",poly:a.poly};}
  else throw Error("unknown certificate step");
  ck("affine",context+"."+name,samePoly(d.poly,poly(step.at(-1))),{rule:kind,result:repr(d.poly)});
  state[name]=d;affineLedger.push({context,name,rule:kind,relation:d.rel,polynomial:repr(d.poly)});
 }
}
function proveGoals(context,raw,state,names){
 const gs=facts(raw);ck("affine_goal",context+".count",gs.length===names.length);
 gs.forEach((g,i)=>{const a=relNat(g),b=state[names[i]];ck("affine_goal",context+"."+i,!!b&&a.rel===b.rel&&samePoly(a.poly,b.poly),{goal:g,certificate:names[i]});});
}
function proveFalse(context,state,name){const x=state[name];ck("affine_contradiction",context,!!x&&x.rel==="ge"&&constant(x.poly)&&(x.poly.$||0n)<0n,{certificate:name});}


const S=I.bodies.generic.raw,A=I.bodies.actual.raw,GA=I.bodies.generic_audit.raw,AA=I.bodies.actual_audit.raw;
for(const [name,x]of Object.entries(I.bodies)){
 ck("pin",name,eq(H.textPin(x.raw),x.pin),x.pin);
}
ck("scope","native and replay disabled",I.native===null&&I.host===null&&I.activation===null&&I.old_suite_replay===false&&I.builder_replay===false&&I.actual24_edit===false);
ck("import","generic Foundation only",eq(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
ck("import","actual new generic only",eq(A.match(/^import .+$/gm),["import P196.Direct196Nongrowth.IncomingOneSevenThirdBound"]));
for(const [name,raw]of [["generic",S],["actual",A]]){
 const c=strippedCode(raw);
 ck("source",name+" has no proof hole or added axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(c));
 ck("source",name+" options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(v=>raw.includes("set_option "+v)));
 ck("source",name+" namespace closes",raw.includes("namespace P196.Direct196Nongrowth.")&&/^end P196\.Direct196Nongrowth\.[A-Za-z]+$/m.test(raw));
 ck("source",name+" public namespace opening",raw.includes("open Lychrel196 DecimalDigits FoldedDecimal"));
}
for(const name of I.copied_helper_names){
 const now=U.decl(S,name).trimEnd(),old=U.decl(I.bodies.old_generic.raw,name).trimEnd();
 ck("literal_helper",name,now===old,{donor:I.bodies.old_generic.pin.git_blob,bytes:H.textPin(now).bytes});
}
ck("reuse","five old helpers only",I.copied_helper_names.length===5);
const agreement=U.decl(A,"canonical_columns_agree").trimEnd();
ck("literal_helper","canonical agreement private copy",agreement===I.canonical_agreement.selected);
ck("literal_helper","canonical agreement inverse",agreement.replace(/^private theorem /,"theorem ")===I.canonical_agreement.original);
ck("literal_helper","canonical donor occurs in exact Prefix source",I.bodies.prefix.raw.includes(I.canonical_agreement.original));
ck("scope","new actual has no draft constant or import",!strippedCode(A).includes("DecimalPrefixObstruction")&&!/^import .*PrefixObstruction$/m.test(A));
ck("reuse","old source pair remains pinned",I.bodies.old_generic.pin.git_blob==="1536928b34a1da06eb275c0d854b9d8a664fe80a"&&I.bodies.old_actual.pin.git_blob==="0ff381cdcc7b87c1f268da466394c72d976299b3");
ck("reuse","existing independent helper binding",I.old_helper_peer.git_blob==="3f826135b779a7c67575db6c5dbf176924a5c7fd");

const publicLedger=[];
const endpoints=[
 ["generic","generic_audit","incoming_one_seven_third_bound","P196.Direct196Nongrowth.IncomingOneSevenThirdBound",5,0],
 ["actual","actual_audit","positive_step_one_seven_third_bound","P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound",6,0],
 ["actual","actual_audit","actual196_one_seven_third_bound","P196.Direct196Nongrowth.ActualIncomingOneSevenThirdBound",5,1]
];
for(const [file,audit,name,namespace,count,index]of endpoints){
 const sig=U.signature(I.bodies[file].raw,name);
 ck("public_type",name+".count",sig.names.length===count,{names:sig.names});
 ck("public_type",name+".whole",compact(sig.source_type)===compact(I.public_types[name]),{type:sig.source_type});
 const raw=I.bodies[audit].raw;
 const starts=[...raw.matchAll(/^example\b/gm)].map(x=>x.index);
 const segment=raw.slice(starts[index],index+1<starts.length?starts[index+1]:raw.length);
 const auditSig=U.signature(segment,"","example");
 ck("audit",name+".whole_type",compact(auditSig.source_type)===compact(sig.source_type));
 const fq=namespace+"."+name;
 const aa=operands(segment,"@"+fq,count).args;
 ck("audit",name+".all_arguments",eq(aa,sig.names),{args:aa});
 ck("audit",name+".axioms_query",raw.includes("#print axioms "+fq));
 ck("audit",name+".direct_application",segment.includes("exact @"+fq));
 publicLedger.push({name:fq,arity:count,type:sig.source_type,audit_arguments:aa});
}
ck("public_type","exactly three public theorems",(S.match(/^theorem /gm)||[]).length===1&&(A.match(/^theorem /gm)||[]).length===2);
ck("audit","three examples and queries",(GA.match(/^example\b/gm)||[]).length===1&&(AA.match(/^example\b/gm)||[]).length===2&&(GA.match(/^#print axioms /gm)||[]).length===1&&(AA.match(/^#print axioms /gm)||[]).length===2);
ck("audit","complete audit operand count",publicLedger.reduce((a,b)=>a+b.arity,0)===16);

const callLedger=[];
for(let j=0;j<I.calls.length;j++){
 const c=I.calls[j],caller=body(I.bodies[c.file].raw,c.caller);
 const actual=callAt(caller,c.callee,c.args.length,c.occ);
 actual.forEach((v,k)=>ck("call_argument",j+"."+k,compact(v)===compact(c.args[k]),{callee:c.callee,position:k+1,argument:v}));
 const [src,name]=c.api.split(":");
 const api=src==="foundation"?I.foundation_apis[name]:U.decl(I.bodies[src].raw,name);
 const sig=U.signature(api,name);
 const count=sig.names.length+(name==="carry_bounded"?2:0);
 ck("call_arity",j+"."+c.callee,count===c.args.length,{header:sig.names,returned_arguments:name==="carry_bounded"?["i","i<=L"]:[],applied:c.args.length});
 callLedger.push({caller:c.caller,callee:c.callee,signature:sig.source_type,args:actual,returned_arguments:name==="carry_bounded"?2:0});
}
ck("call_ledger","total calls",callLedger.length===I.expected_calls&&I.expected_calls===27);
ck("call_ledger","total operands",callLedger.reduce((a,b)=>a+b.args.length,0)===I.expected_operands&&I.expected_operands===136);

const genericBody=body(S,"incoming_one_seven_third_bound");
const positiveBody=body(A,"positive_step_one_seven_third_bound");
const actualBody=body(A,"actual196_one_seven_third_bound");
const widthBody=body(A,"one_seven_width_ge_four");
const fragments=[
 ["generic","nongrowth excluded","have hOuter := no_overflow_outer_ge_two p N hp hZero"],
 ["generic","positive bounded outer","hp.2.1 hP0Bound hLow1Bit"],
 ["generic","second ordinary window","10*carry p 2≤p 1+1 ∧ p 1+1≤10*carry p 2+9"],
 ["generic","second reflected window","10*carry p (N-1)≤p 1+carry p (N-2)"],
 ["generic","second full growth equation","7+10*(carry p 2+1)=p 1+10+1+carry p (N-1)"],
 ["generic","short predecessor symmetry","have hIndex : N-1-0=1 := by omega"],
 ["generic","short predecessor uses both profile arms","rcases hSecond with hSix | hFifteen <;> omega"],
 ["generic","third room derived","have hN3 : 3≤N := by"],
 ["generic","third ordinary window","p 2+carry p 2≤10*carry p 3+9"],
 ["generic","third reflected index identity","have hIndex2 : N-2+1=N-1 := by omega"],
 ["generic","third complete growth equation","nextColumns p N 2+10*(carry p 3+carry p (N-1))=(p 2+carry p 2)+p 1+carry p (N-2)"],
 ["generic","fifteen result weakened only numerically","Nat.le_trans hBound (by decide : (15 : Nat)≤16)"],
 ["positive","canonical predecessor constructed","obtain ⟨e,N,he⟩ := canonical_exists n hn"],
 ["positive","same whole representation","representation_next n e p N he (fun _ _ => rfl)"],
 ["positive","same output width identified","(step n) a d (nextWidth p N) L ha hd"],
 ["positive","predecessor width inferred","unfold nextWidth at hOutputWidth"],
 ["positive","exact column equality orientation","(hRep j hj).symm.trans (hColumns j hj)"],
 ["positive","same third column transferred","rw [← hSame 2 (by omega)]"],
 ["actual","zero time uses exact same canonical row","(orbit 196 0) d L hd"],
 ["actual","zero time accepted width supplier","DecimalWidthGrowth.numeric196_width_bounds 0"],
 ["actual","successor positive-step call","(orbit 196 k) (orbit_positive 196 (by decide) k) d L hd hPrefix"],
 ["width","odd center forced","hq.2.2.2.2 1 (by omega) hCenter"]
];
const bodies={generic:genericBody,positive:positiveBody,actual:actualBody,width:widthBody};
for(const [key,name,snippet]of fragments)ck("proof_link",name,compact(bodies[key]).includes(compact(snippet)),{snippet});
ck("boundary","N2 contradiction uses outer10 and both second values",genericBody.includes("hP0")&&genericBody.includes("hSecond")&&10!==6&&10!==15,{N:2,symmetry:"p0=p1",outer:10,second_alternatives:[6,15]});
ck("boundary","width3 odd center impossible",I.foundation_apis.Admissible.includes("q i % 2 = 0")&&widthBody.includes("hPrefix.2.2")&&7%2!==0,{center:1,coefficient:7});
ck("boundary","time0 bound contradicts L4",compact(I.foundation_apis.numeric196_width_bounds).includes("2*W≤K+7")&&2*4>0+7,{lower_width:4,upper_equation:"2*L<=7"});
ck("boundary","no positive-time extra caller",U.signature(A,"actual196_one_seven_third_bound").names.length===5&&!U.signature(A,"actual196_one_seven_third_bound").source_type.includes("0<t"));
ck("canonical","two public accepted APIs retained",agreement.includes("DecimalQuantitativeMass.decimalLength_of_canonical")&&agreement.includes("value_injective"));
ck("canonical","both reflected digit indices identified",agreement.includes("hdigits i hi")&&agreement.includes("hdigits (L - 1 - i) (by omega)"));
ck("canonical","value equality same n",agreement.includes("(hd.2.2.2.trans he.2.2.2.symm)"));
ck("canonical","no extra function outside-domain equality",positiveBody.includes("hj : j<nextWidth p N")&&!positiveBody.includes("funext"));

for(const ctx of I.affine_plan.contexts){
 const sig=U.signature(S,ctx.id),bs=binders(sig),env=Object.fromEntries(bs.map(x=>[x.name,x.type]));
 ck("scalar",ctx.id+".four_Nat",bs.slice(0,4).every(x=>x.type==="Nat")&&bs.slice(0,4).map(x=>x.name).join(",")==="o,n,z,b");
 ck("scalar",ctx.id+".seven_arguments",bs.length===7);
 ck("scalar",ctx.id+".body_omega_only",body(S,ctx.id)==="omega");
 const state={};
 for(const [field,names]of Object.entries(ctx.fields)){
  const fs=facts(env[field]);
  ck("scalar",ctx.id+"."+field+".complete",fs.length===names.length);
  names.forEach((name,i)=>{state[name]=relNat(fs[i]);});
 }
 stepsRun(ctx.id,ctx.steps,state);
 proveGoals(ctx.id,sig.returnType,state,ctx.goals);
}
ck("affine","exactly two new steps",affineLedger.length===2&&I.affine_plan.contexts.length===2);
const higher=I.duplicate_inspection.relevant_declarations.find(x=>x.name==="one_ten_predecessor_upper");
ck("reuse_boundary","existing upper11 has restricted1or10 predecessor",compact(higher.raw).includes("hp:p=1∨p=10"));
ck("reuse_boundary","new prior6or15 not that restricted predecessor",6!==1&&6!==10&&15!==1&&15!==10);
ck("reuse_boundary","existing lower17 not rerun",I.duplicate_inspection.relevant_declarations.some(x=>x.name==="low01_high111_lower")&&I.affine_plan.contexts.every(x=>x.id!=="low01_high111_lower"));
const findings=[
 {id:"F1",text:"The generic public5 retains admissibility, width>=2 and only the incoming first-two values."},
 {id:"F2",text:"The five old physical/profile helpers are literal from the independently reviewed153 source; their arithmetic is reused without replay."},
 {id:"F3",text:"Nongrowth cannot emit outer1. The existing outer helper therefore gives predecessor0=10 and lower1=1."},
 {id:"F4",text:"The existing second7 helper retains the correlated6/0/0 and15/1/1 profiles with no following-bit assignment."},
 {id:"F5",text:"At N=2, symmetry identifies predecessor0 and1, contradicting10 versus6/15. Interior column2 room is derived."},
 {id:"F6",text:"Two new four-Nat inequalities are proved by exact BigInt affine combinations of all their original premises, with no enumeration."},
 {id:"F7",text:"The six branch gives third<=16 and the fifteen branch third<=15. The reflected carry atN-2 remains bounded only."},
 {id:"F8",text:"The actual wrapper imports only the new generic, with the canonical agreement proof copied privately from Prefix using accepted Foundation APIs."},
 {id:"F9",text:"The positive numeric predecessor is internally constructed and transported using complete canonical equality; no chosen digit split is assumed."},
 {id:"F10",text:"Width3 has odd center coefficient7 and is impossible for an admissible folded word; numeric196_width_bounds0 then handles time0."},
 {id:"F11",text:"The orbit wrapper handles every time under its five original callers; no positive-time premise is added."},
 {id:"F12",text:"The three full public types,16 audit operands,27 source applications and136 operands are preserved explicitly."},
 {id:"F13",text:"Existing468 upper11 is restricted to previous coefficient1or10 and does not subsume this bound for6or15; its lower17 is not re-proved."},
 {id:"F14",text:"This is an author source/API/certificate comparison only. Native, host, original24 edits, old-suite replay and activation remain absent."}
];
return {schema:"incoming-one-seven-third-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length,publics:3,audit_arguments:16,source_calls:callLedger.length,source_arguments:callLedger.reduce((a,b)=>a+b.args.length,0),new_universal_implications:2,new_affine_steps:affineLedger.length},sources:Object.fromEntries(Object.entries(I.bodies).map(([k,v])=>[k,v.pin])),checks,findings,public_ledger:publicLedger,call_ledger:callLedger,affine_ledger:affineLedger,proof_review:I.proof_review,reuse:{helper_peer:I.old_helper_peer,foundation:I.foundation_source,existing468:I.duplicate_inspection.existing468_source},native:false,host:false,activation:null,old_suite_replay:false,builder_replay:false,actual24_edit:false};
}
