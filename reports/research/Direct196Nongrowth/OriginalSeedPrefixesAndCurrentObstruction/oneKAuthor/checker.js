function authorNongrowingOneBackMinimum(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const checks=[];
function ck(category,name,pass,evidence){const r={category,name,pass:!!pass};if(evidence!==undefined)r.evidence=evidence;checks.push(r);if(!pass)throw Error(category+":"+name);}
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
function callArgs(raw,name,n,occ=0){let start=-1,from=0;for(let k=0;k<=occ;k++){start=raw.indexOf(name,from);if(start<0)throw Error("missing call "+name);from=start+name.length;}return operands(raw.slice(start),name,n).args;}
function bullets(raw,indent){const re=new RegExp("^"+" ".repeat(indent)+"· ","gm"),matches=Array.from(raw.matchAll(re));return matches.map((m,n)=>raw.slice(m.index+m[0].length,n+1<matches.length?matches[n+1].index:raw.length).trimEnd());}
function natTerm(s){s=peel(s);const sums=split(s,"+");if(sums.length>1)return sums.map(natTerm).reduce((a,b)=>{if(a[0]==="num"&&b[0]==="num")return ["num",(BigInt(a[1])+BigInt(b[1])).toString()];if(b[0]==="num"&&b[1]==="0")return a;return ["add",a,b];});const products=split(s,"*");if(products.length>1)return products.map(natTerm).reduce((a,b)=>a[0]==="num"&&b[0]==="num"?["num",(BigInt(a[1])*BigInt(b[1])).toString()]:["mul",a,b]);return /^\d+$/.test(s)?["num",BigInt(s).toString()]:["atom",compact(s)];}
function logicalDefeq(s){s=peel(s);for(const op of ["→","∨","∧","≤","<","="]){const xs=split(s,op);if(xs.length>1)return [op,...xs.map(op==="="||op==="≤"||op==="<"?natTerm:logicalDefeq)];}return ["atom",compact(s)];}
function valueType(t,env){t=t.trim();if(t.startsWith("⟨"))return pairType(split(t.slice(1,-1),",").map(x=>valueType(x,env)));const bare=peel(t);if(Object.hasOwn(env,t))return env[t];if(Object.hasOwn(env,bare))return env[bare];if(/^(?:k|j|c)\s+\(?i/.test(bare)||/^(?:carry|backCarry)\s+[kjc]\s/.test(bare)||/^\d+$/.test(bare)||["N+1","N+2"].includes(compact(bare)))return "Nat";return refType(t,env);}
function rewrite(type,ref,env){const xs=split(valueType(ref,env),"=");if(xs.length!==2)throw Error("not equality rewrite");const lhs=peel(semantic(xs[0])),rhs=semantic(xs[1]),raw=semantic(type);if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(lhs))throw Error("nonscalar rewrite "+ref);const re=new RegExp("\\b"+lhs+"\\b","g");if(!re.test(raw))throw Error("rewrite lhs absent "+ref);return raw.replace(re,"("+rhs+")");}
function rewriteMany(type,refs,env){for(const ref of refs)type=rewrite(type,ref,env);return type;}
const semanticPairs=[
["nextColumns k L i","NK"],["nextColumns j L i","NJ"],
["backCarry k L (i+1)","ka"],["backCarry k L i","kb"],["carry k (i+1)","kn"],["carry k i","kl"],["k i","K"],
["backCarry j L (i+1)","ja"],["backCarry j L i","jb"],["carry j (i+1)","jn"],["carry j i","jl"],["j i","J"],
["backCarry c L (i+1)","ca"],["backCarry c L i","cb"],["carry c (i+1)","cn"],["carry c i","cl"],["c i","C"]
].map(([a,b])=>[compact(a),b]).sort((a,b)=>b[0].length-a[0].length);
function semantic(raw){let s=compact(raw);for(const[a,b]of semanticPairs)s=s.split(a).join(b);return s;}
function semanticDefeq(a,b){return eq(logicalDefeq(semantic(a)),logicalDefeq(semantic(b)));}
function eqTrans(a,b){const x=split(a,"="),y=split(b,"=");if(x.length!==2||y.length!==2||!semanticDefeq(x[1],y[0]))throw Error("trans middle mismatch");return x[0]+"="+y[1];}
function tupleFromExact(raw){const at=raw.indexOf("exact ");if(at<0)throw Error("no exact row");const s=raw.slice(at+6),lo=s.indexOf("⟨"),hi=s.lastIndexOf("⟩");if(lo<0||hi<lo)throw Error("no exact tuple");return {expr:s,terms:split(s.slice(lo+1,hi),",")};}

try {
 const B=I.bodies,S=B.source.raw,A=B.audit.raw,M=JSON.parse(B.metadata.raw),BI=JSON.parse(B.build_input.raw),BE=JSON.parse(B.build_execution.raw);
 for(const[name,v]of Object.entries(B))ck("custody",name+".full_pin",eq(H.textPin(v.raw),v.pin));
 const endpoint="nongrowing_one_back_minimum",fqn="P196.Direct196Nongrowth.NongrowingOneBackMinimum."+endpoint;
 const T=U.signature(S,endpoint),AT=U.signature(A,"audit_"+endpoint),bs=binders(T),env=Object.fromEntries(bs.map(x=>[x.name,x.type])),P=body(S,endpoint),callLedger=[];
 ck("scope","one_public",eq(Array.from(strippedCode(S).matchAll(/^theorem\s+(\w+)/gm),m=>m[1]),[endpoint]));
 ck("scope","Foundation_only",eq(Array.from(S.matchAll(/^import\s+(\S+)/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("scope","namespace_visible",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&S.includes("namespace P196.Direct196Nongrowth.NongrowingOneBackMinimum"));
 ck("type","full16",bs.length===16&&eq(T.names,["k","j","c","L","i","hk","hj","hc","hi","hKNG","hJNG","hKJ","hJC","hLow","hBackK","hBackJC"]));
 ck("type","complete_literal_type",T.source_type===BI.signature&&T.source_type===M.complete_type);
 ck("type","audit_full_type",sameType(T.source_type,AT.source_type)&&eq(T.names,AT.names));
 ck("type","no_future_room_or_guard",sameType(env.hi,"i<L")&&!T.source_type.includes("i+1")&&!/Guard|Palindrome/.test(T.source_type));
 ck("type","free_C_clock",!T.names.includes("hCNG")&&!/carry c L/.test(T.source_type));
 ck("type","lower_and_reflected_inlets",sameType(env.hLow,"carry k i=1 ∧ carry j i=0")&&sameType(env.hBackK,"backCarry k L i=1")&&sameType(env.hBackJC,"backCarry j L i=1 ∨ backCarry c L i=1"));
 for(const name of ["back_bit","column_constraints","nongrowing_balance"])ck("literal_reuse",name,U.decl(S,name)===U.decl(B.donor.raw,name));
 ck("literal_reuse","donor_exact",B.donor.pin.git_blob==="ba0b00b770aa8c3c8933c92198be2b9750637a61"&&B.donor_peer.pin.git_blob==="47d518c8dbf195431b27447d8efa6ff9f82cadb7");
 ck("build","one_build_no_native",BE.source_builds===1&&BE.native===null);
 ck("audit","import_and_query",A.startsWith("import P196.Direct196Nongrowth.NongrowingOneBackMinimum\n")&&A.includes("#print axioms "+fqn)&&S.includes("#print axioms "+fqn));
 ck("proof","explicit_classical",P.startsWith("apply Classical.byContradiction\n  intro hNot"));
 ck("proof","no_public_omega",!/\bomega\b/.test(P));
 env.hNot="¬10≤k i";
 function applyCall(name,args,E=env,proofs={}){
   const sig=U.signature(S,name),formal=binders(sig),sub={},out=[];
   ck("calls",name+"."+callLedger.length+".arity",args.length===formal.length);
   for(let n=0;n<args.length;n++){
     const expected=subst(formal[n].type,sub),actual=Object.hasOwn(proofs,n)?proofs[n]:valueType(args[n],E);
     ck("calls",name+"."+callLedger.length+".arg"+n,semanticDefeq(actual,expected),{formal:formal[n].name,actual:args[n],actual_type:actual,expected_type:expected});
     sub[formal[n].name]=args[n];out.push({formal:formal[n].name,argument:args[n],type:actual,expected});
   }
   const result=subst(sig.returnType,sub);callLedger.push({name,args,operand_types:out,result});return result;
 }
 env.hSmall=applyCall("not_ten_le_upper",callArgs(P,"not_ten_le_upper",2));
 ck("scalar_complement","Nat_not_ten",sameType(U.signature(S,"not_ten_le_upper").source_type,"(x : Nat) (h : ¬10≤x) : x≤9")&&body(S,"not_ten_le_upper")==="omega",{rule:"For Nat integers, not(10<=x) iff x<=9."});
 const boundNames=["Bound","LowBit","NextBit","BackBit","AfterBit","OrdLo","OrdHi","RefLo","RefHi"];
 for(const[row,cap,occ]of [["k","K",0],["j","J",1],["c","C",2]]){
   const result=applyCall("column_constraints",callArgs(P,"column_constraints",5,occ)),fs=facts(result);
   ck("physical",row+".nine_fields",fs.length===9);
   ck("physical",row+".destructure_order",P.includes("⟨"+boundNames.map(n=>"h"+cap+n).join(",")+"⟩"));
   fs.forEach((t,n)=>env["h"+cap+boundNames[n]]=t);
 }
 env.hKReflect="10≤k i+backCarry k L (i+1)";
 ck("rewrites","hKReflect",P.includes("simpa only [hBackK] using hKRefLo")&&semanticDefeq(rewrite(env.hKRefLo,"hBackK",env),env.hKReflect));
 env.hKPair=applyCall("reflected_one_small",callArgs(P,"reflected_one_small",5));
 const kCarryArgs=callArgs(P,"ten_carry",3);
 ck("rewrites","ten_carry_lower_code",compact(kCarryArgs[1])===compact("(by simpa only [hKPair.1,hLow.1] using hKOrdLo)"));
 ck("rewrites","ten_carry_upper_code",compact(kCarryArgs[2])===compact("(by simpa only [hKPair.1,hLow.1] using hKOrdHi)"));
 env.hKNext=applyCall("ten_carry",kCarryArgs,env,{1:rewriteMany(env.hKOrdLo,["hKPair.1","hLow.1"],env),2:rewriteMany(env.hKOrdHi,["hKPair.1","hLow.1"],env)});
 env.hKBalance=applyCall("nongrowing_balance",callArgs(P,"nongrowing_balance",6,0));
 const kRewrites=["hKJ","hLow.1","hBackK","hKPair.1","hKNext","hKPair.2"];
 ck("rewrites","K_balance_order",P.includes("rw ["+kRewrites.join(",")+"] at hKBalance"));
 env.hKBalance=rewriteMany(env.hKBalance,kRewrites,env);
 env.hJZero=applyCall("twenty_cancel",callArgs(P,"twenty_cancel",2));
 const jCarryArgs=callArgs(P,"zero_carry",2);
 ck("rewrites","zero_carry_code",compact(jCarryArgs[1])===compact("(by simpa only [hJZero,hLow.2] using hJOrdLo)"));
 env.hJNext=applyCall("zero_carry",jCarryArgs,env,{1:rewriteMany(env.hJOrdLo,["hJZero","hLow.2"],env)});
 env.hJSmall="j i≤1";
 ck("rewrites","J_zero_small",P.includes("have hJSmall : j i≤1 := by rw [hJZero]; decide")&&semanticDefeq(rewrite(env.hJSmall,"hJZero",env),"0≤1"));
 env.hJBackZero=applyCall("small_reflected_zero",callArgs(P,"small_reflected_zero",6,0));
 env.hJBalance=applyCall("nongrowing_balance",callArgs(P,"nongrowing_balance",6,1));
 const jRewrites=["hJC","hLow.2","hJZero","hJNext","hJBackZero"];
 ck("rewrites","J_balance_order",P.includes("rw ["+jRewrites.join(",")+"] at hJBalance"));
 env.hJBalance=rewriteMany(env.hJBalance,jRewrites,env);
 env.hCValue="c i=backCarry j L (i+1)";
 const physicalVariables=["K","J","C","NK","NJ","ka","kb","kn","kl","ja","jb","jn","jl","ca","cb","cn","cl"],oldVariables=I.affine_plan.variables;
 I.affine_plan.variables=oldVariables.concat(physicalVariables);
 ck("rewrites","C_value_zero_simplification",P.includes("simpa only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hJBalance")&&samePoly(rel(semantic(env.hJBalance)).poly,rel(semantic(env.hCValue)).poly));
 I.affine_plan.variables=oldVariables;
 env.hCSmall="c i≤1";
 ck("transitivity","C_le_one",P.includes("have hCSmall : c i≤1 := hCValue.le.trans hJAfterBit")&&semanticDefeq(env.hJAfterBit,"backCarry j L (i+1)≤1"));
 env.hCBackZero=applyCall("small_reflected_zero",callArgs(P,"small_reflected_zero",6,1));
 ck("contradiction","both_inlet_arms",P.includes("rcases hBackJC with hJOne | hCOne")&&P.includes("cases (hJBackZero.symm.trans hJOne)")&&P.includes("cases (hCBackZero.symm.trans hCOne)"));
 for(const[name,zero,one]of [["J","hJBackZero","backCarry j L i=1"],["C","hCBackZero","backCarry c L i=1"]]){
   const z=split(env[zero],"="),joined=eqTrans(z[1]+"="+z[0],one);
   ck("contradiction",name+".zero_eq_one",semanticDefeq(joined,"0=1"),{derived:joined});
 }

 const affineLedger=[];
 for(const C of I.affine_plan.contexts){
   const sig=U.signature(S,C.id),bds=binders(sig),hm=Object.fromEntries(bds.map(x=>[x.name,x.type])),state={};
   for(const b of bds.filter(x=>x.type==="Nat"))state["nat_"+b.name]={rel:"ge",poly:poly(b.name)};
   for(const[name,keys]of Object.entries(C.fields)){
     const fs=facts(hm[name]);ck("affine_inlets",C.id+"."+name+".arity",fs.length===keys.length);
     fs.forEach((raw,n)=>state[keys[n]]={...rel(raw),origin:raw});
   }
   ck("affine",C.id+".small_omega",body(S,C.id)==="omega");
   for(const step of C.steps){
     const[kind,name]=step;let derived;
     if(kind==="lin"){let sum={};for(const[ref,w]of step[3]){const q=state[ref],weight=BigInt(w);if(!q)throw Error("missing affine "+ref);if(step[2]==="eq"&&q.rel!=="eq")throw Error("inequality in equality");if(q.rel==="ge"&&weight<0n)throw Error("negative inequality multiplier");sum=plus(sum,q.poly,weight);}derived={rel:step[2],poly:sum};
     }else if(kind==="round"){const q=state[step[2]],d=BigInt(step[3]),out={};if(!q||q.rel!=="ge"||d<=0n)throw Error("invalid rounding");for(const[v,n]of Object.entries(q.poly)){if(v==="$")out.$=floorDiv(n,d);else{if(n%d!==0n)throw Error("nonintegral rounding");out[v]=n/d;}}derived={rel:"ge",poly:out};
     }else if(kind==="eqbounds"){const a=state[step[2]],b=state[step[3]];if(!a||!b||a.rel!=="ge"||b.rel!=="ge"||!samePoly(a.poly,times(b.poly,-1n)))throw Error("nonopposite bounds");derived={rel:"eq",poly:a.poly};
     }else throw Error("unsupported certificate");
     ck("affine",C.id+"."+name,samePoly(derived.poly,poly(step.at(-1))),{method:kind,expression:step.at(-1),polynomial:repr(derived.poly)});
     state[name]=derived;affineLedger.push({context:C.id,name,method:kind,relation:derived.rel,polynomial:repr(derived.poly)});
   }
   const goals=facts(sig.returnType);ck("affine",C.id+".all_goals",goals.length===C.goals.length);
   for(let n=0;n<goals.length;n++){const actual=rel(goals[n]),derived=state[C.goals[n]];ck("affine",C.id+".goal"+n,actual.rel==="eq"&&derived.rel==="eq"&&samePoly(actual.poly,derived.poly),{goal:goals[n],derived:C.goals[n]});}
 }
 ck("affine","twelve_new_steps",affineLedger.length===12);
 const auditArgs=callArgs(body(A,"audit_"+endpoint),"exact "+fqn,16),auditLedger=[];
 ck("audit","all16_applied",eq(auditArgs,T.names));
 for(let n=0;n<16;n++){const actual=valueType(auditArgs[n],env),expected=binders(AT)[n].type;ck("audit","operand"+n,semanticDefeq(actual,expected),{actual:auditArgs[n],type:actual,expected});auditLedger.push({name:T.names[n],argument:auditArgs[n],type:actual});}
 ck("calls","twelve_calls53_operands",callLedger.length===12&&callLedger.reduce((n,c)=>n+c.args.length,0)===53);
 ck("scope","no_replay_native_or_actual_edit",I.old_suite_replay===false&&I.author_builder_replay===false&&I.native===null&&I.host===null&&I.actual24_edit===false);
 const findings=[
 {id:1,topic:"Scope",result:"New author comparison for the current-column full16 core only. A bounded held-source duplicate check is recorded without a global absence claim."},
 {id:2,topic:"Physical reuse",result:"Three complete physical helpers are literal from reviewed ba0b. The established donor proof suite is not rerun."},
 {id:3,topic:"Caller domain",result:"The three rows share width L. Only i<L, two nongrowth clocks, two current maps, lower10 and the reflected alternative are required."},
 {id:4,topic:"Free data",result:"No positivity, next-column room/map, C clock, future guard or actual196 occurrence is introduced."},
 {id:5,topic:"First forced column",result:"K<=9 and its actual reflected-one lower inequality force K=9 and the following reflected K bit=1."},
 {id:6,topic:"Ordinary K carry",result:"Incoming lowerK=1 and K=9 force outgoing lowerK=1. The exact nongrowing map then gives J=0."},
 {id:7,topic:"J and C",result:"J=0 and incoming lowerJ=0 force its outgoing lower and current reflected carry zero. The next nongrowing map gives C equal to the free following reflected J bit, hence C<=1."},
 {id:8,topic:"Contradiction",result:"C<=1 forces current reflected C=0. Both advertised reflected-one alternatives contradict the two derived zero carries."},
 {id:9,topic:"All-Nat certificates",result:"Six tiny arithmetic contracts are checked by a Nat complement, twelve exact affine/integer-rounding steps and direct equality cancellation. No finite coefficient enumeration is used."},
 {id:10,topic:"Applications",result:"All53 supplier operands across12 calls and all16 imported audit operands are checked against complete instantiated types and exact source rewrites."},
 {id:11,topic:"Immutable construction",result:"The original first source/audit pair and one source build are retained. This source comparison does not rebuild the source."},
 {id:12,topic:"Status",result:"SOURCE_ONLY_UNCOMPILED. No native compilation/replay/admission, host execution, queue/controller action or actual24 edit is performed."}
 ];
 const categories={};for(const x of checks)categories[x.category]=(categories[x.category]||0)+1;
 return {schema:"p196-nongrowing-one-back-minimum-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:I.author,source:B.source.pin,audit:B.audit.pin,checks:checks.length,findings:findings.length,category_counts:categories,complete_type:T.source_type,full_arity:16,helper_calls:12,helper_operands:53,audit_operands:16,new_affine_steps:affineLedger.length,call_ledger:callLedger,audit_ledger:auditLedger,affine_certificate:affineLedger,findings_detail:findings,checks_detail:checks,source_corrections:0,audit_corrections:0,native:null,host:null,activation:null,old_suite_replay:false,author_builder_replay:false,actual24_edit:false};
}catch(e){return {schema:"p196-nongrowing-one-back-minimum-author-report-v1",status:"FAIL_AUTHOR_OR_CANDIDATE_UNCLASSIFIED",error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,host:null,activation:null};}
}
