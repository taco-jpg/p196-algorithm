function reviewThreeGrowing15Repair(I) {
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
function valueType(t,env){t=t.trim();if(t.startsWith("⟨"))return pairType(split(t.slice(1,-1),",").map(x=>valueType(x,env)));const bare=peel(t);if(Object.hasOwn(env,t))return env[t];if(Object.hasOwn(env,bare))return env[bare];if(/^(?:f|a|e|d)\s+\(?i/.test(bare)||/^(?:carry|backCarry)\s+[faed]\s/.test(bare)||/^\d+$/.test(bare)||["N+1","N+2"].includes(compact(bare)))return "Nat";return refType(t,env);}
function rewrite(type,ref,env){const xs=split(valueType(ref,env),"=");if(xs.length!==2)throw Error("not equality rewrite");const lhs=compact(xs[0]),rhs=compact(xs[1]),raw=compact(type);if(!raw.includes(lhs))throw Error("rewrite lhs absent "+ref);return raw.split(lhs).join("("+rhs+")");}
function rewriteMany(type,refs,env){for(const ref of refs)type=rewrite(type,ref,env);return type;}
const semanticPairs=[
["backCarry f N (i-1)","pb"],["backCarry f N (i+1)","x"],["backCarry f N i","b"],["carry f (i+1)","n"],["carry f i","l"],["f (i-1)","P"],["f i","F"],
["backCarry a (N+1) (i-1)","abp"],["backCarry a (N+1) (i+1)","ax"],["backCarry a (N+1) i","ab"],["carry a (i+1)","an"],["carry a i","al"],["a (i-1)","AP"],["a i","A"],
["backCarry e (N+2) (i-1)","ebp"],["backCarry e (N+2) (i+1)","ex"],["backCarry e (N+2) i","eb"],["carry e (i+1)","en"],["carry e i","el"],["e (i-1)","EP"],["e i","E"],["d i","D"]
].map(([a,b])=>[compact(a),b]).sort((a,b)=>b[0].length-a[0].length);
function semantic(raw){let s=compact(raw);for(const[a,b]of semanticPairs)s=s.split(a).join(b);return s;}
function semanticDefeq(a,b){return eq(logicalDefeq(semantic(a)),logicalDefeq(semantic(b)));}
function eqTrans(a,b){const x=split(a,"="),y=split(b,"=");if(x.length!==2||y.length!==2||!semanticDefeq(x[1],y[0]))throw Error("trans middle mismatch");return x[0]+"="+y[1];}
function tupleFromExact(raw){const at=raw.indexOf("exact ");if(at<0)throw Error("no exact row");const s=raw.slice(at+6),lo=s.indexOf("⟨"),hi=s.lastIndexOf("⟩");if(lo<0||hi<lo)throw Error("no exact tuple");return {expr:s,terms:split(s.slice(lo+1,hi),",")};}

try{
 for(const[k,b]of Object.entries(I.bodies))ck("custody","pin."+k,eq(H.textPin(b.raw),b.pin),b.pin);
 const B=I.bodies,S=B.source.raw,O=B.original_source.raw,A=B.audit.raw,inv=JSON.parse(B.inverse.raw),plan=I.affine_plan;
 const T=U.signature(S,I.endpoint),T0=U.signature(O,I.endpoint),AT=U.signature(A,"audit_"+I.endpoint),fqn=I.module+"."+I.endpoint;
 const proof=body(S,I.endpoint),auditProof=body(A,"audit_"+I.endpoint),env=Object.fromEntries(binders(T).map(x=>[x.name,x.type])),callLedger=[];
 ck("interface","public15_literal",T.names.length===15&&T.source_type===T0.source_type&&eq(T.names,I.public_names));
 ck("interface","audit_literal",B.audit.pin.git_blob===I.original_audit_blob&&eq(T.groups,AT.groups)&&T.returnType===AT.returnType);
 ck("inverse","three_exact_replacements",S.split(inv.insertedHelpers).length===2&&S.split(inv.afterDeclaration).length===2&&O.split(inv.beforeDeclaration).length===2);
 ck("inverse","complete_original",S.replace(inv.insertedHelpers,"").replace(inv.afterDeclaration,inv.beforeDeclaration)===O);
 ck("inverse","complete_forward",O.replace(inv.beforeDeclaration,inv.insertedHelpers+inv.afterDeclaration)===S);
 ck("inverse","six_helper_block",inv.insertedHelpers===B.new_helpers.raw);
 for(const n of ["back_bit","growing_balance","column_constraints"])ck("reuse","literal_old_helper."+n,U.decl(S,n)===U.decl(O,n));
 ck("scope","Foundation_only",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("scope","public_namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
 ck("scope","nine_private_one_public",Array.from(S.matchAll(/^private theorem /gm)).length===9&&Array.from(S.matchAll(/^theorem /gm)).length===1);
 ck("scope","no_holes_axioms",!/\b(sorry|admit|native_decide)\b/.test(strippedCode(S))&&!/^\s*axiom\b/m.test(strippedCode(S)));
 ck("scope","public_no_omega",!/\bomega\b/.test(proof));
 ck("scope","all_options_literal",eq(Array.from(S.matchAll(/^set_option .+$/gm),m=>m[0]),Array.from(O.matchAll(/^set_option .+$/gm),m=>m[0])));
 for(const[key,raw]of [["source",S],["audit",A]])ck("audit",key+".single_FQN_query",eq(Array.from(raw.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
 ck("scope","audit_import_literal",A.startsWith("import "+I.module+"\n"));
 const helperNames=["repair_first_ae","repair_second_ae","repair_first_f_balance","repair_second_f_balance","repair_first_f_rows","repair_second_f_rows"];
 ck("helpers","exact_new_names",eq(Array.from(B.new_helpers.raw.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm),m=>m[1]),helperNames));
 ck("helpers","six_arities",eq(helperNames.map(n=>U.signature(S,n).names.length),[14,13,9,9,13,11]));
 env.hRoomA="i<N+1";env.hRoomE="i<N+2";env.hDInterval="4≤d i ∧ d i≤9";
 ck("rooms","A_trans",proof.includes("have hRoomA : i<N+1 := Nat.lt_trans hRoom.2 (Nat.lt_succ_self N)"));
 ck("rooms","E_trans",proof.includes("have hRoomE : i<N+2 := Nat.lt_trans hRoomA (Nat.lt_succ_self (N+1))"));
 ck("range","four_D_interval_branches",proof.includes("rcases hDOptions with h | h | h | h")&&proof.split("rw [h]; exact ⟨by decide,by decide⟩").length===5);
 const Dcases=split(env.hDOptions,"∨");
 ck("range","D_values_only_4_5_6_9",eq(Dcases.map(x=>Number(split(x,"=")[1])),[4,5,6,9]));
 function checkCall(id,helper,raw,e,expectedValues,occ=0){
  const sig=U.signature(S,helper),bs=binders(sig),got=callArgs(raw,helper,bs.length,occ),sub={},ledger=[];
  for(let n=0;n<bs.length;n++){
   const x=bs[n],actual=got[n],expected=subst(x.type,sub),type=valueType(actual,e);
   ck("calls",id+".type."+n,semanticDefeq(type,expected),{formal:x.name,actual,type,expected});
   if(n<expectedValues.length)ck("calls",id+".value."+n,compact(actual)===compact(expectedValues[n]),{actual,expected:expectedValues[n]});
   ledger.push({formal:x.name,actual,type,expected});sub[x.name]=actual;
  }
  const result=subst(sig.returnType,sub);callLedger.push({id,helper,args:ledger,result});return result;
 }
 for(const[n,row,width,adm,room,label]of [[0,"f","N","hf","hRoom.2","hFC"],[1,"a","(N+1)","ha","hRoomA","hAC"],[2,"e","(N+2)","he","hRoomE","hEC"]])env[label]=checkCall(label,"column_constraints",proof,env,[row,width,"i",adm,room],n);
 for(const[n,row,width,adm,room,grow,label]of [[0,"f","N","hf","hRoom.2","hGrowth.1","hFA"],[1,"a","(N+1)","ha","hRoomA","hGrowth.2.1","hAE"],[2,"e","(N+2)","he","hRoomE","hGrowth.2.2","hED"]])env[label]=checkCall(label,"growing_balance",proof,env,[row,width,"i",adm,"hRoom.1",room,grow],n);
 for(const[label,refs]of [["hFA",["hMaps.1"]],["hAE",["hMaps.2.1","hPreviousBackA"]],["hED",["hMaps.2.2"]]]){
  ck("rewrites","common."+label,proof.includes("rw ["+refs.join(",")+"] at "+label));
  env[label]=rewriteMany(env[label],refs,env);
 }
 const afterSplit=proof.slice(proof.indexOf("rcases hPrevious with hFirst | hSecond")),publicBranches=bullets(afterSplit,2),previous=split(env.hPrevious,"∨"),publicFields=split(T.returnType,"∧"),publicRows=split(publicFields[2],"∨");
 ck("public","two_previous_branches",publicBranches.length===2&&previous.length===2);
 ck("public","thirteen_complete_rows",publicFields.length===3&&publicRows.length===13);
 const branchResults=[];

 for(let which=0;which<2;which++){
  const name=which===0?"first":"second",raw=publicBranches[which],e={...env},names=which===0?["hFPhase","hPrevA","hPrevE","hLowA","hLowE","hBackE"]:["hFPhase","hPrevA","hPrevE","hLowA","hLowE","hBackE","hBackA"],fields=facts(previous[which]);
  ck("public",name+".previous_fields",fields.length===names.length&&raw.includes("rcases h"+(which===0?"First":"Second")+" with ⟨"+names.join(",")+"⟩"));
  names.forEach((n,k)=>e[n]=fields[k]);
  const R=which===0?[["hAC",["hLowA"]],["hEC",["hLowE"]],["hAE",["hPrevA","hLowA"]],["hED",["hPrevE","hLowE","hBackE"]]]:[["hAC",["hLowA","hBackA"]],["hEC",["hLowE"]],["hAE",["hPrevA","hLowA","hBackA"]],["hED",["hPrevE","hLowE","hBackE"]]];
  for(const[label,refs]of R){ck("rewrites",name+"."+label,raw.includes("rw ["+refs.join(",")+"] at "+label));e[label]=rewriteMany(e[label],refs,e);}
  const aeValues=which===0?["(a i)","(e i)","(d i)","(carry a (i+1))","(backCarry a (N+1) i)","(backCarry a (N+1) (i+1))","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))"]:["(a i)","(e i)","(d i)","(carry a (i+1))","(backCarry a (N+1) (i+1))","(carry e (i+1))","(backCarry e (N+2) i)","(backCarry e (N+2) (i+1))"];
  const aeResult=checkCall(name+"_ae","repair_"+name+"_ae",raw,e,aeValues),aeNames=which===0?["hENext","hEBack","hERel","hANeq","hARel"]:["hANeq","hENext","hEBack","hERel","hARel"],aeFields=split(aeResult,"∧");
  ck("projections",name+".AE_destructure",aeFields.length===5&&raw.includes("rcases hAEProfile with ⟨"+aeNames.join(",")+"⟩"));
  aeNames.forEach((n,k)=>e[n]=aeFields[k]);
  e.hFBalance=checkCall(name+"_f_balance","repair_"+name+"_f_balance",raw,e,["(f i)","(f (i-1))","(carry f i)","(backCarry f N (i-1))","(backCarry f N i)","(a i)","(carry f (i+1))"]);
  const rowValues=["(f i)","(a i)","(d i)","(carry f (i+1))","(backCarry f N i)","(backCarry f N (i+1))","(carry f i)",...(which===0?["(backCarry a (N+1) i)"]:[])];
  const rowResult=checkCall(name+"_f_rows","repair_"+name+"_f_rows",raw,e,rowValues),rows=split(rowResult,"∨"),parents=which===0?[5,14]:[6,15];
  e.hParent="f (i-1)="+parents[0]+" ∨ f (i-1)="+parents[1];
  const phaseArms=split(e.hFPhase,"∨");
  ck("phases",name+".two_exact_phases",phaseArms.length===2);
  for(let k=0;k<2;k++){const fs=facts(phaseArms[k]);ck("phases",name+"."+k,fs.length===3&&semanticDefeq(fs[0],"P="+parents[k])&&semanticDefeq(fs[1],"l="+k)&&semanticDefeq(fs[2],"pb="+k));}
  ck("phases",name+".parent_elim",raw.includes("hFPhase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)"));
  ck("phases",name+".one_elimination",raw.includes("have hPhaseOne : carry f i=1 → f (i-1)="+parents[1]+" := by")&&raw.includes("cases (h.2.1.symm.trans hOne)"));
  if(which===0)ck("phases","first.zero_elimination",raw.includes("have hPhaseZero : carry f i=0 → f (i-1)=5 := by")&&raw.includes("cases (h.2.1.symm.trans hZero)"));
  ck("public",name+".common_E_fields",semanticDefeq(e.hENext,publicFields[0])&&semanticDefeq(e.hEBack,publicFields[1])&&raw.includes("refine ⟨hENext,hEBack,?_⟩"));
  const at=raw.indexOf("rcases hRows with "),outBranches=bullets(raw.slice(at),4);
  ck("public",name+".row_count",rows.length===(which===0?11:2)&&outBranches.length===rows.length);
  for(let n=0;n<rows.length;n++){
   const globalRow=which===0?n:n+11,rr=outBranches[n],re={...e},rf=facts(rows[n]),des=/rcases h\d+ with ⟨([^⟩]+)⟩/.exec(rr);
   ck("public",name+".row."+n+".destructure",!!des&&split(des[1],",").length===rf.length);
   split(des[1],",").forEach((v,k)=>re[v]=rf[k]);
   const ev=/have hEValue : e i=(\d+) := hERel\.trans \(congrArg \(fun t : Nat => t\+7\) hDValue\)/.exec(rr);
   ck("public",name+".row."+n+".E_exact_transport",!!ev&&Number(split(semantic(re.hDValue),"=")[1])+7===Number(ev[1])&&semanticDefeq(e.hERel,"E=D+7"));
   re.hEValue="e i="+ev[1];
   const tuple=tupleFromExact(rr),expected=facts(publicRows[globalRow]);
   ck("public",name+".row."+n+".Or_position",(tuple.expr.match(/Or\.inr/g)||[]).length===globalRow&&(tuple.expr.match(/Or\.inl/g)||[]).length===(globalRow===12?0:1));
   ck("public",name+".row."+n+".tuple_arity",tuple.terms.length===expected.length);
   const types=[];
   for(let k=0;k<tuple.terms.length;k++){
    const t=tuple.terms[k];let type;
    if(t==="hANeq.trans hABValue")type=eqTrans(re.hANeq,re.hABValue);
    else if(t==="hPhaseZero hLowValue"){ck("public",name+".row."+n+".zero_inlet",semanticDefeq(re.hLowValue,"l=0"));type="f (i-1)=5";}
    else if(t==="hPhaseOne hLowValue"){ck("public",name+".row."+n+".one_inlet",semanticDefeq(re.hLowValue,"l=1"));type="f (i-1)="+parents[1];}
    else type=valueType(t,re);
    ck("public",name+".row."+n+".field."+k,semanticDefeq(type,expected[k]),{term:t,type,expected:expected[k]});types.push({term:t,type,expected:expected[k]});
   }
   branchResults.push({row:globalRow,private_row:n,branch:name,complete_conclusion:publicRows[globalRow],tuple:types});
  }
 }

 const affineLedger=[],affineStates={};
 for(const C of plan.contexts){
  const sig=U.signature(S,C.lemma),bs=binders(sig),hm=Object.fromEntries(bs.map(x=>[x.name,x.type])),state={};
  for(const b of bs.filter(x=>x.type==="Nat"))state["nat_"+b.name]={rel:"ge",poly:poly(b.name)};
  for(const[name,keys]of Object.entries(C.field_keys)){
   const fs=facts(hm[name]);ck("affine_inlets",C.id+"."+name+".arity",fs.length===keys.length);
   fs.forEach((raw,k)=>state[keys[k]]={...rel(raw),origin:raw});
  }
  ck("affine",C.id+".proof_is_small_omega",body(S,C.lemma)==="omega");
  for(const step of C.steps){
   const[kind,name]=step;let derived;
   if(kind==="lin"){
    let sum={};for(const[ref,w]of step[3]){const q=state[ref],weight=BigInt(w);if(!q)throw Error("missing affine premise "+ref);if(step[2]==="eq"&&q.rel!=="eq")throw Error("inequality in equality");if(q.rel==="ge"&&weight<0n)throw Error("negative inequality multiplier");sum=plus(sum,q.poly,weight);}derived={rel:step[2],poly:sum};
   }else if(kind==="round"){
    const q=state[step[2]],d=BigInt(step[3]),out={};if(!q||q.rel!=="ge"||d<=0n)throw Error("invalid rounding");
    for(const[v,n]of Object.entries(q.poly)){if(v==="$")out.$=floorDiv(n,d);else{if(n%d!==0n)throw Error("nonintegral coefficient division");out[v]=n/d;}}derived={rel:"ge",poly:out};
   }else if(kind==="eqbounds"){
    const a=state[step[2]],b=state[step[3]];if(!a||!b||a.rel!=="ge"||b.rel!=="ge"||!samePoly(a.poly,times(b.poly,-1n)))throw Error("nonopposite bounds");derived={rel:"eq",poly:a.poly};
   }else throw Error("unknown affine method");
   ck("affine",C.id+"."+name,samePoly(derived.poly,poly(step.at(-1))),{method:kind,premises:step.slice(2,-1),expression:step.at(-1),polynomial:repr(derived.poly)});
   state[name]=derived;affineLedger.push({context:C.id,name,method:kind,relation:derived.rel,expression:step.at(-1),polynomial:repr(derived.poly)});
  }
  const goals=facts(sig.returnType);ck("affine",C.id+".five_goals",goals.length===5&&C.conclusion_keys.length===5);
  for(let n=0;n<goals.length;n++){const g=rel(goals[n]),d=state[C.conclusion_keys[n]];ck("affine",C.id+".goal."+n,g.rel==="eq"&&d.rel==="eq"&&samePoly(g.poly,d.poly),{goal:goals[n],derived:C.conclusion_keys[n]});}
  affineStates[C.id]=state;
 }
 const balanceLedger=[];
 for(const[name,parents]of [["first",[5,14]],["second",[6,15]]]){
  const sig=U.signature(S,"repair_"+name+"_f_balance"),hm=Object.fromEntries(binders(sig).map(x=>[x.name,x.type])),arms=split(hm.hPhase,"∨");
  ck("balances",name+".exact_cases",arms.length===2&&body(S,"repair_"+name+"_f_balance")==="rcases hPhase with h | h <;> omega");
  for(let n=0;n<2;n++){
   const fs=facts(arms[n]),assign={P:String(parents[n]),l:String(n),pb:String(n)};
   ck("balances",name+".phase."+n,fs.length===3&&sameType(fs[0],"P="+parents[n])&&sameType(fs[1],"l="+n)&&sameType(fs[2],"pb="+n));
   const given=rel(subst(hm.hEq,assign)),goal=rel(sig.returnType);
   ck("balances",name+".identity."+n,given.rel==="eq"&&goal.rel==="eq"&&samePoly(given.poly,goal.poly),{phase:assign,hypothesis:hm.hEq,conclusion:sig.returnType,polynomial:repr(goal.poly)});
   balanceLedger.push({branch:name,phase:assign,identity:repr(goal.poly)});
  }
 }
 const leafLedger=[],savedPlan=JSON.parse(B.leaf_plan.raw);let feasible=0;
 for(const[name,offset]of [["first",0],["second",11]]){
  const helper="repair_"+name+"_f_rows",sig=U.signature(S,helper),hm=Object.fromEntries(binders(sig).map(x=>[x.name,x.type])),raw=body(S,helper),rows=split(sig.returnType,"∨"),first=name==="first";
  const expectedF="F≤18 ∧ n≤1 ∧ b≤1 ∧ x≤1 ∧ l≤1 ∧ 10*n≤F+l ∧ F+l≤10*n+9 ∧ 10*b≤F+x ∧ F+x≤10*b+9";
  ck("leaves",name+".exact_F_domain",sameType(hm.hF,expectedF));
  ck("leaves",name+".exact_D_domain",sameType(hm.hD,"D=4 ∨ D=5 ∨ D=6 ∨ D=9"));
  ck("leaves",name+".exact_A_relation",sameType(hm.hA,first?"A+1=D+9*c":"A+3=D"));
  ck("leaves",name+".exact_F_balance",sameType(hm.hEq,first?"A+10*n=F+5+b":"A+10*n=F+6+b"));
  ck("leaves",name+".exhaustive_bits",raw.includes("have hn : n=0 ∨ n=1 := by omega")&&raw.includes("have hb : b=0 ∨ b=1 := by omega")&&(!first||sameType(hm.hc,"c≤1")&&raw.includes("have hcCases : c=0 ∨ c=1 := by omega")));
  ck("leaves",name+".D_case_order",raw.includes("rcases hD with rfl | rfl | rfl | rfl"));
  const dBlocks=bullets(raw,2);ck("leaves",name+".four_D_blocks",dBlocks.length===4);
  const hit=[];
  for(let di=0;di<4;di++){
   const D=[4,5,6,9][di],cBlocks=first?bullets(dBlocks[di],4):[dBlocks[di]];
   ck("leaves",name+".D"+D+".c_blocks",cBlocks.length===(first?2:1));
   for(let ci=0;ci<cBlocks.length;ci++){
    const c=first?ci:null,Avalue=first?D+9*c-1:D-3,cb=cBlocks[ci],nBlocks=bullets(cb,first?6:4),av=/have hAValue : A=(\d+) := by omega/.exec(cb);
    ck("leaves",name+".D"+D+".c"+c+".A",!!av&&Number(av[1])===Avalue&&cb.includes("subst A"));
    ck("leaves",name+".D"+D+".c"+c+".n_blocks",nBlocks.length===2&&cb.includes("rcases hn with rfl | rfl"));
    for(let n=0;n<2;n++){
     const bBlocks=bullets(nBlocks[n],first?8:6);ck("leaves",name+".D"+D+".c"+c+".n"+n+".b_blocks",bBlocks.length===2&&nBlocks[n].includes("rcases hb with rfl | rfl"));
     for(let b=0;b<2;b++){
      const leaf=bBlocks[b].trim(),F=Avalue+10*n-(first?5:6)-b,lLo=Math.max(0,10*n-F),lHi=Math.min(1,10*n+9-F),xLo=Math.max(0,10*b-F),xHi=Math.min(1,10*b+9-F),ok=F>=0&&F<=18&&lLo<=lHi&&xLo<=xHi,id=name+".D"+D+".c"+c+".n"+n+".b"+b;
      const planned=savedPlan.find(x=>x.lemma===name&&x.D===D&&x.c===c&&x.n===n&&x.b===b);
      ck("leaves",id+".plan_unique",!!planned&&savedPlan.filter(x=>x.lemma===name&&x.D===D&&x.c===c&&x.n===n&&x.b===b).length===1&&planned.A===Avalue);
      let row=null;
      if(!ok){
       ck("leaves",id+".infeasible_omega",leaf==="omega"&&planned.row===null,{F,l_interval:[lLo,lHi],x_interval:[xLo,xHi],reason:F<0||F>18?"Nat/F upper bound":"empty integer carry interval"});
      }else{
       const exact=tupleFromExact(leaf),rCount=(exact.expr.match(/Or\.inr/g)||[]).length,lCount=(exact.expr.match(/Or\.inl/g)||[]).length;
       row=rCount;
       ck("leaves",id+".row_position",row<rows.length&&lCount===(row===rows.length-1?0:1)&&planned.row===row+offset);
       const fv=/have hFValue : F=(\d+) := by omega/.exec(leaf);
       ck("leaves",id+".F_value",!!fv&&Number(fv[1])===F&&leaf.includes("subst F"));
       const fixed={F,A:Avalue,D,n,b,...(first?{c}:{})},rf=facts(rows[row]);
       ck("leaves",id+".tuple_arity",exact.terms.length===rf.length);
       for(let k=0;k<rf.length;k++){
        const eqn=split(rf[k],"="),left=peel(eqn[0]),value=Number(peel(eqn[1]));let proved=false;
        if(Object.hasOwn(fixed,left))proved=value===fixed[left]&&exact.terms[k]==="rfl";
        else if(left==="l")proved=lLo===lHi&&value===lLo&&exact.terms[k]==="hlValue"&&leaf.includes("have hlValue : l="+value+" := by omega");
        else if(left==="x")proved=xLo===xHi&&value===xLo&&exact.terms[k]==="hxValue"&&leaf.includes("have hxValue : x="+value+" := by omega");
        ck("leaves",id+".goal."+k,eqn.length===2&&proved,{goal:rf[k],F,l_interval:[lLo,lHi],x_interval:[xLo,xHi]});
       }
       feasible++;hit.push(row);
      }
      leafLedger.push({branch:name,D,c,A:Avalue,n,b,F,l_interval:[lLo,lHi],x_interval:[xLo,xHi],feasible:ok,private_row:row,public_row:row===null?null:row+offset,proof:leaf});
     }
    }
   }
  }
  ck("leaves",name+".every_private_row_once",eq(hit.slice().sort((a,b)=>a-b),rows.map((_,n)=>n)));
 }
 ck("leaves","all48_symbolic_source_leaves",leafLedger.length===48&&savedPlan.length===48);
 ck("leaves","thirteen_feasible_thirtyfive_impossible",feasible===13&&leafLedger.filter(x=>!x.feasible).length===35);

 const ac=callArgs(auditProof,"exact "+fqn,15),auditLedger=[];
 ck("audit","all15_exact_operands",eq(ac,T.names));
 for(let n=0;n<ac.length;n++){const type=valueType(ac[n],env),expected=binders(AT)[n].type;ck("audit","type."+n,semanticDefeq(type,expected),{formal:T.names[n],actual:ac[n],type,expected});auditLedger.push({formal:T.names[n],actual:ac[n],type});}
 ck("calls","twelve_calls_105_arguments",callLedger.length===12&&callLedger.reduce((n,x)=>n+x.args.length,0)===105);
 const oldPeer=JSON.parse(B.old_peer_reproduction.raw),author=JSON.parse(B.author_report.raw),ae=JSON.parse(B.author_execution.raw),receipt=JSON.parse(B.native_failure_receipt.raw),gate=JSON.parse(B.native_gate.raw);
 ck("reuse","old2397_16_bound",oldPeer.checks===2397&&oldPeer.findings===16&&eq(oldPeer.source,B.original_source.pin)&&eq(oldPeer.audit,B.audit.pin));
 ck("reuse","new_author69_7_unchanged",author.checkCount===69&&author.findingCount===7&&eq(author.source,B.source.pin)&&eq(author.audit,B.audit.pin));
 ck("reuse","one_author_no_failure",ae.sourceBuilds===1&&ae.authorComparisons===1&&ae.failedComparisons===0&&ae.sourceEdits===0&&ae.auditEdits===0);
 ck("native_history","original_compile_replay_exact",receipt.results.length===2&&receipt.results[0].kind==="compile"&&receipt.results[0].status==="PASS"&&receipt.results[1].kind==="official_default_replay"&&receipt.results[1].exit_code===-9&&receipt.results[1].limit_reason==="REPLAY_LIMIT");
 ck("native_history","audit_unattempted_no_admission",!receipt.results.some(x=>x.kind==="audit")&&gate.exit_code===1);
 ck("scope","no_parent_or_native_replay",I.old_suite_replay===false&&I.original608_replay===false&&I.author_builder_replay===false&&I.native===null&&I.host===null&&I.activation===null);
 const findings=[
 {id:1,topic:"Scope",result:"Independent incremental review of Root370's full15 proof decomposition only. The original2397/16 source review and three physical helpers are reused without replay."},
 {id:2,topic:"Exact public type",result:"All15 caller arguments and the full13 correlated-row conclusion are byte-identical to b840. No new guard, bound, room, admissibility or after-carry premise is introduced."},
 {id:3,topic:"Audit",result:"The original cd04 audit is literal. Its complete15-argument application, import, namespace visibility and fully qualified axiom query are retained."},
 {id:4,topic:"Inverse",result:"Removing exactly the six added private helpers and restoring the original public declaration recovers the entire original source. Existing helpers, imports, options and query are unchanged."},
 {id:5,topic:"A/E first phase",result:"Seventeen exact affine/rounding certificate steps establish all five conclusions for every Nat tuple satisfying the new first-A/E contract, including all D values from4 through9."},
 {id:6,topic:"A/E second phase",result:"Fourteen exact affine/rounding steps establish all five second-A/E conclusions over the full stated Nat domain, without assuming outgoing A0 or reflected E1 as extra premises."},
 {id:7,topic:"F balance",result:"The two phase alternatives for each F balance lemma reduce to the same exact linear identity. All four symbolic substitution identities are checked."},
 {id:8,topic:"F-row proof partition",result:"The source partitions only its advertised D alternatives and n/b/c bit cases. Every one of its48 symbolic proof leaves is parsed from the source structure."},
 {id:9,topic:"Feasibility",result:"Each leaf fixes A and F by its equations. Ordinary and reflected carry intervals then prove35 leaves impossible and the13 stated rows sufficient. No old608 computation or coefficient enumeration is executed."},
 {id:10,topic:"Free carries",result:"The l/x interval variables remain quantified. Only the four special F9 rows assert forced l/x values; no unproved following bit is inserted into any other row."},
 {id:11,topic:"Physical column applications",result:"All three original column_constraints and three growing_balance calls use the same f/a/e functions, their N/N+1/N+2 widths, and the exact original strict-room/growth fields."},
 {id:12,topic:"New helper applications",result:"All69 arguments to the six new helpers are type-checked after the explicit source rewrites, including every conjunction projection. Together with the36 physical-helper arguments this covers105 operands."},
 {id:13,topic:"Public reconstruction",result:"All13 public disjunction constructors and every tuple field are matched to the exact original row. E values use only E=D+7 and the row's D equality."},
 {id:14,topic:"Previous-F correlations",result:"The original phase disjunctions justify the5/14 and6/15 alternatives. Special rows retain their exact phase-zero/phase-one implications and following F reflected-bit correlations."},
 {id:15,topic:"Proof organization",result:"The public proof contains no omega invocation. The new private lemmas isolate the arithmetic and explicit case leaves; this structural fact does not predict native runtime."},
 {id:16,topic:"Native failure history",result:"Original compilePASS and default replayREPLAY_LIMIT rc-9 are retained. The imported audit was unattempted and the old sequence did not admit the theorem."},
 {id:17,topic:"Accounting and authority",result:"This source comparison performs no native/Lean invocation, object creation, activation, controller/queue change, quota change or reset of earlier charges."},
 {id:18,topic:"Status",result:"SOURCE_ONLY_UNCOMPILED for the selected repair. Mathematical/source checks do not establish successful elaboration, kernel replay, performance improvement or global P196 closure."}
 ];
 const byCategory={};for(const c of checks)byCategory[c.category]=(byCategory[c.category]||0)+1;
 return {schema:"p196-independent-full15-proof-repair-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:I.reviewer,target_author:I.target_author,source:B.source.pin,audit:B.audit.pin,original_source:B.original_source.pin,checks:checks.length,findings:findings.length,category_counts:byCategory,public_arguments:15,helper_calls:12,helper_arguments:105,audit_arguments:15,new_helpers:6,new_affine_steps:affineLedger.length,balance_identities:balanceLedger.length,proof_leaves:leafLedger.length,feasible_rows:feasible,impossible_proof_leaves:35,complete_type:T.source_type,call_ledger:callLedger,public_rows:branchResults,affine_certificate:affineLedger,balance_certificate:balanceLedger,leaf_certificate:leafLedger,audit_ledger:auditLedger,findings_detail:findings,checks_detail:checks,source_corrections:0,audit_corrections:0,native:null,host:null,controller:null,activation:null,old_suite_replay:false,original608_replay:false,author_builder_replay:false,performance_claim:null};
}catch(e){return {schema:"p196-independent-full15-proof-repair-report-v1",status:"FAIL_REVIEWER_OR_CANDIDATE_UNCLASSIFIED",reviewer:I.reviewer,target_author:I.target_author,error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,activation:null};}
}
