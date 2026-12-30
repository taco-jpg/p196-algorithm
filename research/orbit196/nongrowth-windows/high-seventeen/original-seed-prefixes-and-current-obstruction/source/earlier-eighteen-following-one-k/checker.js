function authorEarlierEighteenFollowingOneK(I) {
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
function valueType(t,env){t=t.trim();if(t.startsWith("⟨"))return pairType(split(t.slice(1,-1),",").map(x=>valueType(x,env)));const bare=peel(t);if(Object.hasOwn(env,t))return env[t];if(Object.hasOwn(env,bare))return env[bare];if(/^(?:m|k|j|c|b|f|a|e|d)\s+\(?i/.test(bare)||/^(?:carry|backCarry)\s+[mkjcbfaed]\s/.test(bare)||/^\d+$/.test(bare)||["N+1","N+2","i+1","i+2"].includes(compact(bare)))return "Nat";return refType(t,env);}
function rewrite(type,ref,env){const xs=split(valueType(ref,env),"=");if(xs.length!==2)throw Error("not equality rewrite");const lhs=peel(semantic(xs[0])),rhs=semantic(xs[1]),raw=semantic(type);if(!/^[A-Za-z_][A-Za-z0-9_]*$/.test(lhs))throw Error("nonscalar rewrite "+ref);const re=new RegExp("\\b"+lhs+"\\b","g");if(!re.test(raw))throw Error("rewrite lhs absent "+ref);return raw.replace(re,"("+rhs+")");}
function rewriteMany(type,refs,env){for(const ref of refs)type=rewrite(type,ref,env);return type;}
const semanticPairs=[
["nextColumns m N (i+1)","MK1"],
["backCarry m N (i+2)","ma2"],["backCarry m N (i+1)","mb1"],["backCarry m N i","mb0"],
["carry m (i+2)","mn2"],["carry m (i+1)","ml1"],["m (i+1)","M1"],["m i","M0"],
["backCarry k (N+1) (i+1)","kb1"],["backCarry j (N+1) (i+1)","jb1"],["backCarry c (N+1) (i+1)","cb1"],
["carry k (i+1)","kl1"],["carry j (i+1)","jl1"],["k (i+1)","K1"],["j (i+1)","J1"],["c (i+1)","C1"]
].map(([a,b])=>[compact(a),b]).sort((a,b)=>b[0].length-a[0].length);
function normalizeIndex(s){return s.replaceAll("((i+1)-1)","i").replaceAll("((i+1)+1)","(i+2)");}
function semantic(raw){let s=normalizeIndex(compact(raw));for(const[a,b]of semanticPairs)s=s.split(a).join(b);return s;}
function semanticDefeq(a,b){return eq(logicalDefeq(semantic(a)),logicalDefeq(semantic(b)));}
function eqTrans(a,b){const x=split(a,"="),y=split(b,"=");if(x.length!==2||y.length!==2||!semanticDefeq(x[1],y[0]))throw Error("trans middle mismatch");return x[0]+"="+y[1];}
function tupleFromExact(raw){const at=raw.indexOf("exact ");if(at<0)throw Error("no exact row");const s=raw.slice(at+6),lo=s.indexOf("⟨"),hi=s.lastIndexOf("⟩");if(lo<0||hi<lo)throw Error("no exact tuple");return {expr:s,terms:split(s.slice(lo+1,hi),",")};}

try {
 const B=I.bodies,S=B.source.raw,A=B.audit.raw,BI=JSON.parse(B.build_input.raw),M=JSON.parse(B.metadata.raw),BE=JSON.parse(B.build_execution.raw);
 for(const[n,v]of Object.entries(B))ck("custody",n,eq(H.textPin(v.raw),v.pin));
 const endpoint="earlier_eighteen_following_one_k_minimum",fqn="P196.Direct196Nongrowth.EarlierEighteenFollowingOneK."+endpoint;
 const parentName="earlier_eighteen_following_zero_k_profiles",parentFqn="_root_.P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK."+parentName;
 const coreName="nongrowing_one_back_minimum",coreFqn="_root_.P196.Direct196Nongrowth.NongrowingOneBackMinimum."+coreName;
 const T=U.signature(S,endpoint),PT=U.signature(B.parent.raw,parentName),AT=U.signature(A,"audit_"+endpoint),P=body(S,endpoint),env=Object.fromEntries(binders(T).map(x=>[x.name,x.type])),callLedger=[],branches=[];
 ck("type","same34_binders",T.names.length===34&&eq(T.names,PT.names)&&eq(T.groups,PT.groups));
 ck("type","whole_parent_first",split(T.returnType,"∧").length===2&&peel(split(T.returnType,"∧")[0])===peel(PT.returnType));
 ck("type","literal_parent_return",T.returnType.startsWith("("+PT.returnType+") ∧"));
 ck("type","exact_append",sameType(split(T.returnType,"∧")[1],"(backCarry k (N+1) (i+1)=1 → 10≤k (i+1) ∧ m (i+1)≠0 ∧ m (i+1)≠9)"));
 ck("type","complete_metadata",M.complete_type===T.source_type&&M.full_arity===34);
 ck("type","audit_full34",sameType(T.source_type,AT.source_type)&&eq(T.names,AT.names));
 ck("scope","one_public",eq(Array.from(strippedCode(S).matchAll(/^theorem\s+(\w+)/gm),x=>x[1]),[endpoint]));
 ck("scope","exact_imports",eq(Array.from(S.matchAll(/^import\s+(\S+)/gm),x=>x[1]),BI.imports));
 ck("scope","no_public_omega",!/\bomega\b/.test(P));
 ck("scope","whole_zero_branch_retained",PT.returnType.includes("((m (i+1)=0 ∧ carry m (i+2)=0")&&PT.returnType.includes("(m (i+1)=9 ∧ carry m (i+2)=1"));
 for(const n of ["back_bit","column_constraints","growing_balance"])ck("literal",n,U.decl(S,n)===U.decl(B.donor.raw,n));
 function applyCall(raw,name,args,E=env,proofs={}){
  const sig=U.signature(raw,name),formal=binders(sig),sub={},ledger=[];
  ck("calls",name+"."+callLedger.length+".arity",args.length===formal.length);
  for(let n=0;n<args.length;n++){
   const expected=subst(formal[n].type,sub),actual=Object.hasOwn(proofs,n)?proofs[n]:valueType(args[n],E);
   ck("calls",name+"."+callLedger.length+".arg"+n,semanticDefeq(actual,expected),{formal:formal[n].name,argument:args[n],actual_type:actual,expected});
   sub[formal[n].name]=args[n];ledger.push({formal:formal[n].name,argument:args[n],actual_type:actual,expected});
  }
  const result=subst(sig.returnType,sub);callLedger.push({name,args,ledger,result});return result;
 }
 env.hParent=applyCall(B.parent.raw,parentName,callArgs(P,parentFqn,34));
 ck("proof","whole_parent_pair",P.includes("refine ⟨hParent,?_⟩\n  intro hOne"));
 env.hOne="backCarry k (N+1) (i+1)=1";
 env.h31=valueType("hParent.1",env);env.hCore=valueType("h31.2",env);
 ck("proof","core_projections",P.includes("have h31 := hParent.1")&&P.includes("have hCore := h31.2"));
 const rows=split(valueType("h31.1.2",env),"∨");
 ck("phases","eleven_retained_rows",rows.length===11);
 rows.forEach((r,n)=>env["h"+n]=r);
 const phase="backCarry j (N+1) (i+1)=1 ∨ backCarry c (N+1) (i+1)=1";
 const phaseStart=P.indexOf("  have hPhase"),phaseEnd=P.indexOf("  have hWide"),phaseProof=P.slice(phaseStart,phaseEnd),phaseBranches=bullets(phaseProof,4);
 ck("phases","all11_exact_cases",phaseBranches.length===11&&phaseProof.includes("rcases h31.1.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10"));
 for(let n=0;n<11;n++){
  const q=phaseBranches[n].trim();
  if([0,1,2,3,7,8].includes(n)){
   const m=/^cases \((h\d+(?:\.[12])+)\.symm\.trans (hCore\.2\.1|hOne)\)$/.exec(q);
   ck("phases","contradiction_shape."+n,!!m);
   const left=valueType(m[1],env),right=valueType(m[2],env),xs=split(left,"="),joined=eqTrans(xs[1]+"="+xs[0],right),ends=split(joined,"=");
   ck("phases","incompatible_values."+n,ends.length===2&&/^\d+$/.test(peel(ends[0]))&&/^\d+$/.test(peel(ends[1]))&&BigInt(peel(ends[0]))!==BigInt(peel(ends[1])),{left,right,contradiction:joined});
   branches.push({row:n,kind:"impossible_under_retained_core_and_one",projection:m[1],contradiction:joined});
  }else{
   const m=/^exact Or\.(inl|inr) (h\d+(?:\.[12])+)$/.exec(q);
   ck("phases","constructor."+n,!!m);
   const got=valueType(m[2],env),expected=split(phase,"∨")[m[1]==="inl"?0:1];
   ck("phases","same_reflected_field."+n,semanticDefeq(got,expected),{projection:m[2],actual:got,expected});
   branches.push({row:n,kind:m[1],projection:m[2],field:got});
  }
 }
 env.hPhase=phase;
 env.hWide="i+1<N+1";
 ck("room","same_current_room",P.includes("have hWide : i+1<N+1 := Nat.lt_trans hNextRoom (Nat.lt_succ_self N)")&&sameType(env.hNextRoom,"i+1<N"));
 env.hBig=applyCall(B.core.raw,coreName,callArgs(P,coreFqn,16));
 ck("core","ten_lower_result",semanticDefeq(env.hBig,"10≤k (i+1)"));
 const cs=applyCall(S,"column_constraints",callArgs(P,"column_constraints",5)),fs=facts(cs),names=["hMBound","hMLowBit","hMNextBit","hMBackBit","hMAfterBit","hMOrdLo","hMOrdHi","hMRefLo","hMRefHi"];
 ck("physical","same_M_nine_fields",fs.length===9&&P.includes("⟨"+names.join(",")+"⟩"));fs.forEach((t,n)=>env[names[n]]=t);
 ck("index","exact_sub_cancel",P.includes("have hIndex : (i+1)-1=i := Nat.add_sub_cancel i 1"));
 const growthArgs=callArgs(P,"growing_balance",7);
 ck("room","positive_next_exact",growthArgs[4]==="(Nat.zero_lt_succ i)");
 env.hMG=applyCall(S,"growing_balance",growthArgs,env,{4:"0<i+1"});
 const mr=["hNextMaps.1","hCore.2.1","hCore.2.2.2.2.1","hCore.2.2.2.1"];
 ck("rewrites","growth_same_previous",P.includes("rw [hNextMaps.1,hIndex,hCore.2.1,hCore.2.2.2.2.1,hCore.2.2.2.1] at hMG"));
 env.hMG=normalizeIndex(compact(env.hMG));env.hMG=rewriteMany(env.hMG,mr,env);
 env.hSmallM="m (i+1)=0 ∨ m (i+1)=9";
 const smallArgs=callArgs(P,"previous_eighteen_zero_or_nine_output_small",12);
 ck("rewrites","ordinary_lower",compact(smallArgs[5])===compact("(by simpa only [hCore.2.2.2.1] using hMOrdLo)"));
 ck("rewrites","ordinary_upper",compact(smallArgs[6])===compact("(by simpa only [hCore.2.2.2.1] using hMOrdHi)"));
 env.hSmallResult=applyCall(S,"previous_eighteen_zero_or_nine_output_small",smallArgs,env,{5:rewrite(env.hMOrdLo,"hCore.2.2.2.1",env),6:rewrite(env.hMOrdHi,"hCore.2.2.2.1",env)});
 ck("proof","small_conditional_type",P.includes("have hSmallIf (hSmallM : m (i+1)=0 ∨ m (i+1)=9) : k (i+1)≤9 :=")&&semanticDefeq(env.hSmallResult,"k (i+1)≤9"));
 const finalBranches=bullets(P.slice(P.indexOf("  refine ⟨hBig,?_,?_⟩")),2);
 ck("proof","two_final_negations",finalBranches.length===2);
 for(let n=0;n<2;n++){
  const local=n===0?"hZero":"hNine",side=n===0?"inl":"inr",value=n===0?0:9;
  ck("proof","negation_inlet."+n,finalBranches[n].startsWith("intro "+local));
  const args=callArgs(finalBranches[n],"ten_not_small",3);
  ck("proof","same_small_function."+n,compact(args[2])===compact("(hSmallIf (Or."+side+" "+local+"))"));
  const result=applyCall(S,"ten_not_small",args,env,{2:env.hSmallResult});
  ck("proof","false_result."+n,result==="False"&&split(env.hSmallM,"∨").some(x=>semanticDefeq(x,"m (i+1)="+value)));
 }

 const affineLedger=[];
 for(const C of I.affine_plan.contexts){
  const sig=U.signature(S,C.lemma),bds=binders(sig),hm=Object.fromEntries(bds.map(x=>[x.name,x.type])),state={};
  for(const b of bds.filter(x=>x.type==="Nat"))state["nat_"+b.name]={rel:"ge",poly:poly(b.name)};
  for(const[name,keys]of Object.entries(C.fields)){
   const vals=facts(subst(hm[name],C.substitution));ck("scalar_inlets",C.id+"."+name,vals.length===keys.length);
   vals.forEach((x,n)=>state[keys[n]]={...rel(x),origin:x});
  }
  if(C.lemma==="previous_eighteen_zero_or_nine_output_small"){
   ck("scalar_partition",C.id+".exact_two_arms",sameType(hm.hQ,"q=0 ∨ q=9")&&body(S,C.lemma).startsWith("rcases hQ with rfl | rfl"));
   ck("scalar_partition",C.id+".inlet_substitution",Object.keys(C.substitution).length===1&&["0","9"].includes(C.substitution.q));
  }else ck("scalar_partition","ten_not_small_exact_omega",body(S,C.lemma)==="omega");
  for(const step of C.steps){
   const[kind,name]=step;let derived;
   if(kind==="lin"){let sum={};for(const[ref,w]of step[3]){const q=state[ref],weight=BigInt(w);if(!q)throw Error("missing scalar "+ref);if(step[2]==="eq"&&q.rel!=="eq")throw Error("inequality in equality");if(q.rel==="ge"&&weight<0n)throw Error("negative inequality multiplier");sum=plus(sum,q.poly,weight);}derived={rel:step[2],poly:sum};
   }else if(kind==="round"){const q=state[step[2]],d=BigInt(step[3]),out={};if(!q||q.rel!=="ge"||d<=0n)throw Error("invalid rounding");for(const[v,n]of Object.entries(q.poly)){if(v==="$")out.$=floorDiv(n,d);else{if(n%d!==0n)throw Error("nonintegral rounding");out[v]=n/d;}}derived={rel:"ge",poly:out};
   }else if(kind==="eqbounds"){const a=state[step[2]],b=state[step[3]];if(!a||!b||a.rel!=="ge"||b.rel!=="ge"||!samePoly(a.poly,times(b.poly,-1n)))throw Error("nonopposite scalar bounds");derived={rel:"eq",poly:a.poly};
   }else throw Error("unknown scalar step");
   ck("scalar",C.id+"."+name,samePoly(derived.poly,poly(step.at(-1))),{method:kind,expression:step.at(-1),polynomial:repr(derived.poly)});
   state[name]=derived;affineLedger.push({context:C.id,name,method:kind,relation:derived.rel,polynomial:repr(derived.poly)});
  }
  if(C.false_goal){const d=state[C.false_goal];ck("scalar",C.id+".contradiction",d.rel==="ge"&&constant(d.poly)&&(d.poly.$||0n)<0n&&sig.returnType==="False");}
  else{const g=rel(subst(sig.returnType,C.substitution)),d=state[C.goal];ck("scalar",C.id+".full_goal",g.rel==="ge"&&d.rel==="ge"&&samePoly(g.poly,d.poly));}
 }
 const arithmeticBody=body(S,"previous_eighteen_zero_or_nine_output_small"),ab=bullets(arithmeticBody,2);
 ck("scalar_proof","two_symbolic_cases",ab.length===2&&ab[0].includes("have hn : n=0 := by omega")&&ab[0].includes("have hbZero : b=0 := by omega")&&ab[0].includes("subst n\n    subst b\n    omega")&&ab[1].includes("have hn : n=1 := by omega")&&ab[1].endsWith("subst n\n    omega"));
 ck("scalar","thirteen_new_certificate_steps",affineLedger.length===13);
 const auditArgs=callArgs(body(A,"audit_"+endpoint),"exact "+fqn,34),auditLedger=[];
 ck("audit","full34_applied",eq(auditArgs,T.names));
 for(let n=0;n<34;n++){const actual=valueType(auditArgs[n],env),expected=binders(AT)[n].type;ck("audit","operand"+n,semanticDefeq(actual,expected),{name:T.names[n],actual_type:actual,expected});auditLedger.push({name:T.names[n],argument:auditArgs[n],type:actual});}
 ck("audit","namespace_import_query",A.startsWith("import P196.Direct196Nongrowth.EarlierEighteenFollowingOneK\n")&&A.includes("#print axioms "+fqn)&&S.includes("#print axioms "+fqn));
 ck("calls","seven_calls80_operands",callLedger.length===7&&callLedger.reduce((n,c)=>n+c.args.length,0)===80);
 const coreReport=JSON.parse(B.core_author_report.raw);
 ck("reuse","core166_firstpair",coreReport.checks===166&&coreReport.findings===12&&eq(coreReport.source,B.core.pin));
 ck("reuse","parent179_donor341",B.parent_peer.pin.git_blob==="5bb3e487f88f764ef25b2ad359c1e411756ddc4d"&&B.donor_peer.pin.git_blob==="47d518c8dbf195431b27447d8efa6ff9f82cadb7");
 ck("history","one_build_zero_native",BE.source_builds===1&&BE.failures===0&&BE.native===null);
 ck("scope","no_old_replay_actual_edit",I.old_suite_replay===false&&I.author_builder_replay===false&&I.native===null&&I.host===null&&I.actual24_edit===false);
 const findings=[
 {id:1,topic:"Scope",result:"Author comparison of an additive full34 source. No original actual24 module is edited."},
 {id:2,topic:"Complete domain",result:"All34 original binder names and types are literal. No additional current/following room, map, carry or guard premise is introduced."},
 {id:3,topic:"Parent preservation",result:"The complete old34 result is the first conjunct and the public proof returns its unchanged supplier result."},
 {id:4,topic:"Zero-K branches",result:"Both original M0/M9 preimages and every following K/J/C carry field in the old reflected-zero implication remain literal."},
 {id:5,topic:"One-K phase join",result:"Eleven retained rows are inspected through exact projections. Four M9 rows contradict the parent M18 core, two rows contradict reflectedK1, and five rows yield reflectedJ1 or reflectedC1."},
 {id:6,topic:"Current minimum",result:"The new full16 core receives the same K/J/C functions, common width N+1, index i+1, original current maps and exact lower10 fields."},
 {id:7,topic:"Room and index",result:"Existing i+1<N supplies the needed common-width room. Positivity and (i+1)-1=i use explicit Nat theorems."},
 {id:8,topic:"Growth relation",result:"The SAME growing M->K relation at i+1 uses only retained M_i18, lowerM_(i+1)1 and reflectedM_i1. All following M bits stay quantified."},
 {id:9,topic:"M0 branch",result:"Ordinary and reflected bounds force nextlowerM0/currentbackM0 under Mnext0, and the growth balance gives Knext9."},
 {id:10,topic:"M9 branch",result:"Under Mnext9 the ordinary bounds force nextlowerM1; the growth balance gives Knext=8+currentbackM<=9."},
 {id:11,topic:"New certificates",result:"Thirteen exact affine/integer-rounding steps verify the two small Nat contracts over their complete stated domains. No old608 classifier or coefficient enumeration is executed."},
 {id:12,topic:"Applications",result:"All80 supplier operands across7 calls and all34 audit operands are checked, including the exact eleven-row phase projections."},
 {id:13,topic:"Dependency status",result:"Parent179 and donor341 source reviews are reused. Core16 author166 is bound with its independent status still pending in the frozen input; no old proof suite is rerun."},
 {id:14,topic:"Status",result:"SOURCE_ONLY_UNCOMPILED. No compilation, kernel replay, runtime claim, admission, activation, queue/controller action or native budget reset occurs."}
 ];
 const categories={};for(const c of checks)categories[c.category]=(categories[c.category]||0)+1;
 return {schema:"p196-earlier-eighteen-following-one-k-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:I.author,source:B.source.pin,audit:B.audit.pin,parent_source:B.parent.pin,core_source:B.core.pin,checks:checks.length,findings:findings.length,category_counts:categories,full_arity:34,helper_calls:7,helper_operands:80,audit_operands:34,new_affine_steps:affineLedger.length,complete_type:T.source_type,call_ledger:callLedger,audit_ledger:auditLedger,phase_branches:branches,affine_certificate:affineLedger,findings_detail:findings,checks_detail:checks,source_corrections:0,audit_corrections:0,native:null,host:null,activation:null,old_suite_replay:false,author_builder_replay:false,actual24_edit:false};
}catch(e){return {schema:"p196-earlier-eighteen-following-one-k-author-report-v1",status:"FAIL_AUTHOR_OR_CANDIDATE_UNCLASSIFIED",error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,host:null,activation:null};}
}
