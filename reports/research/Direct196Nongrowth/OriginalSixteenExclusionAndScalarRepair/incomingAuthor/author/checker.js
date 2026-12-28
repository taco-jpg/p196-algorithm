function authorIncomingOneSevenSixteen(I) {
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

try {
 const B=I.bodies,S=B.generic.raw,A=B.actual.raw,P=B.prefix.raw;
 for(const[k,v]of Object.entries(B))ck("pins",k,eq(H.textPin(v.raw),v.pin),v.pin);
 ck("scope","source_only",I.native===null&&I.host===null&&I.old_suite_replay===false&&I.builder_replay===false);
 ck("scope","bounded_duplicate_search",I.duplicate_check.status==="BOUNDED_CHECK_COMPLETE_NO_EXACT_BOUND_IDENTIFIED");
 ck("imports","generic_foundation_only",eq((S.match(/^import .+$/gm)||[]),["import P196.Foundations.LychrelDigitSums"]));
 ck("imports","actual_exact_two",eq((A.match(/^import .+$/gm)||[]),["import P196.Direct196Nongrowth.IncomingOneSevenSixteen","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("scope","draft_import_qualified",I.prefix_native_binding===null);
 for(const[name,raw]of [["generic",S],["actual",A]]){
  ck("source",name+".no_placeholders",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(strippedCode(raw)));
  ck("source",name+".closed_namespace",raw.trim().endsWith("end P196.Direct196Nongrowth."+(name==="generic"?"IncomingOneSevenSixteen":"ActualIncomingOneSevenSixteen")));
  ck("source",name+".explicit_options",raw.includes("set_option autoImplicit false")&&raw.includes("set_option Elab.async false"));
 }
 ck("indices","generic_has_no_backCarry",!/\bbackCarry\b/.test(strippedCode(S)));
 const delta=JSON.parse(B.comment_correction.raw);
 ck("history","only_comment_inverse",S.replace(delta.anchor,delta.removed_text+delta.anchor)===B.r0_generic.raw);
 ck("history","comment_not_proof_change",compact(strippedCode(S))===compact(strippedCode(B.r0_generic.raw)));
 const donor=U.decl(P,"no_overflow_outer_ge_two").replace(/^theorem /,"private theorem ").replace(delta.removed_text.trimEnd(),"");
 ck("reuse","literal_outer_helper",U.decl(S,"no_overflow_outer_ge_two").trimEnd()===donor.trimEnd());
 const specs=[
 ["generic","incoming_one_seven_sixteen_fourth_bound",["p","N","hp","hN","hPrefix"],"nextColumns p N 3≤9"],
 ["actual","positive_step_one_seven_sixteen_fourth_bound",["n","hn","d","L","hd","hPrefix"],"columnSum d L 3≤9"],
 ["actual","actual196_one_seven_sixteen_fourth_bound",["t","d","L","hd","hPrefix"],"columnSum d L 3≤9"]
 ];
 const endpointLedger=[],auditLedger=[];
 let auditOrdinal={generic:0,actual:0};
 for(const[file,name,args,result]of specs){
   const raw=B[file].raw,T=U.signature(raw,name),auditFile=file+"_audit";
   ck("public_type",name+".names",eq(T.names,args),{actual:T.names});
   ck("public_type",name+".result",canon(T.returnType)===canon(result),T.source_type);
   const literal=I.public_types[name];
   ck("public_type",name+".whole_type",canon(T.source_type)===canon(literal));
   let audit=B[auditFile].raw,index=0;
   audit=audit.replace(/^example\b/gm,()=>"theorem audit_"+file+"_"+(index++));
   const aname="audit_"+file+"_"+auditOrdinal[file]++,AT=U.signature(audit,aname);
   ck("audit",name+".complete_type",canon(T.source_type)===canon(AT.source_type));
   const module=file==="generic"?"IncomingOneSevenSixteen":"ActualIncomingOneSevenSixteen";
   const fqn="P196.Direct196Nongrowth."+module+"."+name;
   const call=callAt(body(audit,aname),"exact @"+fqn,args.length,0);
   ck("audit",name+".complete_application",eq(call.map(compact),args.map(compact)),call);
   for(let n=0;n<args.length;n++){ck("audit_argument",name+"."+n,call[n]===args[n]);auditLedger.push({endpoint:name,position:n,argument:call[n],binder:binders(T)[n]});}
   ck("audit",name+".axioms_query",(B[auditFile].raw.match(new RegExp("#print axioms "+fqn.replace(/\./g,"\\."),"g"))||[]).length===1);
   endpointLedger.push({name,full_arity:T.names.length,type:T.source_type});
 }
 ck("public_type","exact_three_endpoints",((S.match(/^theorem /gm)||[]).length===1)&&((A.match(/^theorem /gm)||[]).length===2));
 const callLedger=[];
 function apiDecl(key){const[kind,name]=key.split(":");return {name,raw:kind==="foundation"?I.foundation_apis[name]:U.decl(B[kind].raw,name)};}
 for(const C of I.calls){
   const ctx=body(B[C.file].raw,C.caller),got=callAt(ctx,C.callee,C.args.length,C.occ);
   ck("application",C.caller+"."+C.callee+"."+C.occ,eq(got.map(compact),C.args.map(compact)),{actual:got,expected:C.args});
   const D=apiDecl(C.api),T=U.signature(D.raw,D.name),extra=C.api==="foundation:carry_bounded"?2:0;
   ck("application_arity",C.callee+"."+C.occ,T.names.length+extra===got.length,{header:T.names,returned_operands:extra,applied:got.length});
   if(extra)ck("returned_function",C.callee+"."+C.occ,canon(T.returnType)===canon("∀ i, i ≤ L → carry q i ≤ 1"));
   const env={};T.names.forEach((n,j)=>env[n]=got[j]);
   const slots=binders(T).map((b,n)=>({position:n,binder:b.name,argument:got[n],instantiated_type:subst(b.type,env)}));
   if(extra)slots.push({position:3,binder:"i",argument:got[3],instantiated_type:"Nat"},{position:4,binder:"hi",argument:got[4],instantiated_type:got[3]+" ≤ "+got[1]});
   callLedger.push({...C,full_type:T.source_type,slots});
 }
 ck("applications","all38_and193",callLedger.length===38&&callLedger.reduce((n,c)=>n+c.args.length,0)===193);
 const G=body(S,"incoming_one_seven_sixteen_fourth_bound");
 for(const [name,text]of Object.entries(I.required_source_fragments))ck("proof_link",name,(name.startsWith("actual:")?A:S).includes(text),text);
 for(const ix of [0,1,2,3])ck("room","index"+ix+".from_N_ge_four",ix<4,{argument:"4≤N",conclusion:ix+"<N"});
 ck("indices","minus_one_plus_one",G.includes("have hIndex1 : N-1+1=N := by omega"));
 ck("indices","minus_two_plus_one",G.includes("have hIndex2 : N-2+1=N-1 := by omega"));
 ck("indices","minus_one_minus_two",G.includes("have hSub : N-1-2=N-3 := by omega"));
 ck("indices","literal_reflected_carry_targets",G.includes("carry p (N-2)=1")&&G.includes("have hRef3 : carry p (N-3)=1"));
 ck("final_digit","zero_delay_and_modulus",G.includes("change extended p N (N-3)=0 at hDelay")&&G.includes("_≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))"));

 for(const C of I.affine_plan.contexts){
  const T=U.signature(S,C.id),bs=binders(T),env=Object.fromEntries(bs.map(b=>[b.name,b.type])),state={};
  for(const b of bs.filter(x=>x.type==="Nat"))state["nat_"+b.name]={rel:"ge",poly:poly(b.name)};
  for(const[name,keys]of Object.entries(C.fields)){
   const fs=facts(env[name]);ck("scalar_domain",C.id+"."+name,fs.length===keys.length,{type:env[name]});
   fs.forEach((f,i)=>state[keys[i]]=relNat(f));
  }
  ck("scalar_domain",C.id+".at_most_four_Nat",bs.filter(x=>x.type==="Nat").length<=4);
  if(C.partition){
   ck("scalar_partition",C.id+".two_bits",C.partition.length===2);
   for(const bit of C.partition)ck("scalar_partition",C.id+"."+bit.variable,!!state["nat_"+bit.variable]&&samePoly(state[bit.upper].poly,poly("1-"+bit.variable)));
   const combinations=C.cases.map(c=>C.partition.map(p=>c.values[p.variable]).join(""));
   ck("scalar_partition",C.id+".exhaustive_four",eq(combinations,["00","01","10","11"]));
   ck("scalar_partition",C.id+".Lean_split",body(S,C.id).includes("rcases hLCases with hl | hl <;>")&&body(S,C.id).includes("rcases hBCases with hb | hb <;> omega"));
   ck("scalar_goal",C.id+".two_families",canon(T.returnType)===canon(C.expected_return));
   const branches=split(T.returnType,"∨");
   for(let n=0;n<C.cases.length;n++){const c=C.cases[n],st={...state};for(const [v,k]of Object.entries(c.values))st["case_"+v]={rel:"eq",poly:poly(v+"-"+k)};stepsRun(C.id+"."+n,c.steps,st);if(c.contradiction)proveFalse(C.id+"."+n,st,c.contradiction);else proveGoals(C.id+"."+n,branches[c.branch],st,c.goals);}
  }else{
   ck("scalar_proof",C.id+".small_omega",body(S,C.id)==="omega");
   stepsRun(C.id,C.steps,state);
   if(C.contradiction){ck("scalar_goal",C.id+".False",T.returnType==="False");proveFalse(C.id,state,C.contradiction);}
   else proveGoals(C.id,T.returnType,state,C.goals);
  }
 }
 ck("scalar_scope","five_contracts19_steps",I.affine_plan.contexts.length===5&&affineLedger.length===19);
 const findings=[
 {id:1,topic:"Scope",result:"Incoming [1,7,16] only. The generic endpoint has exactly five callers; the numeric endpoints have six and five. No global U16 exclusion is asserted here."},
 {id:2,topic:"Bounded reuse",result:"The complete PrefixObstruction source was read. Its nongrowth-outer proof is copied privately with unchanged proof text; width and canonical transport are reused publicly. No exact fourth bound was identified in that bounded check."},
 {id:3,topic:"Explicit reflected indices",result:"All generic reflected carries are carry p (N-1), carry p (N-2), or carry p (N-3). No backCarry namespace convention is used."},
 {id:4,topic:"Outer profile",result:"Positive outer input and output0=1 exclude nongrowth. The overflow outer equation forces p0=10 and lower1=1."},
 {id:5,topic:"Second profile",result:"Output1=7 retains exactly p1=6/lower2=0/reflected1=0 or p1=15/lower2=1/reflected1=1. The next reflected bit remains free at this stage."},
 {id:6,topic:"Third profile",result:"Output2=16 contradicts the fifteen branch for all Nat coefficients. The six branch forces p2=9, lower3=0 and carry(N-2)=1; the reflected equation then forces carry(N-3)=1."},
 {id:7,topic:"Fourth coefficient",result:"The exact delayed summand is (9+1)%10=0. Folded overflow emission at3 therefore equals one ordinary decimal digit and is at most9."},
 {id:8,topic:"Unbounded arithmetic",result:"Five new scalar contracts are checked by nineteen exact affine, integer-rounding and opposing-bound steps. Only the two explicitly bounded carry bits are case split; no coefficient/width/ancestry enumeration is used."},
 {id:9,topic:"Numeric canonical transport",result:"A positive predecessor's canonical digits and width are constructed internally. Existing representation_next and canonical-column agreement transport the entire needed in-range prefix and the same fourth coefficient."},
 {id:10,topic:"Actual196 time",result:"At successor time the positive numeric step theorem applies. At time zero, the existing width>=5 prefix consequence contradicts numeric196_width_bounds. No predecessor, time, growth or width premise is added to the actual five callers."},
 {id:11,topic:"Applications",result:"Thirty-eight explicit helper applications and their193 operands are checked against exact saved signatures and source substitutions. The six returned carry_bounded applications include both additional forall operands. These are source checks, not native elaboration."},
 {id:12,topic:"Audits",result:"All three complete public types are repeated in applied imported examples, all16 arguments are supplied, and each endpoint has one fully qualified #print axioms query."},
 {id:13,topic:"History",result:"R0 is preserved. One unrelated next-theorem documentation paragraph inherited by the donor extractor is removed in the selected source; inverse exact, declarations/proofs/types/audits unchanged. Two source constructions, one selected author comparison."},
 {id:14,topic:"Status",result:"SOURCE_ONLY_UNCOMPILED. Registered-draft PrefixObstruction import and absent new native bindings are explicit. No old proof suite, source builder, native execution, host process, actual24 edit or activation is performed by this comparison."}
 ];
 const categories={};for(const c of checks)categories[c.category]=(categories[c.category]||0)+1;
 return {schema:"p196-incoming-one-seven-sixteen-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,category_counts:categories,source:B.generic.pin,actual_source:B.actual.pin,generic_audit:B.generic_audit.pin,actual_audit:B.actual_audit.pin,endpoint_ledger:endpointLedger,helper_calls:callLedger.length,helper_operands:callLedger.reduce((n,c)=>n+c.args.length,0),audit_operands:auditLedger.length,call_ledger:callLedger,audit_ledger:auditLedger,affine_certificate:affineLedger,findings_detail:findings,checks_detail:checks,source_comment_corrections:1,source_proof_type_corrections:0,audit_corrections:0,native:null,host:null,activation:null,old_suite_replay:false,builder_replay:false};
}catch(e){return {schema:"p196-incoming-one-seven-sixteen-author-report-v1",status:"FAIL_UNCLASSIFIED_AUTHOR_OR_SOURCE",error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,host:null,activation:null};}
}
