function reviewEarlier34(I) {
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
try{
 for(const[k,b]of Object.entries(I.bodies))ck("custody","pin."+k,eq(H.textPin(b.raw),b.pin),b.pin);
 const B=I.bodies,S=B.source.raw,A=B.audit.raw,M=JSON.parse(B.metadata.raw);
 const T=U.signature(S,I.endpoint),P=U.signature(B.parent.raw,I.parent_endpoint),Q=U.signature(B.supplier.raw,I.supplier_endpoint),AT=U.signature(A,"audit_"+I.endpoint);
 const bt=binders(T),bp=binders(P),bq=binders(Q),env=Object.fromEntries(bt.map(x=>[x.name,x.type]));
 const fqn=I.module+"."+I.endpoint,pfqn=I.parent_module+"."+I.parent_endpoint,qfqn=I.supplier_module+"."+I.supplier_endpoint;
 const proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n"),ap=U.decl(A,"audit_"+I.endpoint).split(":= by\n").slice(1).join(":= by\n");
 const tf=split(T.returnType,"∧"),pf=split(P.returnType,"∧"),condition=split(tf[1],"→");
 ck("interface","full34",T.names.length===34&&eq(T.names,[...P.names,...I.extra_names]));
 ck("interface","old31_groups_literal",eq(T.groups.slice(0,-3),P.groups));
 ck("interface","three_new_groups",sameType(env.hNextMiddleMaps,"nextColumns j (N+1) (i+1)=c (i+1) ∧ nextColumns c (N+1) (i+1)=b (i+1)")&&sameType(env.hLaterRoom,"i+2<N")&&sameType(env.hLaterMaps,"nextColumns m N (i+2)=k (i+2) ∧ nextColumns k (N+1) (i+2)=j (i+2)"));
 ck("interface","whole31_first",tf.length===2&&peel(tf[0])===P.returnType);
 ck("interface","zero_only_conclusion_guard",condition.length===2&&sameType(condition[0],I.conditional_guard)&&!T.names.includes("hZero"));
 ck("interface","metadata_full_type",T.source_type===M.complete_type&&M.full_arity===34&&eq(M.arguments,T.names));
 ck("interface","audit_full_groups_return",eq(T.groups,AT.groups)&&T.returnType===AT.returnType&&AT.names.length===34);
 ck("scope","imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),[I.parent_module,I.supplier_module]));
 ck("scope","audit_import",A.startsWith("import "+I.module+"\n"));
 ck("scope","namespaces",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n")&&A.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
 ck("scope","one_public_no_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&!/^private theorem /m.test(S));
 ck("scope","no_placeholders",!/\b(sorry|admit|native_decide)\b/.test(strippedCode(S))&&!/^\s*axiom\b/m.test(strippedCode(S)));
 const parentArgs=operands(proof,"_root_."+pfqn,31).args,callLedger=[];
 ck("calls","parent31_args",eq(parentArgs,P.names));
 const parentTyped=[];
 for(let n=0;n<bp.length;n++){const type=refType(parentArgs[n],env);ck("calls","parent31.type."+n,sameType(type,bp[n].type),{formal:bp[n].name,actual:parentArgs[n],type});parentTyped.push({formal:bp[n].name,actual:parentArgs[n],type});}
 callLedger.push({callee:pfqn,args:parentTyped,result:P.returnType});
 ck("proof","literal_parent_constructor",proof.includes("refine ⟨hParent,?_⟩\n  intro hZero\n  have hCore := hParent.2\n"));
 env.hParent=P.returnType;env.hCore=pf[1];env.hZero=condition[0];
 for(const m of proof.matchAll(/\bhave ([A-Za-z][A-Za-z0-9_]*)\s*:(?!=)\s*([\s\S]*?)\s*:=/g))env[m[1]]=m[2].trim();
 ck("proof","phase_type",sameType(env.hPhase,I.phase));
 ck("proof","same_eleven_rows_case_split",proof.includes("rcases hParent.1.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> omega"));
 ck("proof","index_identity",sameType(env.hIndex,"(i+1)-1=i")&&proof.includes("have hIndex : (i+1)-1=i := by omega"));
 const prevType=pairType(I.previous_projections.map(x=>refType(x,env)));
 ck("projections","previous_pair",sameType(prevType,indexRewrite(env.hPreviousNext)),{members:I.previous_projections.map(x=>({term:x,type:refType(x,env)})),target:env.hPreviousNext});
 ck("proof","previous_pair_source",proof.includes("rw [hIndex]\n    exact ⟨"+I.previous_projections.join(",")+"⟩"));
 const lowType=pairType(I.low_projections.map(x=>refType(x,env)));
 ck("projections","four_lower_inlets",sameType(lowType,env.hLowNext),{members:I.low_projections.map(x=>({term:x,type:refType(x,env)})),target:env.hLowNext});
 ck("proof","four_lower_source",compact(proof).includes("⟨"+I.low_projections.join(",")+"⟩"));
 ck("proof","later_same_maps_assoc",sameAssocType(env.hLaterSame,env.hLaterMaps)&&proof.includes("simpa only [Nat.add_assoc] using hLaterMaps"));
 const qargs=operands(proof,"_root_."+qfqn,21).args,sub={},qt=[];
 ck("calls","supplier21_args",eq(qargs,I.supplier_arguments)&&bq.length===21);
 for(let n=0;n<bq.length;n++){
  const actual=qargs[n],expected=subst(bq[n].type,sub);let type;
  if(actual==="⟨by omega,hNextRoom⟩")type="0<(i+1) ∧ (i+1)<N";
  else if(actual==="(by omega)")type="(i+1)+1<N";
  else if(actual.startsWith("⟨"))type=pairType(split(actual.slice(1,-1),",").map(x=>refType(x,env)));
  else type=refType(actual,env);
  ck("calls","supplier21.type."+n,sameType(type,expected),{formal:bq[n].name,actual,type,expected});qt.push({formal:bq[n].name,actual,type,expected});sub[bq[n].name]=actual;
 }
 const qResult=subst(Q.returnType,sub);callLedger.push({callee:qfqn,args:qt,result:qResult});
 ck("proof","later_room_exact",sameAssocType("(i+1)+1<N",env.hLaterRoom));
 ck("proof","positive_successor_and_old_next_room",env.i==="Nat"&&sameType(env.hNextRoom,"i+1<N"));
 ck("proof","full_shifted21_result",sameAssocType(qResult,condition[1]));
 ck("proof","literal_final_assoc_only",proof.trimEnd().endsWith("simpa only [Nat.add_assoc] using hNext"));

 const old29=split(pf[0],"∧"),rows=split(old29[1],"∨"),coreFacts=facts(pf[1]),phaseEvidence=[];
 ck("phase","whole_old29_two_fields",old29.length===2);
 ck("phase","eleven_exact_parent_rows",rows.length===11);
 ck("phase","core_M18",coreFacts.some(x=>sameType(x,"m i=18")));
 const phases=split(I.phase,"∨"),firstPhase=facts(phases[0]);
 ck("phase","required_alternative",phases.length===2&&firstPhase.length===3&&sameType(phases[1],"backCarry j (N+1) (i+1)=0"));
 for(let n=0;n<rows.length;n++){
  const fs=facts(rows[n]),has=t=>fs.some(x=>sameType(x,t)),reason=I.phase_cases[n],evidence=[];
  if(reason==="M9_conflicts_M18"){
   ck("phase","row."+n+".M9",has("m i=9"));
   ck("phase","row."+n+".conflict",coreFacts.some(x=>sameType(x,"m i=18"))&&9!==18);
   evidence.push("m i=9","m i=18");
  }else if(reason==="Kback1_conflicts_zero"){
   ck("phase","row."+n+".Kback1",has("backCarry k (N+1) (i+1)=1"));
   ck("phase","row."+n+".conflict",sameType(env.hZero,"backCarry k (N+1) (i+1)=0")&&1!==0);
   evidence.push("backCarry k (N+1) (i+1)=1",env.hZero);
  }else if(reason==="phase110"){
   for(let p=0;p<firstPhase.length;p++){ck("phase","row."+n+".phase."+p,has(firstPhase[p]),firstPhase[p]);evidence.push(firstPhase[p]);}
   ck("phase","row."+n+".zeroK",has(env.hZero));
  }else if(reason==="phaseJ0"){
   ck("phase","row."+n+".phaseJ0",has(phases[1]),phases[1]);
   ck("phase","row."+n+".zeroK",has(env.hZero));evidence.push(phases[1]);
  }else throw Error("unknown phase reason");
  phaseEvidence.push({row:n,reason,exact_row:rows[n],inlets:evidence});
 }
 ck("phase","only_two_compatible_zeroK_rows",I.phase_cases.filter(x=>x.startsWith("phase")).length===2&&I.phase_cases[7]==="phase110"&&I.phase_cases[8]==="phaseJ0");
 ck("phase","no_new_phase_caller",!T.names.includes("hPhase")&&proof.indexOf("intro hZero")<proof.indexOf("have hPhase"));
 ck("proof","exact_public_call_set",eq(Array.from(proof.matchAll(/_root_\.(P196\.[A-Za-z0-9_.]+)/g),m=>m[1]),[pfqn,qfqn]));
 const ac=operands(ap,"exact "+fqn,34),auditLedger=[];
 ck("audit","all34_applied",eq(ac.args,T.names)&&ap.slice(ac.end).trim()==="");
 for(let n=0;n<bt.length;n++){const actual=ac.args[n],type=refType(actual,env);ck("audit","type."+n,sameType(type,bt[n].type)&&actual===bt[n].name,{formal:bt[n].name,actual,type});auditLedger.push({formal:bt[n].name,actual,type});}
 for(const [key,raw]of [["source",S],["audit",A]]){
  ck("audit",key+".one_fully_qualified_query",eq(Array.from(raw.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
  ck("scope",key+".autoImplicit_false",raw.includes("set_option autoImplicit false\n"));
  ck("scope",key+".async_false",raw.includes("set_option Elab.async false\n"));
 }
 const out=facts(condition[1]),mCases=split(out[6],"∨"),jCases=split(out[7],"∨");
 ck("freedom","eight_complete_following_fields",out.length===8);
 ck("freedom","both_M_preimages",mCases.length===2&&facts(mCases[0]).some(x=>sameType(x,"m (i+1)=0"))&&facts(mCases[1]).some(x=>sameType(x,"m (i+1)=9")));
 ck("freedom","Mzero_later_back_unfixed",!facts(mCases[0]).some(x=>/backCarrymN\(i\+2\)=/.test(compact(x))));
 ck("freedom","Mnine_later_back_one",facts(mCases[1]).some(x=>sameType(x,"backCarry m N (i+2)=1")));
 ck("freedom","correlated_JC18_9",jCases.length===2&&facts(jCases[0]).some(x=>sameType(x,"c (i+1)=18"))&&facts(jCases[1]).some(x=>sameType(x,"c (i+1)=9")));
 ck("freedom","whole_parent_still_literal",peel(tf[0])===P.returnType&&proof.includes("refine ⟨hParent,?_⟩"));
 const pp=JSON.parse(B.parent_peer.raw),qp=JSON.parse(B.supplier_peer.raw),scope=JSON.parse(B.scope.raw),author=JSON.parse(B.author_report.raw),repro=JSON.parse(B.reproduction.raw);
 ck("reuse","parent303_16",pp.checks===303&&pp.findings===16&&eq(pp.source,B.parent.pin)&&eq(pp.audit,B.parent_audit.pin));
 ck("reuse","supplier341_18",qp.checks===341&&qp.findings===18&&eq(qp.source,B.supplier.pin)&&eq(qp.audit,B.supplier_audit.pin));
 ck("reuse","scope_exact_receipts",eq(scope.reused.parent31.reproduction,B.parent_peer.pin)&&eq(scope.reused.supplier21.reproduction,B.supplier_peer.pin));
 ck("reuse","transitive17_authorship_disclosed",I.reviewer===388&&I.target_author===370&&I.authorship_disclosure.includes("authored transitive17")&&I.authorship_disclosure.includes("reviewed387354/16"));
 ck("reuse","author29_10_preserved",author.checks.length===29&&author.findings.length===10&&author.checks.every(x=>x.pass===true)&&repro.full_arity===34);
 ck("reuse","historical_authorpending_label_literal",M.status==="SOURCE_ONLY_UNCOMPILED_AUTHOR_PENDING"&&repro.source_builds===1&&repro.author_comparisons===1);
 ck("scope","no_old_or_scalar_replay",I.old_suite_replay===false&&I.new_scalar_solver===false&&I.actual24_changes===false);
 ck("scope","uncompiled_no_controller",I.source_status==="SOURCE_ONLY_UNCOMPILED"&&I.native===null&&I.host===null&&I.activation===null&&scope.controller===null);
 const findings=[
  {id:1,topic:"Ownership",result:"This is an independent review of Root370's full34 composition. Reviewer388 authored transitive17; its separate387354/16 receipt is already bound in the reused direct-supplier review."},
  {id:2,topic:"Frozen source",result:"The exact first source and audit are unchanged. All complete input bodies are hash-pinned; no candidate correction was requested."},
  {id:3,topic:"Domain",result:"The original31 binder groups are literal. The three added generic inputs are the next J/C and C/B maps, strict i+2<N room, and later M/K and K/J maps."},
  {id:4,topic:"Conditional boundary",result:"Following reflected K=0 is a conclusion-side implication, not an added caller premise or unconditional branch exclusion."},
  {id:5,topic:"Whole parent",result:"The entire31 result remains the first literal conjunct, including all forward and older correlated rows."},
  {id:6,topic:"Parent call",result:"All31 arguments and their types are checked against the exact retained supplier declaration."},
  {id:7,topic:"Phase derivation",result:"The eleven-row disjunction is reused logically. Four rows contradict the retained M18 equality and five contradict the local Kback0 assumption."},
  {id:8,topic:"Two compatible rows",result:"The remaining parent rows supply J/C/B reflected110 or J reflected0 directly. No separate phase premise or finite state search is added."},
  {id:9,topic:"Exact projections",result:"Previous M18/current reflectedM1 and all four lower1100 fields are derived from exact conjunction projections of the same hParent.2."},
  {id:10,topic:"Shifted domain",result:"The exact21 supplier uses the same M/K/J/C/B functions and N/N+1 widths at i+1. All21 actual operands and their types are checked."},
  {id:11,topic:"Time and room",result:"Nat (i+1)-1=i transports the previous fields. Positivity of i+1 is automatic; both strict upper bounds come from explicit generic room inputs."},
  {id:12,topic:"Maps and clocks",result:"Grouped current and later maps, M growth and K/J/C nongrowth are supplied by the exact retained fields. Nat.add_assoc is the only final index normalization."},
  {id:13,topic:"Complete result",result:"The full shifted21 conclusion is returned unchanged: K/J9, all four subsequent lower/reflected equalities, both M preimages, and the correlated C18/9 alternatives."},
  {id:14,topic:"Free carry",result:"In the M0 branch the later M reflected carry remains unrestricted by this result. The M9 branch retains its derived later reflected carry1. No realization is asserted."},
  {id:15,topic:"Audit",result:"The named full34 audit has identical binder groups and return type, applies all34 arguments, and includes the fully qualified axiom query."},
  {id:16,topic:"Reuse and status",result:"Parent303/16, supplier341/18 and transitive17 peer354/16 are reused without replay. No arithmetic solver, census, author builder, native/Lean execution, actual24 edit, or global conclusion is part of this comparison."}
 ];
 const counts={};for(const c of checks)counts[c.category]=(counts[c.category]||0)+1;
 return {schema:"p196-independent-earlier34-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:I.reviewer,target_author:I.target_author,source:B.source.pin,audit:B.audit.pin,checks:checks.length,findings:findings.length,category_counts:counts,public_arguments:34,external_supplier_calls:2,external_supplier_arguments:52,audit_arguments:34,complete_type:T.source_type,call_ledger:callLedger,audit_ledger:auditLedger,phase_evidence:phaseEvidence,findings_detail:findings,checks_detail:checks,reuse:scope.reused,authorship_disclosure:I.authorship_disclosure,source_corrections:0,audit_corrections:0,native:null,host:null,activation:null,controller:null,old_suite_replay:false,new_scalar_solver:false,actual24_changes:false};
}catch(e){return {schema:"p196-independent-earlier34-report-v1",status:"FAIL_REVIEWER_OR_CANDIDATE_UNCLASSIFIED",reviewer:I.reviewer,target_author:I.target_author,error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,activation:null};}
}
