function reviewEarlier31(I) {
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
try{
 for(const [key,b]of Object.entries(I.bodies))ck("custody","pin."+key,eq(H.textPin(b.raw),b.pin),b.pin);
 const B=I.bodies,S=B.target.raw,A=B.audit.raw,M=JSON.parse(B.target_metadata.raw),scope=JSON.parse(B.scope.raw);
 const T=U.signature(S,I.endpoint),P=U.signature(B.parent.raw,I.parent_endpoint),Z=U.signature(B.obstruction.raw,I.obstruction_endpoint),AT=U.signature(A,"audit_"+I.endpoint);
 const bt=binders(T),bp=binders(P),bz=binders(Z),ba=binders(AT),env=Object.fromEntries(bt.map(x=>[x.name,x.type]));
 const fq=I.module+"."+I.endpoint,pfq=I.parent_module+"."+I.parent_endpoint,zfq=I.obstruction_module+"."+I.obstruction_endpoint;
 const proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n");
 const af=U.decl(A,"audit_"+I.endpoint).split(":= by\n").slice(1).join(":= by\n");
 const fields=split(T.returnType,"∧"),parentFields=split(P.returnType,"∧");
 ck("interface","public31",T.names.length===31&&eq(T.names,I.expected_arguments),T.names);
 ck("interface","parent29",P.names.length===29);
 ck("interface","obstruction17",Z.names.length===17&&canon(Z.returnType)==="False");
 ck("interface","old29_groups_literal",eq(T.groups.slice(0,-2),P.groups));
 ck("interface","old29_names_literal",eq(T.names.slice(0,-2),P.names));
 ck("interface","new_room",canon(env.hNextRoom)==="i+1<N");
 ck("interface","new_maps",canon(env.hNextMaps)==="nextColumnsmN(i+1)=k(i+1)∧nextColumnsk(N+1)(i+1)=j(i+1)");
 ck("interface","whole_parent_first",fields.length===2&&peel(fields[0])===P.returnType);
 ck("interface","new_conjunct_exact",canon(fields[1])===canon(I.expected_new_conjunct));
 ck("interface","complete_metadata_type",T.source_type===M.complete_type&&eq(M.arguments,T.names)&&M.full_arity===31);
 ck("interface","complete_audit_type",T.source_type===AT.source_type&&eq(AT.names,T.names));
 ck("interface","metadata_target_pins",eq(M.source,B.target.pin)&&eq(M.audit,B.audit.pin));
 ck("interface","metadata_parent_pins",eq(M.parent,B.parent.pin)&&eq(M.obstruction,B.obstruction.pin));
 ck("scope","original_room_retained",canon(env.hRoom)==="0<i∧i<N");
 ck("scope","explicit_whole_parent_constructor",proof.includes("refine ⟨hParent,?_⟩"));
 ck("scope","exact_imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),[I.parent_module,I.obstruction_module]));
 ck("scope","audit_exact_import",eq(Array.from(A.matchAll(/^import (.+)$/gm),m=>m[1]),[I.module]));
 ck("scope","namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
 ck("scope","explicit_open_namespaces",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n")&&A.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
 ck("scope","one_public_no_new_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&!/^private theorem /m.test(S));
 ck("scope","no_extra_axiom_or_placeholder",!/^\s*(axiom|sorry|admit)\b/m.test(strippedCode(S))&&!/\b(sorry|admit|native_decide)\b/.test(strippedCode(S)));
 ck("scope","native_unbound",M.native===null&&I.operations.native===null&&I.operations.activation===null);
 const pc=operands(proof,"_root_."+pfq,29);
 ck("call","parent29_count_and_result",pc.args.length===29&&proof.slice(pc.end).trimStart().startsWith("refine ⟨hParent,?_⟩"));
 const parentCall=[];
 for(let n=0;n<bp.length;n++){const expected=bp[n],actual=pc.args[n],type=refType(actual,env);ck("call","parent29.operand."+n,actual===P.names[n],{formal:expected.name,actual});ck("call","parent29.type."+n,canon(type)===canon(expected.type),{actual,type,expected:expected.type});parentCall.push({formal:expected.name,actual,type});}
 const lo=proof.indexOf("  have hNoNine "),hi=proof.indexOf("  rcases hParent.2");
 ck("proof","local_boundary",lo>=0&&hi>lo);
 const local=proof.slice(lo,hi),ls=U.signature(local.replace(/^  have /,"theorem "),"hNoNine"),lb=binders(ls);
 ck("proof","six_exact_local_premises",eq(lb,I.local_premises)&&canon(ls.returnType)==="False",lb);
 for(const x of lb)env[x.name]=x.type;
 ck("proof","index_identity_exact",local.includes("have hIndex : (i+1)-1=i := by omega"));
 const sc=operands(local,"_root_."+zfq,17);
 ck("call","shifted17_operands",eq(sc.args,I.shifted_call_arguments),sc.args);
 const typedManual={
  "⟨by omega,hNextRoom⟩":"0<(i+1) ∧ (i+1)<N",
  "(by simpa only [hIndex] using hM)":"m ((i+1)-1)=9",
  "⟨hML,hKL⟩":"carry m (i+1)=1 ∧ carry k (i+1)=0",
  "(by simpa only [hIndex] using hMB)":"backCarry m N ((i+1)-1)=0",
  "⟨hKB,hJB⟩":"backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0"
 };
 ck("proof","shifted_room_upper_uses_new_room",canon(split(typedManual["⟨by omega,hNextRoom⟩"],"∧")[1])===canon("(i+1)<N")&&canon(env.hNextRoom)==="i+1<N");
 ck("proof","shifted_room_lower_nat_successor",env.i==="Nat"&&canon(split(typedManual["⟨by omega,hNextRoom⟩"],"∧")[0])==="0<i+1","Nat i+1 is positive; no lower room assumption is introduced.");
 ck("proof","previous_M_index_rewrite",canon(indexRewrite(typedManual["(by simpa only [hIndex] using hM)"]))===canon(env.hM));
 ck("proof","previous_back_index_rewrite",canon(indexRewrite(typedManual["(by simpa only [hIndex] using hMB)"]))===canon(env.hMB));
 ck("proof","low_tuple_from_exact_local_hypotheses",canon(typedManual["⟨hML,hKL⟩"])===canon(env.hML+" ∧ "+env.hKL));
 ck("proof","back_tuple_from_exact_local_hypotheses",canon(typedManual["⟨hKB,hJB⟩"])===canon(env.hKB+" ∧ "+env.hJB));
 const shiftedCall=[],sub={};
 for(let n=0;n<bz.length;n++){const formal=bz[n],actual=sc.args[n],expected=subst(formal.type,sub),type=typedManual[actual]||refType(actual,env);ck("call","shifted17.type."+n,canon(type)===canon(expected),{formal:formal.name,actual,type,expected});shiftedCall.push({formal:formal.name,actual,type,expected});sub[formal.name]=actual;}
 ck("call","no_extra_shifted_operands",local.slice(sc.end).trim()==="");

 ck("proof","parent_result_two_fields",parentFields.length===2);
 const rows=split(parentFields[1],"∨");
 ck("profiles","eleven_parent_branches",rows.length===11);
 ck("proof","same_order_case_split",proof.includes("rcases hParent.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10"));
 const branches=proof.slice(hi).split(/\n  · /).slice(1);
 ck("proof","eleven_proof_branches",branches.length===11);
 const rowEvidence=[];
 for(let n=0;n<4;n++){
  const rowFacts=facts(rows[n]),set=new Set(rowFacts.map(canon)),bc=operands(branches[n],"exact hNoNine",6);
  ck("proof","removed."+n+".exfalso",branches[n].trimStart().startsWith("exfalso\n"));
  ck("proof","removed."+n+".six_local_calls",eq(bc.args,Array(6).fill("(by omega)"))&&branches[n].slice(bc.end).trim()==="");
  const witnesses=[];
  for(const p of I.local_premises){ck("profiles","removed."+n+"."+p.name,set.has(canon(p.type)),{required:p.type,row_fact:rowFacts.find(x=>canon(x)===canon(p.type))});witnesses.push({name:p.name,proposition:p.type});}
  rowEvidence.push({row:n,status:"excluded",exact_parent_row:rows[n],six_local_premises:witnesses});
 }
 const appended=facts(fields[1]),common=appended.slice(0,-1),values=split(appended.at(-1),"∨");
 ck("profiles","nine_common_fields",common.length===9);
 ck("profiles","six_output_alternatives",eq(values.map(x=>{const m=/^f\s+i\s*=\s*(\d+)$/.exec(peel(x));if(!m)throw Error("bad F alternative");return Number(m[1]);}),I.output_values));
 const retainedValues=[];
 for(let n=4;n<11;n++){
  const fs=facts(rows[n]),set=new Set(fs.map(canon));
  ck("proof","retained."+n+".omega_only",branches[n].trim()==="omega");
  for(let j=0;j<common.length;j++)ck("profiles","retained."+n+".common."+j,set.has(canon(common[j])),{conclusion:common[j],row_fact:fs.find(x=>canon(x)===canon(common[j]))});
  const fFact=fs.find(x=>/^fi=\d+$/.test(canon(x)));if(!fFact)throw Error("Missing exact F field");const value=Number(canon(fFact).slice(3));
  ck("profiles","retained."+n+".F_disjunction",I.output_values.includes(value),{fact:fFact,value});
  ck("profiles","retained."+n+".F_parent_order",value===I.retained_F_in_parent_order[n-4]);
  ck("freedom","retained."+n+".following_M_back_not_fixed",!fs.some(x=>/^backCarrymN\(i\+1\)=/.test(canon(x))),"No equality for following M reflected carry occurs in this retained row; this is not a realization claim.");
  retainedValues.push(value);rowEvidence.push({row:n,status:"retained",exact_parent_row:rows[n],common_fields:common,F:value});
 }
 ck("profiles","retained_union_exact",eq([...new Set(retainedValues)].sort((a,b)=>a-b),I.output_values));
 ck("profiles","whole_thirteen_forward_rows_retained",split(facts(parentFields[0]).at(-1),"∨").length===13&&peel(fields[0])===P.returnType);
 ck("scope","all_parent_correlations_preserved",proof.includes("refine ⟨hParent,?_⟩")&&peel(fields[0])===P.returnType);
 const ac=operands(af,"exact "+fq,31),auditCall=[];
 ck("audit","whole_applied31",eq(ac.args,T.names)&&af.slice(ac.end).trim()==="");
 for(let n=0;n<ba.length;n++){const actual=ac.args[n],type=refType(actual,env);ck("audit","operand."+n,actual===ba[n].name&&canon(type)===canon(ba[n].type),{formal:ba[n].name,actual,type});auditCall.push({formal:ba[n].name,actual,type});}
 for(const [key,raw]of [["source",S],["audit",A]]){
  ck("audit",key+".exact_fully_qualified_query",eq(Array.from(raw.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fq]));
  ck("audit",key+".autoImplicit_false",raw.includes("set_option autoImplicit false\n"));
  ck("audit",key+".async_false",raw.includes("set_option Elab.async false\n"));
 }
 ck("proof","exact_public_call_set",eq(Array.from(proof.matchAll(/_root_\.(P196\.[A-Za-z0-9_.]+)/g),m=>m[1]),[pfq,zfq]));
 ck("proof","only_one_local_index_identity",Array.from(proof.matchAll(/have hIndex :/g)).length===1);
 ck("scope","own_prerequisite_authorship_disclosed",I.reviewer===388&&I.target_author===370&&I.reused_authority.obstruction17.author===388&&scope.authorship_disclosure.includes("authored prerequisite17"));
 const pp=JSON.parse(B.parent_peer.raw),zp=JSON.parse(B.obstruction_peer.raw),za=JSON.parse(B.obstruction_report.raw),zr=JSON.parse(B.obstruction_author.raw);
 ck("reuse","parent668_receipt",pp.checks===668&&pp.findings===16&&eq(pp.source,B.parent.pin)&&eq(pp.audit,B.parent_audit.pin));
 ck("reuse","separate_obstruction354_receipt",zp.checks===354&&zp.findings===16&&eq(zp.source,B.obstruction.pin)&&eq(zp.audit,B.obstruction_audit.pin));
 ck("reuse","own161_author_retained",za.checks===161&&za.findings===12&&zr.author.checks===161&&zr.author.failed_attempts===3);
 ck("reuse","historical_pending_labels_literal",M.dependency_status.obstruction17.independent==="387 ACTIVE"&&scope.reused.obstruction17.independent==="387 ACTIVE; no receipt bound at this intake");
 ck("reuse","late_peer_bound_without_replay",I.reused_authority.obstruction17.reproduction===B.obstruction_peer.pin.git_blob&&I.reused_authority.obstruction17.rerun===false&&I.reused_authority.parent29.rerun===false);
 ck("scope","no_actual_or_scalar_invention",I.operations.new_scalar_solver===false&&I.operations.author_builder_replay===false&&I.operations.old_proof_replay===false&&I.operations.host===null);
 const findings=[
  {id:1,topic:"Review ownership",result:"Independent only for Root370's full31 composition. Reviewer388 authored prerequisite17; independent387's unchanged354/16 receipt is separately reused."},
  {id:2,topic:"Exact source",result:"Selected source and audit pins match the frozen input; no candidate source or audit correction."},
  {id:3,topic:"Public domain",result:"The exact original29 binders are preserved. Only i+1<N and the two SAME following-column maps are added; no actual24 room fact is silently assumed."},
  {id:4,topic:"Whole parent",result:"The full parent29 result, including its whole forward13 result and eleven correlated older rows, is the first literal conjunct."},
  {id:5,topic:"Parent application",result:"All29 operands and their types match the retained parent declaration."},
  {id:6,topic:"Shifted obstruction",result:"All17 obstruction operands use the same M,K,J functions and N/N+1 widths at i+1. Growth and K nongrowth are projections of the original clock fields."},
  {id:7,topic:"Index and room",result:"Nat (i+1)-1=i transports only the previous M coefficient and previous M reflected carry. Positivity of i+1 is automatic; the strict upper room is explicit hNextRoom."},
  {id:8,topic:"Four exclusions",result:"Each of the first four parent rows contains all six local contradiction premises as exact conjuncts; all24 local argument obligations are covered."},
  {id:9,topic:"Seven retained rows",result:"Each remaining row gives the nine appended common equalities directly, with previousF14, currentM18/K11 and lowerK/J/C/B after1001."},
  {id:10,topic:"Output values",result:"The retained F values in parent order are9,9,7,3,0,8,12, giving exactly the advertised union0,3,7,8,9,12."},
  {id:11,topic:"Correlations",result:"The two F9 alternatives retain their distinct A/E/D and F reflected-carry correlations through the unchanged parent conjunct."},
  {id:12,topic:"Free carries",result:"Following M reflected carry is not fixed by an equality in any of the seven retained rows; no realizability claim is made."},
  {id:13,topic:"Imported audit",result:"The full31 audit has the exact complete public type, applies every31 operand, and uses the fully qualified axiom query."},
  {id:14,topic:"Historical qualifications",result:"Frozen author metadata and initial scope retain their pending17 labels. The later354/16 peer receipt is additive; the old668/16 and161/12 work is not executed again."},
  {id:15,topic:"New work boundary",result:"This comparison checks only new interfaces, the following-index proof and logical projections from already proved parent rows. No new scalar solver, table search, census, author builder, or native execution."},
  {id:16,topic:"Status",result:"SOURCE_ONLY_UNCOMPILED. Static proof review is not Lean elaboration or kernel admission; no global P196 closure or actual occurrence follows."}
 ];
 const byCategory={};for(const c of checks)byCategory[c.category]=(byCategory[c.category]||0)+1;
 return {schema:"p196-independent-earlier31-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:I.reviewer,target_author:I.target_author,source:B.target.pin,audit:B.audit.pin,checks:checks.length,findings:findings.length,category_counts:byCategory,public_arguments:31,external_supplier_calls:2,external_supplier_arguments:46,local_obstruction_calls:4,local_obstruction_arguments:24,audit_arguments:31,removed_parent_rows:4,retained_parent_rows:7,complete_type:T.source_type,call_ledger:{parent29:parentCall,following17:shiftedCall,audit31:auditCall},row_evidence:rowEvidence,findings_detail:findings,checks_detail:checks,reuse:I.reused_authority,limitations:I.limitations,source_corrections:0,audit_corrections:0,native:null,host:null,activation:null,controller:null,old_proof_replay:false,new_scalar_solver:false};
}catch(e){return {schema:"p196-independent-earlier31-report-v1",status:"FAIL_REVIEWER_OR_CANDIDATE_UNCLASSIFIED",reviewer:I.reviewer,target_author:I.target_author,error:String(e&&e.message||e),checks:checks.length,checks_detail:checks,native:null,activation:null};}
}
