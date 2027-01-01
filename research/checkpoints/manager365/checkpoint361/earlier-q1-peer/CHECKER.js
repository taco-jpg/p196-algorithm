return function(B,M){
"use strict";
const S=p=>{if(typeof B[p]!=="string")throw Error("Missing exact body "+p);return B[p];},J=p=>JSON.parse(S(p));
const H=Function(S("58836c0d968a29d2422532fc3d87d75da94588c2"))(),Z=J("1ec2fae739b73decb109f9881a90dce657ecb645");
const R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(S("ee957a31dab15c6531688033c4309525b19ccf26"))();
const checks=[],short=x=>{const s=JSON.stringify(x);return s&&s.length>400?{serialized_identity:H.ident(s)}:x;};
const eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:short(a),expected:short(b)})});},ok=(id,p)=>checks.push({id,pass:!!p});
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let depth=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")depth++;if(s[n]===")")depth--;if(!depth&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function ordered(id,s,tokens){let last=-1;tokens.forEach((t,n)=>{const at=s.indexOf(t,last+1);ok(id+"."+n,at>last);last=at;});}
const contains=(id,s,t)=>ok(id,norm(s).includes(norm(t)));


for(const r of M.inputs)eq("input."+r.identity.git_blob,H.ident(S(r.identity.git_blob)),r.identity);
eq("inputs.unique",new Set(M.inputs.map(r=>r.identity.git_blob)).size,M.inputs.length);
function firstConj(s){s=outer(s);let a=0,b=0,c=0;for(let i=0;i<s.length;i++){const x=s[i];if(x==="(")a++;if(x===")")a--;if(x==="[")b++;if(x==="]")b--;if(x==="{")c++;if(x==="}")c--;if(x==="∧"&&!a&&!b&&!c)return outer(s.slice(0,i));}throw Error("Missing top-level conjunction");}
function counts(bs){const ps=bs.map(b=>norm(b.proof)),t=ps.filter(x=>x==="exact rfl"||x==="exact Iff.rfl").length,r=ps.filter(x=>x.startsWith("funext")&&/\bcases\b[\s\S]*rfl/.test(x)).length,c=ps.filter(x=>x.startsWith("constructor ")).length;return[bs.length,bs.reduce((n,b)=>n+b.args.length,0),t+r+c,t,r,c];}
function audit(d,b,label){ok(label+".present",!!b);if(!b)return;eq(label+".args",b.args,d.args);eq(label+".binders",norm(b.binders),norm(d.binders));ok(label+".namespace",b.opens.includes(d.namespace));if(d.qualified==="DecimalDigits.carry"){eq(label+".body",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(label+".proof",norm(b.proof),"funext n cases n <;> rfl");}else if(d.kind==="theorem"){eq(label+".type",outer(b.type),outer(d.type));eq(label+".application",norm(b.proof).replace(/^exact @/,"exact "),norm("exact "+d.qualified+" "+d.args.join(" ")));}else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(label+".operator",at>=0);eq(label+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(label+".body",outer(b.type.slice(at+op.length)),outer(d.body));eq(label+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}}
const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"],stageCounts={},contractUnion=new Map(),ownerSet=new Set(),stageRecords={};
for(const c of M.stages){
 const start=checks.length,T=c.tag,source=S(c.source),api=J(c.api),own=api.own_declarations||api.declarations,used=api.supplied_and_used_contracts||api.used_contracts,all=[...own,...used],ownMap=new Map(own.map(d=>[d.name,d])),main=ownMap.get(c.main),parent=E.apiDecl(S(c.parent_source),c.parent_main,c.parent_source,"theorem");
 const ownPublic=own.filter(d=>!d.header.startsWith("private "));parent.body=clean(parent.body);parent.declaration=clean(parent.declaration);
 eq(T+".api.inventory",[own.length,used.length],[c.expected.own,c.expected.imported]);
 eq(T+".api.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,all.length);
 for(let i=0;i<all.length;i++){
  const d=all[i],x=E.apiDecl(S(d.owner),d.name,d.owner,d.kind);ownerSet.add(d.owner);const key=d.owner+"|"+d.qualified;
  if(contractUnion.has(key))for(const f of fields)eq(T+".shared."+i+"."+f,["body","declaration"].includes(f)?clean(d[f]):d[f],["body","declaration"].includes(f)?clean(contractUnion.get(key)[f]):contractUnion.get(key)[f]);else contractUnion.set(key,d);
  eq(T+".mask."+i,R.maskLeanPreservingLength(S(d.owner)).length,S(d.owner).length);
  for(const f of fields)eq(T+".contract."+i+"."+f,["body","declaration"].includes(f)?clean(x[f]):x[f],["body","declaration"].includes(f)?clean(d[f]):d[f]);
  eq(T+".literal."+i,S(d.owner).slice(d.offset,d.offset+d.declaration.length),d.declaration);
 }
 eq(T+".source.declarations",[...R.maskLeanPreservingLength(source).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(x=>x[1]),own.map(d=>d.name));
 eq(T+".source.options",source.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 ok(T+".source.no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|fin_cases|interval_cases)\b|\bNat\.find\b|#eval/.test(R.maskLeanPreservingLength(source)));
 eq(T+".main.arity",main.arity,20);eq(T+".main.binders",main.binders,parent.binders);eq(T+".main.args",main.args,parent.args);eq(T+".main.parent_first",firstConj(main.type),outer(parent.type));
 contains(T+".main.retained",main.body,"have retained := "+c.parent_main);eq(T+".main.parent_call_once",(norm(main.body).match(new RegExp("\\b"+c.parent_main+"\\b","g"))||[]).length,1);
 const pub=P.blocks(S(c.public)),full=P.blocks(S(c.full)),prior=P.blocks(S(c.parent_full)),fullMap=new Map(full.map(b=>[b.query,b]));
 eq(T+".audit.public_counts",counts(pub),c.expected.public);eq(T+".audit.full_counts",counts(full),c.expected.full);eq(T+".audit.parent_count",prior.length,c.expected.parent_assertions);
 eq(T+".audit.queries",full.map(b=>b.query),[...S(c.full).matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]));eq(T+".audit.unique",new Set(full.map(b=>b.query)).size,full.length);
 prior.forEach((b,i)=>eq(T+".audit.inherited."+i,full[i].block,b.block));
 const extra=c.tag==="E18"?["Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport.earlier_q_one_from_before_flat"]:[];
 eq(T+".audit.sequence",full.map(b=>b.query),[...prior.map(b=>b.query),...extra,...pub.map(b=>b.query)]);
 pub.forEach((b,i)=>{audit(ownPublic[i],b,T+".public."+i);eq(T+".audit.appended."+i,full[prior.length+extra.length+i].block,b.block);});
 all.filter(d=>!d.header.startsWith("private ")).forEach((d,i)=>audit(d,fullMap.get(d.qualified),T+".full."+i));
 ok(T+".audit.carry_owner",!/\bFoldedDecimal\.carry\b/.test(S(c.full)));
 const am=J(c.author_inputs),rows=am.inputs||Object.entries(am.roles).map(([key,identity])=>({key,identity})),I=Object.fromEntries(rows.map(r=>[r.key,S(r.identity.git_blob)])),inv=J(c.inverse);
 if(T!=="E18"){
  eq(T+".api.source",api.selected.source,H.ident(source));eq(T+".api.public",api.selected.public_audit,H.ident(S(c.public)));eq(T+".api.full",api.selected.full_audit,H.ident(S(c.full)));
  let f=inv.source.template;eq(T+".inverse.template",H.ident(f),inv.source.template_identity);
  for(const cp of inv.source.copies||[]){eq(T+".copy.once."+cp.name,f.split(cp.placeholder).length-1,1);const donor=E.apiDecl(S(cp.owner.git_blob),cp.name,cp.owner.git_blob);eq(T+".copy.declaration."+cp.name,clean(donor.declaration),cp.declaration);eq(T+".copy.current."+cp.name,ownMap.get(cp.name).declaration,cp.declaration);eq(T+".copy.identity."+cp.name,H.ident(cp.declaration),cp.identity);f=f.replace(cp.placeholder,()=>cp.declaration);}
  for(const k of fields)eq(T+".inverse.parent."+k,["body","declaration"].includes(k)?clean(inv.source.parent_contract[k]):inv.source.parent_contract[k],["body","declaration"].includes(k)?clean(parent[k]):parent[k]);
  eq(T+".inverse.parent_token",f.split(inv.source.parent_placeholder).length-1,1);f=f.replace(inv.source.parent_placeholder,()=>parent.type);eq(T+".inverse.forward",f,source);
  let rev=source.replace(parent.type,()=>inv.source.parent_placeholder);for(const cp of [...(inv.source.copies||[])].reverse())rev=rev.replace(cp.declaration,()=>cp.placeholder);eq(T+".inverse.reverse",rev,inv.source.template);
  eq(T+".inverse.selected",inv.source.selected,H.ident(source));eq(T+".inverse.base",inv.source.base,H.ident(S(c.parent_source)));
  let gen=I.parent_generator;inv.generator_reuse.spans.forEach((e,i)=>{eq(T+".generator.span."+i,gen.split(e.before).length-1,1);gen=gen.replace(e.before,()=>e.after);});eq(T+".generator.forward",gen,S(c.generator));for(const e of [...inv.generator_reuse.spans].reverse())gen=gen.replace(e.after,()=>e.before);eq(T+".generator.reverse",gen,I.parent_generator);
  const out=Function(S(c.generator)+";return generate;")()({helper:I.helper,parser_carrier:I.parser_carrier,source,parent_full:S(c.parent_full)});
  eq(T+".generator.public",out.publicBody,S(c.public));eq(T+".generator.full",out.fullBody,S(c.full));eq(T+".inverse.audit_section",inv.audits.section,out.section);eq(T+".inverse.audit_section_id",inv.audits.section_identity,H.ident(out.section));
  if(T==="B8"){const pr=inv.preliminary,old=S(pr.source.git_blob);eq(T+".preliminary.body",old,pr.preserved_source);eq(T+".preliminary.forward",old.replace(pr.span.before,()=>pr.span.after),source);eq(T+".preliminary.reverse",source.replace(pr.span.after,()=>pr.span.before),old);eq(T+".preliminary.event",pr.compiler_event,false);}
 }else{
  eq(T+".api.source",api.source,H.ident(source));eq(T+".api.parent",api.original20_parent,parent);
  eq(T+".inverse.empty",inv.before,H.ident(""));eq(T+".inverse.after",inv.after,H.ident(source));eq(T+".inverse.forward",[inv.forward.offset,inv.forward.delete,inv.forward.insert],[0,"",source]);eq(T+".inverse.reverse",[inv.inverse.offset,inv.inverse.delete,inv.inverse.insert],[0,source,""]);
  const g=J(c.generator);eq(T+".generator.public",g.public,S(c.public));eq(T+".generator.full",g.full_prefix+S(c.parent_full)+g.full_suffix,S(c.full));eq(T+".generator.core_literal",full[prior.length].block,P.blocks(S("2182a28f3ac7b98e00d2ff76d01903d309d8a4e5"))[0].block);
 }
 const report=J(c.author_report);eq(T+".author.pass",[report.total,report.passed,report.failures.length],[c.expected.author_total,c.expected.author_total,0]);
 const carrier=J(c.author_complete),receipt=J(c.author_receipt);eq(T+".author.receipt_complete",receipt.complete,H.ident(S(c.author_complete)));
 carrier.members.forEach((m,i)=>eq(T+".author.member."+i,H.ident(m.body??m.content),m.identity));
 eq(T+".math.topics",J(M.mathematical_review).topics.filter(x=>x.stage===T).length,c.expected.math_topics);
 stageRecords[T]={own,used,main,source,all};
 stageCounts[T]={checks:checks.length-start,contracts:all.length,owners:new Set(all.map(d=>d.owner)).size,public:counts(pub).slice(0,3),full:counts(full).slice(0,3)};
}
const e5=stageRecords.E5,b8=stageRecords.B8,e18=stageRecords.E18;
contains("E5.flat.NineBand_projection",e5.source,"exact ⟨hpNNine.1, hpNNine.2.1, atN.1.1,");
ordered("E5.actual_room_before_maps",e5.source,["rcases actual with","have atN := before (w - 4)","have qNEmitted := actual_growing_eq W q (w - 1)","have hNLower","have flatN : FlatNineAt","have qDModes","have uD := actual_ng_cell","have aDEmitted := actual_growing_eq","have aEQuot := folded_carry_transition","rcases dData.2.2"]);
contains("E5.growing_outer",e5.source,"10 * (carry a (i + 1) + carry a (L - (i - 1)))");
contains("E5.true_A_quotients",e5.source,"rw [eNext, eAReflected, aDBack] at aEQuot");
contains("E5.carry_correlation",e5.source,"carry a (w - 2) ≤ carry a (w - 1)");
const pd=e5.own.find(x=>x.name==="EarlierQOnePreviousHistoryAt");
eq("E5.four_modes",(pd.body.match(/q \(w - 2\) = (?:1|10) ∧/g)||[]).length,4);
for(const value of [4,6,7,8])contains("E5.Rmode."+value,pd.body,"r (w - 2) = "+value);
ordered("B8.bound_before_before",b8.source,["have notFive","have notSix","have wSeven","have beforeD := before (w - 5)","have notSameInput","refine ⟨wSeven"]);
contains("B8.original_anchors",b8.source,"qFour, _qFive");contains("B8.original_U5",b8.source,"_uEquation, _uLow, _uHigh, uFiveCarry");
const bd=b8.own.find(x=>x.name==="EarlierQOneBackwardBoundaryAt");contains("B8.no_self_input",bd.body,"¬ EarlierQOneActualPorts L W a r u v (w - 2)");contains("B8.conditional_flat_iff",bd.body,"↔ FlatNineAt P h p g (w - 2)");
ordered("B8.flat_assumed_only_reverse",b8.source,["intro ten","constructor","intro phase","exact phase.2.2.2.1","intro flatD","have qDQuot","have qOut"]);
contains("B8.explicit_actual_index",b8.source,"have qOut : carry q (w - 2 + 1) = 1 := by\n      rw [dNext]");
contains("B8.actual_n_bit",b8.source,"have nBit := vBits (W - (w - 2))");
for(const t of ["uDBackOne, rfl, by omega, by omega, ten, uOut, uInner,","vOut, vInner, qOut, qBack"])contains("B8.phase_fields."+t,b8.source,t);
ordered("E18.bound_and_flat_before_core",e18.source,["have retained := earlier_q_one_backward_boundary","refine ⟨retained, ?_⟩","intro previousQOne","have lower : 7 ≤ 4 + n := retained.2.1","have previousFlat : FlatNineAt P h p g (4 + n - 1) := retained.1.2.1","have currentIndex","have nextIndex","have phase := earlier_q_one_from_before_flat"]);
eq("E18.sole_core_call",(norm(e18.main.body).match(/\bearlier_q_one_from_before_flat\b/g)||[]).length,1);
contains("E18.same_core_arguments",e18.source,"W P q h p g k (n - 2) before (by omega)");
contains("E18.same_q_argument",e18.source,"(by simpa only [currentIndex] using previousQOne)");
contains("E18.same_flat_argument",e18.source,"(by simpa only [nextIndex] using previousFlat)");
ok("E18.no_new_witness",!/\b(?:obtain|choose)\b|\bOneTenPhaseAt\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(e18.main.body)));
eq("E5.imports",e5.source.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryEarlierQOnePredecessor"]);
eq("B8.imports",b8.source.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryEarlierQOnePreviousHistory","import P196.Direct196Nongrowth.TwoEntryTenOneTwoStepReturn"]);
eq("E18.imports",e18.source.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryEarlierQOneBackwardBoundary","import P196.Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport"]);
for(const [tag,peer] of [["parent",M.prior_parent_peer],["core",M.core_peer]]){
 const c=J(peer.complete),d=J(peer.decision),r=J(peer.receipt),rs=c.records||c.members;
 rs.forEach((m,i)=>eq("peer."+tag+".member."+i,H.ident(m.body??m.content),m.identity));
 eq("peer."+tag+".receipt",r.complete,H.ident(S(peer.complete)));
 ok("peer."+tag+".source_only",d.status.includes("UNCOMPILED"));
 if(tag==="parent")eq("peer.parent.source",d.selected.source.git_blob,"842c0241085c30703461807b0350bdc57cdfc0d2");else eq("peer.core.source",d.core_source.git_blob,"7d0363e23e26f1537a583e94f0c095b2f1aae052");
}
eq("math.count",J(M.mathematical_review).topics.length,32);
eq("union.contracts",contractUnion.size,36);eq("union.owners",ownerSet.size,16);
eq("execution",M.execution,{native:0,host:0,provider:0,ref:0,enumeration:0});
const failures=checks.filter(x=>!x.pass);
return {schema:"E5_B8_18EC_INDEPENDENT_REPORT_V1",status:failures.length?"CHANGES_REQUESTED_SOURCE_API":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,contract_occurrences:85,unique_contracts:contractUnion.size,owners:ownerSet.size,mathematical_topics:32},stages:stageCounts,checks,failures,scope:"Separate e5 actual-history,8c interface-boundary and18ec conditional-Q1 composition decisions. All generic20 inputs and whole parents retained. No original17 wrapper, free inlet, new traversal/count, closed recurrence, occurrence/global exclusion or native acceptance.",execution:M.execution};
};
