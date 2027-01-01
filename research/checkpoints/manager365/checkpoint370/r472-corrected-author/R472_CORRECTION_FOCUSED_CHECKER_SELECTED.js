"use strict";
return function check(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing full input "+k);return I[k];};
 const parse=k=>JSON.parse(req(k)), helpers=parse("HELPERS"), H=Function(helpers.H)(), E=Function(helpers.E+";return {apiDecl};")(), R=Function(helpers.R+";return {maskLeanPreservingLength};")(), P=Function(req("PARSER"))();
 const clean=x=>x.slice(0,R.maskLeanPreservingLength(x).trimEnd().length).trimEnd(), norm=x=>x.replace(/\s+/g," ").trim();
 const cache=new Map(); const ident=x=>{if(!cache.has(x))cache.set(x,H.ident(x));return cache.get(x);};
 const rows=[], same=(id,a,b)=>{const ok=JSON.stringify(a)===JSON.stringify(b);rows.push({id,pass:ok,...(ok?{}:{actual:a,expected:b})});}, yes=(id,x)=>same(id,x,true);
 const M=parse("INPUTS"), A=parse("API"), oldA=parse("OLD_API"), parent=parse("PARENT_API"), S=parse("SUPPLY"), N=parse("INVERSE"), G=parse("ARGUMENT"), D=parse("DEPENDENCIES"), history=parse("HISTORY");
 const source=req("SOURCE"), old=req("OLD_SOURCE"), own=A.declarations, used=A.used_contracts;
 for(const m of M.inputs)same("identity."+m.role,ident(req(m.role)),m.identity);
 same("source.identity",A.source,ident(source));same("public.identity",A.public,ident(req("PUBLIC")));same("full.identity",A.full,ident(req("FULL")));
 same("counts.contracts",[own.length,used.length,own.length+used.length],[9,392,401]);
 same("inherited.complete_records.literal",used,[...parent.used_contracts,...parent.declarations]);
 same("inherited.old_API.literal",used,oldA.used_contracts);
 const get=(list,name)=>{const d=list.find(x=>x.name===name);if(!d)throw Error("Missing named declaration "+name);return d;};
 for(const d of own){
   const p=E.apiDecl(source,d.name,A.source.git_blob,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);
   for(const f of ["header","binders","type","args","arity","body","declaration","owner","offset","opens"])same("own."+d.name+"."+f,d[f],p[f]);
   same("header.literal."+d.name,d.header,get(oldA.declarations,d.name).header);
 }
 for(const d of own.filter(d=>d.header.startsWith("private ")))same("private.literal."+d.name,d.declaration,get(oldA.declarations,d.name).declaration);
 const point=get(own,"EighteenPriorEightOneTauZeroQOneAt"), local=get(own,"actual_prior_eight_one_tau_zero_q_one"), raw=get(own,"seventeen_high_eighteen_prior_eight_one_tau_zero_q_one"), quant=get(own,"SeventeenHighEighteenPriorEightOneTauZeroQOneData");
 same("raw17.arity",raw.arity,17);same("raw17.complete.literal",raw.declaration,get(oldA.declarations,raw.name).declaration);
 same("quantified.definition.literal",quant.declaration,get(oldA.declarations,quant.name).declaration);
 same("supply.original17.header",S.original17.header,raw.header);same("supply.original17.binders",S.original17.binders,raw.binders);same("supply.original17.type",S.original17.type,raw.type);same("supply.original17.body",S.original17.body,raw.body);
 same("supply.pointwise.header",S.pointwise.header,local.header);same("supply.predicate.body",S.predicate.body,point.body);same("supply.quantified.body",S.quantified_endpoint.body,quant.body);
 const ownerRoles=new Map(S.owner_inputs.map(o=>[o.identity.git_blob,o.role]));
 const contractFields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"];
 for(const c of S.direct_contracts){const role=ownerRoles.get(c.owner);if(!role)throw Error("Missing exact owner "+c.qualified);const d=E.apiDecl(req(role),c.name,c.owner,c.kind);d.body=clean(d.body);d.declaration=clean(d.declaration);same("direct."+c.qualified,contractFields.map(f=>c[f]),contractFields.map(f=>d[f]));}
 same("direct.count",S.direct_contracts.length,32);same("direct.owner_count",S.owner_inputs.length,27);
 const applyText=(base,ops)=>{let out=base;for(const op of ops){const p=out.indexOf(op.before);if(p<0||out.indexOf(op.before,p+1)>=0)throw Error("Non-unique text inverse span");out=out.slice(0,p)+op.after+out.slice(p+op.before.length);}return out;};
 same("inverse.source.forward",applyText(old,N.source.operations),source);same("inverse.source.backward",applyText(source,N.source.inverse),old);same("inverse.source.span_count",N.source.operations.length,3);
 for(const role of ["PUBLIC","FULL"]){same("inverse."+role+".forward",applyText(req("OLD_"+role),N.audits[role].operations),req(role));same("inverse."+role+".backward",applyText(req(role),N.audits[role].inverse),req("OLD_"+role));same("inverse."+role+".one_definition",N.audits[role].operations.map(o=>o.query),[point.qualified]);}
 const applyJSON=(base,ops)=>{const v=JSON.parse(JSON.stringify(base));for(const op of ops){let t=v;for(const k of op.path.slice(0,-1)){if(!Object.hasOwn(t,k))throw Error("Absent inverse path");t=t[k];}const k=op.path.at(-1);if(!Object.hasOwn(t,k)||JSON.stringify(t[k])!==JSON.stringify(op.before))throw Error("Wrong inverse JSON baseline");t[k]=op.after;}return v;};
 same("inverse.API.forward",applyJSON(oldA,N.API.operations),A);same("inverse.API.backward",applyJSON(A,N.API.inverse),oldA);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),prior=P.blocks(req("PARENT_FULL")),oldPB=P.blocks(req("OLD_PUBLIC")),oldFB=P.blocks(req("OLD_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[639,7373,366]);same("full.body_partition",[tr,rec,con],[360,5,1]);
 same("parent.audit.literal",fb.slice(0,635).map(x=>x.block),prior.map(x=>x.block));same("parent.audit.count",prior.length,635);
 same("full.query_unique",new Set(fb.map(x=>x.query)).size,639);
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 for(let i=0;i<publicOwn.length;i++){const d=publicOwn[i],b=pb[i];same("public."+i+".query",b.query,d.qualified);same("public."+i+".binders",b.binders,d.binders);same("public."+i+".args",b.args,d.args);same("public."+i+".type",norm(b.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type));same("public."+i+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));same("append."+i,fb[635+i].block,b.block);yes("public."+i+".namespace",b.opens.includes(d.namespace));}
 same("changed.public.blocks",pb.filter((b,i)=>b.block!==oldPB[i].block).map(b=>b.query),[point.qualified]);same("changed.full.blocks",fb.filter((b,i)=>b.block!==oldFB[i].block).map(b=>b.query),[point.qualified]);
 const generated=Function(req("GENERATOR"))()(I);same("generator.public",generated.public,req("PUBLIC"));same("generator.full",generated.full,req("FULL"));
 for(const role of ["SOURCE","PUBLIC","FULL"]){const code=P.mask(req(role)),imports=[...code.matchAll(/^import .+$/gm)],firstBody=code.search(/^(?:set_option|open |namespace |example |private |def |theorem )/m);yes(role+".leading_import_header",imports.length>0&&imports.every(m=>m.index<firstBody));yes(role+".autoImplicit",code.includes("set_option autoImplicit false"));yes(role+".no_placeholder",!/(^|\s)(sorry|admit)(\s|$)/m.test(code));}
 const topFields=s=>{const mask=P.mask(s),out=[];let depth=0,start=0;for(let i=0;i<mask.length;i++){if("([{⟨".includes(mask[i]))depth++;if(")]}⟩".includes(mask[i]))depth--;if(depth===0&&mask[i]==="∧"){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;};
 same("normal.fields",topFields(S.normal_branch.fields).length,27);same("exceptional.fields",topFields(S.exceptional_branch.fields).length,40);
 yes("normal.body.literal",point.body.includes(S.normal_branch.fields));yes("exceptional.body.literal",point.body.includes(S.exceptional_branch.fields));yes("old.normal.fields.retained",get(oldA.declarations,point.name).body.includes(S.normal_branch.fields));
 yes("new.disjunction",point.body.includes(") ∨\n      (a (s - 9) = 12"));yes("parent.first",point.body.startsWith("EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f i s j ∧"));
 const b=local.body,order=(id,a,c)=>{const x=b.indexOf(a),y=b.indexOf(c);yes(id,x>=0&&y>x);};
 order("order.actual_E_before_split","have priorE := actual_ng_cell","have aAlternatives :");
 order("order.actual_C_before_split","have priorC := actual_ng_cell","have aAlternatives :");
 order("order.actual_B_before_split","have priorB := actual_ng_cell","have aAlternatives :");
 order("order.R_range_before_split","have rRange :","have aAlternatives :");
 order("order.room_before_F","have room : s + 1 < L","have precedingF := actual_growing_cell");
 order("order.A_quotients_before_A_split","have priorACuts := folded_carry_transition","have aAlternatives :");
 const exception=b.slice(b.indexOf("  · rcases exceptional with"));
 yes("exceptional.proof.present",exception.length>4000);same("argument.exceptional_proof",G.exceptional_proof,exception.trimEnd());
 for(const term of ["a (s - 9) = 12","a (s - 10) = 18","b (s - 10) = 9","c (s - 10) = 14","e (s - 10) = 6","f (s - 10) = 6","f (s - 11) = 0","15 ≤ s","q (s - 9) = 3"])yes("exceptional.contract."+term,S.exceptional_branch.fields.includes(term));
 for(const term of ["actual_growing_cell L a (s - 9)","folded_carry_transition a L (s - 10)","actual_ng_cell L b (s - 10)","actual_ng_cell L c (s - 10)","actual_ng_cell L e (s - 10)","actual_growing_cell J f (s - 9)","actual_growing_cell J f (s - 10)","folded_carry_transition f J (s - 11)","s = 13","s = 14","using fThree"])yes("exceptional.actual_supply."+term,exception.includes(term));
 const alt={a_previous:12,ordinary_previous:0,ordinary_current:1,reflected_previous:1,reflected_current:0};
 same("original_gap.actual_ordinary_quotient",Math.floor((alt.a_previous+alt.ordinary_previous)/10),alt.ordinary_current);
 same("original_gap.actual_reflected_quotient",Math.floor((alt.a_previous+alt.reflected_current)/10),alt.reflected_previous);
 same("original_gap.current_growing_emission",4+10*alt.reflected_previous,1+alt.a_previous+alt.ordinary_current);
 yes("original_gap.does_not_imply_A3",alt.a_previous!==3);
 same("finding.identity",N.finding,ident(req("FINDING")));same("historical.peer.decision",parse("REJECTED_PEER_DECISION").decision,"CHANGES_REQUESTED_SOURCE_PROOF_GAP");
 same("historical.report.count",parse("OLD_REPORT").counts.checks,1079);same("historical.report.authenticated",parse("OLD_REPRODUCTION").report,ident(req("OLD_REPORT")));
 same("scope.substantive",A.scope.substantive_specification_correction,true);same("scope.old_claim",A.scope.old_unconditional_A3_claim,"SUPERSEDED_WITH_REVIEW_OBJECTION_RETAINED");
 same("history.old_source",history.original_R472.SOURCE,ident(old));same("history.old_descendant",history.original_R473.records.SOURCE,ident(req("OLD_R473_SOURCE")));same("history.adapted_descendant",history.adapted_R473.source,ident(req("ADAPTED_R473_SOURCE")));
 same("parent.peer.decision",parse("PARENT_PEER_DECISION").decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("parent.peer.receipt",D.later_R471_peer.receipt,ident(req("PARENT_PEER_RECEIPT")));same("parent.peer.scope",D.later_R471_peer.scope,parse("PARENT_PEER_RECEIPT").scope);
 same("new.peer.pending",D.selected_independent_verdict,"PENDING");same("topics.count",G.topics.length,30);same("execution",A.execution,{lean:0,parser:0,native:0,host:0,provider:0,ref:0,enumeration:0});
 const failures=rows.filter(x=>!x.pass);
 return{schema:"R472_CORRECTION_FOCUSED_REPORT_V1",status:failures.length?"FOCUSED_CHECK_FAILURE":"PASS_FOCUSED_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:A.source,public:A.public,full:A.full,API:ident(req("API"))},counts:{checks:rows.length,passed:rows.length-failures.length,failed:failures.length,own_contracts:9,imported_contracts:392,total_contracts:401,direct_contracts:32,direct_owners:27,inputs:M.inputs.length,topics:G.topics.length,public:[4,72,2],full:[639,7373,366]},checks:rows,failures,topics:G.topics,scope:A.scope,qualification:"Deterministic JavaScript identity/text/API/inverse checks and source-inspected mathematical topics. The local arithmetic alternative confirms only the original missing implication. No Lean parsing, elaboration, compilation, ancestral proof replay, native or whole-history realization is claimed.",execution:A.execution};
};