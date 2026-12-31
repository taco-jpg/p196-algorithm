return function review401Check(I,H,E,R,A){
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),members=I.complete.records;
 const member=path=>{const r=members.find(x=>x.path===path);if(!r)throw Error("missing member "+path);return r;};
 const body=path=>member(path).body,parse=path=>JSON.parse(body(path));
 for(const r of members){const got=H.ident(r.body);add("member.bytes."+r.path,got.bytes===r.bytes);add("member.sha256."+r.path,got.sha256===r.sha256);add("member.git."+r.path,got.git_blob===r.git_blob);}
 const api=parse("FULL_API.json"),inv=parse("EXACT_INVERSE.json"),source=body("SOURCE.lean"),old=body("history/ORIGINAL_73BC.lean"),publicAudit=body("PUBLIC_7_52.lean"),fullAudit=body("FULL_242_1865_134.lean"),qs=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 add("external.source",source===I.source);add("external.public_audit",publicAudit===I.publicAudit);add("external.full_audit",fullAudit===I.fullAudit);add("external.api",body("FULL_API.json")===I.api);add("external.inverse",body("EXACT_INVERSE.json")===I.inverse);
 add("receipt.complete",eq(I.receipt.complete,H.ident(I.completeBody)));add("receipt.members33",I.receipt.members.length===33);
 for(const r of I.receipt.members){const m=members.find(x=>x.path===r.path);add("receipt.member."+r.path,!!m&&r.bytes===m.bytes&&r.sha256===m.sha256&&r.git_blob===m.git_blob);}
 const names=[...source.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(m=>m[1]),ds=names.map(n=>E.apiDecl(source,n,H.ident(source))),pub=ds.filter(d=>!d.header.startsWith("private ")),by=n=>ds.find(d=>d.name===n);
 add("source17_declarations",ds.length===17);add("public7_arguments52_bodies5",pub.length===7&&pub.reduce((n,d)=>n+d.arity,0)===52&&pub.filter(d=>d.kind==="def").length===5);
 for(const d of [...api.public,...api.private]){const got=by(d.name);for(const k of ["header","binders","type","body","declaration"])add("api."+k+"."+d.name,got?.[k]===d[k]);add("api.args."+d.name,eq(got?.args,d.args));}
 const pbs=A(publicAudit),fbs=A(fullAudit);
 for(const [i,d]of pub.entries()){add("public.full_assertion."+d.name,pbs[i]===E.publicExample(d));add("full.new_assertion."+d.name,fbs[235+i]===pbs[i]);}
 add("public.axiom_queries",eq(qs(publicAudit),pub.map(d=>d.qualified)));add("source.axiom_queries",eq(qs(source),pub.map(d=>d.name)));
 add("full.exact_parent_concat",fullAudit===inv.audit.prefix+I.parentAudit+inv.audit.suffix);add("full.parent_identity",eq(H.ident(I.parentAudit),inv.audit.parent));add("full.new_suffix",inv.audit.suffix==="\n\n"+publicAudit.slice(inv.audit.public_import.length));add("public.import_prefix",publicAudit.startsWith(inv.audit.public_import));
 const fullRows=fbs.map(b=>{const a=R.topBoundary(b,"assign");if(a<0)throw Error("missing audit assignment");const rest=b.slice(0,a).trim().slice(7).trim(),c=R.topBoundary(rest,"colon");if(c<0)throw Error("missing audit type");return {args:E.binderArgs(rest.slice(0,c).trim()),proof:b.slice(a+2).trim(),balanced:E.balanced(b)};});
 add("full.count242",fbs.length===242);add("full.arguments1865",fullRows.reduce((n,d)=>n+d.args.length,0)===1865);
 add("full.bodies134",fullRows.filter(d=>/^by\s+(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(d.proof)).length===134);
 add("full.queries_unique242",qs(fullAudit).length===242&&new Set(qs(fullAudit)).size===242);add("full.parent_queries_literal",eq(qs(fullAudit).slice(0,235),qs(I.parentAudit)));add("full.balanced",fullRows.every(d=>d.balanced));
 add("full.no_late_import",!/^import /m.test(fullAudit.slice(fullAudit.indexOf("example"))));add("full.canonical_carry_owner",!/\bFoldedDecimal\.carry\b/.test(fullAudit));
 for(const u of api.used_public){const owner=members.find(x=>x.git_blob===u.source.git_blob),got=E.apiDecl(owner.body,u.name,u.source),example=fbs.find(b=>b.includes(u.qualified+" ")||b.includes(u.qualified+"\n"));add("used.header."+u.name,got.header===u.header);add("used.body."+u.name,got.body===u.body);add("used.args."+u.name,eq(got.args,u.args));add("used.audit."+u.name,example===E.publicExample(got));}
 const foundation=body("inputs/FOUNDATION.lean");
 for(const d of api.primitive_source_owners){add("primitive.span."+d.qualified,foundation.slice(d.start_offset,d.end_offset)===d.body);add("primitive.identity."+d.qualified,eq(H.ident(foundation),d.source));}
 const donor=body("inputs/COPIED_HELPER_OWNER.lean");
 for(const d of api.helper_copy_owner){add("copy.donor_span."+d.name,donor.slice(d.offset,d.end)===d.declaration);add("copy.selected_literal."+d.name,by(d.name).declaration===d.declaration);add("copy.identity."+d.name,eq(H.ident(donor),d.source));}
 for(const [src,n]of [[I.systemOwner,"EightEntrySystem"],[donor,"EightFifteenEightPorts"],[I.contextOwner,"SameGrowingCoupledContext"]]){const d=E.apiDecl(src,n,H.ident(src));add("retained.body."+n,fbs.find(b=>b.includes(d.qualified+" "))===E.publicExample(d));}
 const partial=body("history/PARTIAL.lean"),sp=inv.ordered_spans[0];add("creation.one_span",inv.ordered_spans.length===1);add("creation.before",partial.slice(sp.offset)===sp.before);add("creation.forward",partial.slice(0,sp.offset)+sp.after===source);add("creation.inverse",source.slice(0,sp.offset)+sp.before===partial);
 const ni=parse("history/PRIVATE_NAME_INVERSE.json");let f=old;for(const [i,s]of ni.ordered_spans.entries()){add("rename.forward_span."+i,f.slice(s.offset_code_units,s.offset_code_units+s.before.length)===s.before);f=f.slice(0,s.offset_code_units)+s.after+f.slice(s.offset_code_units+s.before.length);}add("rename.forward",f===source);
 let b=source;for(const [i,s]of Array.from(ni.ordered_spans.entries()).reverse()){add("rename.inverse_span."+i,b.slice(s.offset_code_units,s.offset_code_units+s.after.length)===s.after);b=b.slice(0,s.offset_code_units)+s.before+b.slice(s.offset_code_units+s.after.length);}add("rename.inverse",b===old);
 for(const d of ds){const prior=E.apiDecl(old,d.name,H.ident(old));add("rename.header."+d.name,prior.header===d.header);if(d.name!=="immediate_q_values")add("rename.declaration."+d.name,prior.declaration===d.declaration);}
 add("rename.only_bound_occurrences",by("immediate_q_values").body===E.apiDecl(old,"immediate_q_values",H.ident(old)).body.replace("have cases :","have gCases :").replace("rcases cases with","rcases gCases with"));
 add("rename.rationale_withdrawn",parse("history/PRIVATE_NAME_RATIONALE_WITHDRAWAL.json").status==="REVIEWER_FINDING_WITHDRAWN_SOURCE_UNCHANGED");
 const argument=parse("MATHEMATICAL_ARGUMENT.json"),rows=argument.immediate_rows,table=by("ImmediateAncestorTable").body,fields=["q 8","r 8","u 8","v 8","carry u 9","carry r (W - 9)","carry u (W - 9)","carry v (W - 9)"];
 const cell=(x,y,l,h,lo,bi)=>x<=18&&[l,h,lo,bi].every(b=>b===0||b===1)&&lo===Math.floor((x+l)/10)&&h===Math.floor((x+bi)/10)&&y+10*(lo+h)===2*x+l+bi;
 add("table.eleven_distinct_listed_rows",rows.length===11&&new Set(rows.map(r=>r.join(","))).size===11);
 for(const [i,row]of rows.entries()){const [Q,Rc,U,V,ul,rb,ub,vb]=row;add("table.literal."+i,table.includes("("+fields.map((n,j)=>n+" = "+row[j]).join(" ∧ ")+")"));add("table.R_cell."+i,cell(Rc,U,1,1,1,rb));add("table.U_cell."+i,cell(U,V,0,1,ul,ub));add("table.V_cell."+i,cell(V,Q,1,1,1,vb));}
 const main=by("eight_seven_ancestor_from_ports"),data=by("EightSevenAncestorData");
 add("whole_parent.first",main.type.startsWith("EightEntrySystem L W P a r u v q h p g ∧\n    EightFifteenEightPorts L W P a r u v q h p g ∧\n    EightAllLowReturnData W P q h p g ∧"));
 add("one_parent_call",(main.body.match(/\beight_all_low_return_from_ports\b/g)||[]).length===1);
 add("same_return_quantifier",data.body.includes("∀ returnIndex, FirstGReturn P g 7 returnIndex →\n    RetainedPostReturn W P q h p g 7 returnIndex ∧\n    (returnIndex = 8 →"));
 add("same_actual_a_room",main.body.includes("actual_growing_cell L a 8 aa endA (by omega) room"));
 for(const [row,map]of [["r","mapR"],["u","mapU"],["v","mapV"]])add("same_cell8."+row,main.body.includes("actual_ng_cell W "+row+" 8")&&main.body.includes("rw ["+map+" 8 (by omega)]"));
 add("scope_q7_guard",main.type.endsWith("(q 7 = 7 → EightSevenAncestorData L W P a r u v q h p g)"));
 add("scope_no_existential_new_rows",!main.type.includes("∃")&&!main.body.includes("previous_columns"));
 add("no_holes_or_new_axioms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(source));
 add("unchanged_source_import",source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.TwoEntryActualTenEightResidualReturns");
 add("unchanged_options",eq(source.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false"]));
 add("peer.index7_exact_parent",I.index7.successor.source.git_blob===api.parent.source.git_blob&&I.index7.successor.full_audit.git_blob===api.parent.full_audit.git_blob);
 add("peer.mixed_exact_source",I.mixed.selected.raw==="03f040df1cae2d69c3e3651199611d8b32353c48");
 return {schema:"p196.review392.q7-seven.independent-checks.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),inventory:{public:[7,52,5],inherited:[235,1813,129],full:[242,1865,134]},scope:"Independent cloud JS identity/source/API/inverse comparisons. Eleven supplied rows checked against their exact Cell equations; no case search, Lean parser, compiler, replay or native audit.",native:0,host:0,provider:0,fixture:0,ref:0};
};
