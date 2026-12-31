return function review402Check(I,H,E,R,A,F){
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const member=p=>{const r=I.complete.records.find(x=>x.path===p);if(!r)throw Error("missing "+p);return r;},body=p=>member(p).body,json=p=>JSON.parse(body(p));
 for(const m of I.complete.records){const h=H.ident(m.body);add("member.bytes."+m.path,h.bytes===m.bytes);add("member.sha256."+m.path,h.sha256===m.sha256);add("member.git."+m.path,h.git_blob===m.git_blob);}
 add("receipt.complete",eq(I.receipt.complete,H.ident(I.completeBody)));
 for(const r of I.receipt.members){const m=member(r.path);add("receipt.member."+r.path,r.bytes===m.bytes&&r.sha256===m.sha256&&r.git_blob===m.git_blob);}
 const source=body("SOURCE.lean"),pa=body("PUBLIC_4_29.lean"),fa=body("FULL_246_1894_136.lean"),api=json("FULL_API.json"),inv=json("EXACT_ADDITION_INVERSE.json"),parent=body("inputs/PARENT_DF120.lean"),raw=body("inputs/RAW_20EF.lean"),prem=json("SAME_WITNESS_PREMISES.json");
 for(const[k,v]of [["source",source],["publicAudit",pa],["fullAudit",fa],["api",body("FULL_API.json")],["inverse",body("EXACT_ADDITION_INVERSE.json")]])add("standalone."+k,I[k]===v);
 const names=[...source.matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(m=>m[1]),ds=names.map(n=>E.apiDecl(source,n,H.ident(source))),by=n=>ds.find(d=>d.name===n),pn=n=>E.apiDecl(parent,n,H.ident(parent));
 add("public4_arguments29_bodies2",ds.length===4&&ds.reduce((n,d)=>n+d.arity,0)===29&&ds.filter(d=>d.kind==="def").length===2);
 for(const d of api.public){const got=by(d.name);for(const k of ["header","binders","type","body","declaration"])add("api."+k+"."+d.name,got?.[k]===d[k]);add("api.args."+d.name,eq(got?.args,d.args));}
 const phase=ds[0],history=ds[1],enrich=ds[2],retain=ds[3],oldPhase=pn("TenEightAllLowReturnPhaseAt"),oldHistory=pn("ActualTenEightAllLowReturnHistory"),oldRetain=pn("retain_same_ten_eight_all_low_return");
 add("Original9.binders_literal",retain.binders===oldRetain.binders);add("Original9.arguments_literal",eq(retain.args,oldRetain.args));add("Original9.expected_order",eq(retain.args,["t","P","d","p","g","ht","old","fourth","start"]));add("Original9.api_binders_literal",api.original_nine_binders===oldRetain.binders);add("Original9.api_arguments_literal",eq(api.original_nine_args,oldRetain.args));
 add("phase.complete_parent_prefix",phase.body.startsWith("TenEightAllLowReturnPhaseAt t W P w d p g ∧\n  "));
 add("actual.complete_parent_prefix",history.body.startsWith("ActualTenEightAllLowReturnHistory t P d p g ∧\n  "));
 for(const [key,old,selected]of [["phase_template",oldPhase,phase],["history_template",oldHistory,history]]){
  add(key+".old_full_body",inv[key].parent.body===old.body);add(key+".forward",selected.body===inv[key].prefix+old.body+inv[key].suffix);add(key+".inverse",selected.body.slice(inv[key].prefix.length,selected.body.length-inv[key].suffix.length)===old.body);
 }
 const configs=[["pointwise",oldPhase,phase,enrich,"history","retained","ancestors",91,93],["actual",oldHistory,history,retain,"selected","parent","enrich",39,41]];
 for(const [label,p,n,t,selector,first,last,nOld,nNew]of configs){
  const pf=F.rightSpineFields(p.body,R.maskLeanPreservingLength),nf=F.rightSpineFields(n.body,R.maskLeanPreservingLength),input=F.proofTupleNames(t.body,"rcases "+selector+" with"),output=F.proofTupleNames(t.body,"\n  exact",true);
  add(label+".field_counts",pf.length===nOld&&nf.length===nNew);add(label+".tuple_counts",input.length===nOld&&output.length===nNew);add(label+".first_whole_parent",nf[0].text===(label==="pointwise"?"TenEightAllLowReturnPhaseAt t W P w d p g":"ActualTenEightAllLowReturnHistory t P d p g"));add(label+".constructor_whole_parent",output[0]===first);add(label+".constructor_new_last",output.at(-1)===last);
  pf.forEach((f,i)=>{add(label+".retained_type."+i,eq(nf[i+1],f));add(label+".same_constructor_name."+i,output[i+1]===input[i]);});
 }
 for(const [key,theorem,oldTheorem,selector,oldSelector]of [["enrich",enrich,pn("enrich_same_ten_eight_all_low_return"),"history","history"],["retain",retain,oldRetain,"selected","selected"]]){
  const m=inv.proof_field_maps[key];add("inverse_names."+key+".new_input",eq(m.new_input,F.proofTupleNames(theorem.body,"rcases "+selector+" with")));add("inverse_names."+key+".new_output",eq(m.new_output,F.proofTupleNames(theorem.body,"\n  exact",true)));add("inverse_names."+key+".old_input",eq(m.old_input,F.proofTupleNames(oldTheorem.body,"rcases "+oldSelector+" with")));add("inverse_names."+key+".old_output",eq(m.old_output,F.proofTupleNames(oldTheorem.body,"\n  exact",true)));
 }
 const pp=A(pa),ff=A(fa),qs=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 ds.forEach((d,i)=>{add("public_assertion."+d.name,pp[i]===E.publicExample(d));add("full_added_assertion."+d.name,ff[242+i]===pp[i]);});
 add("public_queries_literal",eq(qs(pa),ds.map(d=>d.qualified)));add("public_count4",pp.length===4);
 for(const u of api.used_public){const owner=u.source.git_blob===H.ident(parent).git_blob?parent:raw,d=E.apiDecl(owner,u.name,H.ident(owner));for(const k of ["header","body"])add("used."+k+"."+u.name,d[k]===u[k]);add("used.args."+u.name,eq(d.args,u.args));add("used.owner_identity."+u.name,eq(H.ident(owner),u.source));add("used.full_audit."+u.name,ff.find(b=>b.includes(u.qualified+" ")||b.includes(u.qualified+"\n"))===E.publicExample(d));}
 const fs=ff.map(b=>{const p=R.topBoundary(b,"assign");if(p<0)throw Error("audit assignment");const h=b.slice(0,p).trim().slice(7).trim(),c=R.topBoundary(h,"colon");if(c<0)throw Error("audit colon");return {args:E.binderArgs(h.slice(0,c).trim()),proof:b.slice(p+2).trim(),balanced:E.balanced(b)};});
 add("full246",ff.length===246);add("full1894",fs.reduce((n,x)=>n+x.args.length,0)===1894);add("full136",fs.filter(x=>/^by\s+(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(x.proof)).length===136);add("full_unique_queries246",qs(fa).length===246&&new Set(qs(fa)).size===246);add("full_balanced",fs.every(x=>x.balanced));
 add("inherited_full242_literal",fa===inv.audit.prefix+I.rawFullAudit+inv.audit.suffix);add("inherited_identity",eq(H.ident(I.rawFullAudit),inv.audit.parent));add("full_new_suffix",inv.audit.suffix==="\n"+pa.slice(inv.audit.public_import.length)||inv.audit.suffix==="\n\n"+pa.slice(inv.audit.public_import.length));add("full_parent_queries_literal",eq(qs(fa).slice(0,242),qs(I.rawFullAudit)));add("no_late_imports",!/^import /m.test(fa.slice(fa.indexOf("example"))));add("canonical_carry_owner",!/\bFoldedDecimal\.carry\b/.test(fa));
 const sp=inv.ordered_spans[0];add("addition_one_span",inv.ordered_spans.length===1);add("addition_empty_before",sp.offset_code_units===0&&sp.before==="");add("addition_source_exact",sp.after===source);add("addition_inverse_empty",source.slice(0,sp.offset_code_units)+sp.before+source.slice(sp.offset_code_units+sp.after.length)==="");
 add("one_old_actual_supplier",(retain.body.match(/\bretain_same_ten_eight_all_low_return\b/g)||[]).length===1);
 add("one_pointwise_enrichment",(retain.body.match(/\benrich_same_ten_eight_seven_ancestor\b/g)||[]).length===1);
 add("one_raw_supplier",(enrich.body.match(/\beight_seven_ancestor_from_ports\b/g)||[]).length===1);
 add("one_actual_destructure",(retain.body.match(/\brcases\b/g)||[]).length===1);add("one_pointwise_destructure",(enrich.body.match(/\brcases\b/g)||[]).length===1);
 add("guard4_internal",enrich.body.includes("intro q8 u15 q68 q77"));add("system_from_same_eight",enrich.body.includes("have system := (eight q8).1"));add("ports_from_same_residual",enrich.body.includes("have selected := residual q8 u15 q68"));
 add("raw_exact_same_arguments",enrich.body.includes("eight_seven_ancestor_from_ports L W P\n      (columnSum a L) (columnSum r M) (columnSum u U)\n      (columnSum v V) (columnSum w W) (columnSum d P) p g\n      system selected"));
 add("raw_fourth_conjunct_guard",enrich.body.includes("system selected).2.2.2 q77"));
 add("actual_same_q3_guard",retain.body.includes("enrich_same_ten_eight_seven_ancestor t W P w d p g (allReturns q10)"));
 add("pointwise_q4_u5_q6_q7_conclusion",phase.body.endsWith(inv.phase_template.suffix));
 add("whole_predecessor_binding",eq(F.proofTupleNames(enrich.body,"\n  exact",true).slice(-12),["b","K","beforeB","c","H","beforeC","accepted","seventeen","residual","returns","allReturns","ancestors"]));
 add("no_new_ancestry_or_classifier",!/\b(?:previous_columns|canonical_unique|omega|decide|native_decide|by_cases|obtain)\b/.test(enrich.body+"\n"+retain.body));
 add("no_holes_new_axioms",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(source));
 add("one_direct_raw_import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts");
 add("namespace_correct",ds.every(d=>d.namespace==="Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts"));
 add("options_literal",eq(source.split("\n").filter(x=>x.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false"]));
 add("later_raw_peer_source_match",I.rawPeer.selected.source.git_blob===H.ident(raw).git_blob);add("later_raw_peer_audit_match",I.rawPeer.selected.full_audit.git_blob===H.ident(I.rawFullAudit).git_blob);add("later_raw_peer_uncompiled",I.rawPeer.verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");add("old_parent_peer_exact_source",I.parentPeer.successor.source.git_blob===H.ident(parent).git_blob);
 return {schema:"p196.review392.q7-seven-actual.independent-checks.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),inventory:{new:[4,29,2],inherited:[242,1865,134],full:[246,1894,136],pointwise_fields:[91,93],actual_fields:[39,41]},scope:"Independent cloud JS data/source/API/type-field/inverse checks. Reuses closed mathematical classifiers; no new proof, parser, native or fixture execution.",host:0,native:0,provider:0,ref:0};
};
