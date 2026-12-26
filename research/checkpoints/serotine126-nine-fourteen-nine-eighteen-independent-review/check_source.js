function reviewNineFourteenNineEighteen(I,U){
"use strict";
const checks=[], check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
const pin=s=>{const p=U.pin(s);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
const samePin=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===(q.git_blob||q.git_blob_sha1);
const decls=t=>Array.from(t.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_']+)/gm)).map((m,i,a)=>{
 const limit=a[i+1]?.index??t.length;
 const section=t.slice(m.index,limit), cut=section.search(/^#print axioms|^end\s+/m);
 const whole=cut<0?section:section.slice(0,cut), assignment=whole.indexOf(":=");
 return {name:m[3],private:!!m[1],kind:m[2],whole,raw:whole.slice(m[0].length,assignment),header:whole.slice(0,assignment),body:whole.slice(assignment+2)};
});
const balance=t=>{
 const opens="([{",closes=")]}",stack=[];
 for(let n=0;n<t.length;n++){const c=t[n],a=opens.indexOf(c),b=closes.indexOf(c);
 if(a>=0)stack.push({c,index:n});else if(b>=0){if(stack.at(-1)?.c!==opens[b])return{balanced:false,index:n,stack};stack.pop();}}
 return{balanced:stack.length===0,remaining:stack};
};
const callers=raw=>{
 let i=0,args=[];while(i<raw.length){while(/\s/.test(raw[i]||"")&&i<raw.length)i++;
 if(raw[i]!== "(")break;const start=++i;let depth=1;for(;i<raw.length&&depth;i++){if(raw[i]==="(")depth++;if(raw[i]===")")depth--;}
 const group=raw.slice(start,i-1),colon=group.indexOf(":");if(colon<0)throw Error("missing binder colon");
 args.push(...group.slice(0,colon).trim().split(/\s+/));}
 return{args,result:raw.slice(i).trim()};
};
const occurrences=(s,x)=>s.split(x).length-1;
const module="P196.Actual196NongrowthAdjacency.NineFourteenNineEighteenIncomingProfile";
const names=["actual196_nine_fourteen_nine_incoming_profile","actual196_nine_fourteen_eighteen_incoming_profile"],fqns=names.map(n=>module+"."+n);
const expectedArgs=["k","W","d","hk","hc","hW","h0","h1","h2"];
const source=I.source.content,audit=I.audit.content,ds=decls(source),pub=ds.filter(d=>!d.private);
const api=JSON.parse(I.documents["API_BINDINGS.json"].content);
const reuse=JSON.parse(I.documents["REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
const assembly=JSON.parse(I.documents["SOURCE_ASSEMBLY.json"].content);
const author=JSON.parse(I.documents["AUTHOR_INPUTS.json"].content);
const checkpoint=JSON.parse(I.documents["CHECKPOINT.json"].content);
const body=n=>ds.find(x=>x.name===n)?.body||"";
const raw=n=>ds.find(x=>x.name===n)?.raw||"";
check("identity.paired_source_origin",I.source.commit===I.identity.pair&&I.source.commit==="926c6fc839ed1b561cfbad25bf10e7b737224098",I.source.commit);
check("identity.paired_audit_origin",I.audit.commit===I.source.commit,I.audit.commit);
for(const [role,rec] of Object.entries({source:I.source,audit:I.audit})){
 const actual=pin(rec.content);
 check(role+".complete_pin",samePin(actual,rec.pin),actual);
 check(role+".documentary_pin",samePin(actual,api[role]),api[role]);
 check(role+".author_input_bytes",rec.content===author[role].content,{bytes:actual.bytes});
}
check("source.expected_pin",samePin(pin(source),{bytes:20674,sha256:"965bf68a790f41ec411eac684bfbe84025aa5b58b1a7899dce24d36f10482cbe",git_blob:"5a6d1bd541f4eb49121d666301b5c9cfffe722d9"}),pin(source));
check("audit.expected_pin",samePin(pin(audit),{bytes:3214,sha256:"d2460739176a5394ec62c6ebbe27dd3abf89964fd073a144577ef880c2088748",git_blob:"47440ffcb7f4b0d2d989a1232cb64f7fcc0be8e6"}),pin(audit));
const st=I.pair_trees;
check("tree.pair_commit",st.pair_commit.sha===I.identity.pair&&st.pair_commit.tree.sha===st.pair_root.sha,st.pair_commit.tree);
for(const [a,path,b] of [["pair_root","research","pair_research"],["pair_research","checkpoints","pair_checkpoints"],["pair_checkpoints",I.identity.prefix.split("/").at(-1),"pair_packet"],["pair_packet","sources","pair_sources"]]){
 check("tree.edge."+path,st[a].tree.some(e=>e.path===path&&e.type==="tree"&&e.sha===st[b].sha),{parent:st[a].sha,path,child:st[b].sha});
}
for(const [role,rec] of Object.entries({source:I.source,audit:I.audit})){
 const e=st.pair_sources.tree.find(x=>x.path===rec.path.split("/").at(-1));
 check("tree.file."+role,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===pin(rec.content).git_blob&&e.size===pin(rec.content).bytes,e);
}
check("tree.sources_exact_two",st.pair_sources.tree.length===2&&!st.pair_sources.truncated,{entries:st.pair_sources.tree.length});
check("tree.final_source_unchanged",I.documentation_directory.some(e=>e.name==="sources"&&e.sha===st.pair_sources.sha),st.pair_sources.sha);
for(const [name,doc] of Object.entries(I.documents)){
 check("document.hash."+name,samePin(pin(doc.content),doc.pin)&&pin(doc.content).git_blob===doc.reported_git,pin(doc.content));
 const e=I.documentation_directory.find(x=>x.name===name);
 check("document.path."+name,!!e&&e.path===doc.path&&e.sha===pin(doc.content).git_blob&&e.size===pin(doc.content).bytes&&doc.commit===I.identity.final,{commit:doc.commit,path:doc.path,git:e?.sha});
}
check("documents.complete_count",Object.keys(I.documents).length===17,{count:Object.keys(I.documents).length});
check("source.imports",JSON.stringify([...source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]),{direct_imports:["P196.Foundations.LychrelDigitSums"]});
check("audit.import",JSON.stringify([...audit.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify([module]),module);
check("namespace.exact",source.includes("namespace "+module+"\n")&&source.trimEnd().endsWith("end "+module),module);
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
 check("source.option."+option,source.includes("set_option "+option+"\n")&&audit.includes("set_option "+option+"\n"),option);
}
check("source.no_trust_bypass",!/\b(sorry|admit|unsafe|native_decide|run_tac|axiom)\b/.test(source),{lexical_scan_only:true});
check("audit.no_trust_bypass",!/\b(sorry|admit|unsafe|native_decide|run_tac|axiom)\b/.test(audit),{lexical_scan_only:true});
check("declarations.exact_counts",ds.length===23&&ds.filter(x=>x.private).length===21&&pub.length===2,{total:ds.length,private:ds.filter(x=>x.private).length,public:pub.length});
check("declarations.public_order",JSON.stringify(pub.map(x=>x.name))===JSON.stringify(names),pub.map(x=>x.name));
for(const d of ds)check("header.delimiters."+d.name,balance(d.header).balanced,balance(d.header));
check("assembly.exact_whole_source",assembly.ordered_blocks.map(x=>x.content).join("")===source&&assembly.exact_concatenation===true,pin(source));
check("assembly.source_pin",samePin(pin(source),assembly.source_pin),assembly.source_pin);
const audits=Array.from(audit.matchAll(/^example\b/gm)).map((m,i,a)=>{
 const assignment=audit.indexOf(":=",m.index+m[0].length),end=a[i+1]?.index??audit.length;
 return{raw:audit.slice(m.index+m[0].length,assignment),body:audit.slice(assignment+2,end)};
});
check("audit.exact_two_examples",audits.length===2,{count:audits.length});
const sourcePrints=[...source.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
const auditPrints=[...audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
check("source.print_resolution",JSON.stringify(sourcePrints.map(x=>x.includes(".")?x:module+"."+x))===JSON.stringify(fqns),{literal:sourcePrints,resolved:fqns});
check("audit.print_order",JSON.stringify(auditPrints)===JSON.stringify(fqns),auditPrints);
const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{}};
for(let i=0;i<2;i++){
 const d=pub[i],a=audits[i],f=fqns[i],parsed=callers(d.raw),aparsed=callers(a.raw);
 check("api.raw_equality."+i,d.raw===a.raw,pin(d.raw));
 check("api.trimmed_equality."+i,d.raw.trim()===a.raw.trim(),pin(d.raw.trim()));
 check("api.raw_size."+i,pin(d.raw).bytes===[1493,868][i],pin(d.raw));
 check("api.trimmed_size."+i,pin(d.raw.trim()).bytes===[1487,862][i],pin(d.raw.trim()));
 check("api.audit_delimiters."+i,balance(a.raw).balanced,balance(a.raw));
 check("api.caller_order."+i,JSON.stringify(parsed.args)===JSON.stringify(expectedArgs)&&JSON.stringify(aparsed.args)===JSON.stringify(expectedArgs),parsed.args);
 check("api.exact_application."+i,a.body.startsWith(" by\n  exact "+f+" "+expectedArgs.join(" ")+"\n"),a.body.slice(0,a.body.indexOf("\n#print")));
 check("api.canonical_clock_guard."+i,d.raw.includes("(hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)"),"positive time and actual canonical width>=4");
 check("api.third_guard."+i,d.raw.includes("(h2 : columnSum d W 2 = "+[9,18][i]+")"),[9,18][i]);
 for(const field of ["full_public_types","full_expanded_types"])check("api.documentary."+field+"."+i,api[field][f]===d.raw.trim(),pin(api[field][f]));
 for(const field of ["raw_public_types","raw_expanded_types"])check("api.documentary."+field+"."+i,api[field][f]===d.raw,pin(api[field][f]));
 check("api.documentary_callers."+i,JSON.stringify(api.argument_order[f])===JSON.stringify(expectedArgs)&&api.explicit_argument_counts[f]===9,api.argument_order[f]);
 check("public.single_actual_predecessor."+i,occurrences(d.body,"actual_predecessor k W d hk hc hW5")===1,{calls:occurrences(d.body,"actual_predecessor k W d hk hc hW5")});
 check("public.same_full_join."+i,d.raw.includes("Canonical (orbit 196 (k-1)) r L")&&d.raw.includes("Admissible L (columnSum r L)")&&d.raw.includes("nextWidth (columnSum r L) L = W")&&d.raw.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i)"),"same r,L, predecessor time, admissibility, width and all-column join");
 check("public.no_width_substitution."+i,!/\bsubst\b/.test(d.body),{new_public_proof_only:true});
 for(const j of [0,1,2])check("public.same_target_join."+i+"."+j,d.body.includes("(hcols "+j+" (by omega)).trans h"+j),"hcols at column "+j);
 maps.full_public_types[f]=d.raw.trim();maps.full_expanded_types[f]=a.raw.trim();
 maps.raw_public_types[f]=d.raw;maps.raw_expanded_types[f]=a.raw;
 maps.argument_order[f]=parsed.args;maps.explicit_argument_counts[f]=parsed.args.length;
}
check("api.declared_full2",api.explicit_imported_types===2&&JSON.stringify(api.endpoints)===JSON.stringify(fqns),api.explicit_imported_types);
const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","same_canonical_columns","actual_predecessor","ng_0_0_9","ng_0_1_14","growing_head_nine","growing_fourteen_second","five_nine_low_carry","ng_nine_with_wrap"];
check("donors.exact_inventory",JSON.stringify(reuse.literal_private_declarations.map(x=>x.name))===JSON.stringify(donorNames)&&reuse.literal_private_declaration_count===14,donorNames);
for(const k of Object.keys(I.dependencies)){
 const rec=I.dependencies[k],h=pin(rec.content);
 check("dependency.complete_hash."+k,samePin(h,rec.pin)&&h.git_blob===rec.reported_git,{commit:rec.commit,path:rec.path,...h});
 if(k!=="foundation"){
  const b=I.dependency_path_bindings[k];
  check("dependency.path."+k,b.success===true&&b.commit===rec.commit&&b.path===rec.path&&b.entry.sha===h.git_blob&&b.entry.size===h.bytes,{commit:b.commit,path:b.path,git:b.entry.sha});
 }
}
const donorRows=[];
for(const [i,name] of donorNames.entries()){
 const d=ds.find(x=>x.name===name),doc=reuse.literal_private_declarations.find(x=>x.name===name),key=i<13?"donor_0":"donor_1",dep=I.dependencies[key],old=decls(dep.content).find(x=>x.name===name);
 check("donor.literal_actual."+name,!!old&&d.whole===old.whole,pin(d.whole));
 check("donor.literal_documentary."+name,d.whole===doc.whole&&samePin(pin(d.whole),doc.pin),doc.pin);
 check("donor.origin."+name,doc.origin.commit===dep.commit&&doc.origin.path===dep.path&&samePin(pin(dep.content),doc.origin.source_pin),{source:dep.commit,path:dep.path});
 donorRows.push({name,origin:doc.origin,pin:pin(d.whole),status:"ACCEPTED_LITERAL_PRIVATE_REUSE"});
}
check("donor.NgCell_identity_across_sources",decls(I.dependencies.donor_0.content).find(x=>x.name==="NgCell").whole===decls(I.dependencies.donor_1.content).find(x=>x.name==="NgCell").whole,"complete private definition bytes");
for(const n of reuse.new_declarations){
 const d=ds.find(x=>x.name===n.name);
 const finalBeforePrint=d?.name==="actual196_nine_fourteen_eighteen_incoming_profile"&&d.whole.endsWith("\n\n");
 const documentedSpan=finalBeforePrint?d.whole.slice(0,-1):d?.whole;
 check("new_declaration.documentary_pin."+n.name,!!d&&samePin(pin(documentedSpan),n.pin),{documented:n.pin,span_qualification:finalBeforePrint?"excludes the single separator newline immediately before #print":"complete extracted block"});
}
check("new_declarations.count",reuse.new_declarations.length===9&&reuse.new_scalar_names.length===3,{new:reuse.new_declarations.length,scalars:reuse.new_scalar_names});
const ri=JSON.parse(I.dependencies.returned_intake.content),fa=JSON.parse(I.dependencies.fourth_acceptance.content);
const rr=ri.accepted_modules.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile");
const fr=fa.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoFourthPredecessorProfile");
check("accepted.Returned.receipt",ri.status==="PASS"&&ri.checks_passed===291&&ri.checks_failed===0,{status:ri.status,passed:ri.checks_passed,failed:ri.checks_failed});
check("accepted.Returned.source",samePin(pin(I.dependencies.donor_0.content),rr.original_source),rr.original_source);
check("accepted.Returned.stages",rr.stage_receipts.length===3&&rr.stage_receipts.every(x=>x.status==="PASS")&&JSON.stringify(rr.stage_receipts.map(x=>x.name))===JSON.stringify(["02-compile","02-replay","02-audit"]),rr.stage_receipts);
check("accepted.Fourth.receipt",fa.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&fa.checks_passed===429&&fa.checks_failed===0,{status:fa.status,passed:fa.checks_passed,failed:fa.checks_failed});
check("accepted.Fourth.source",fr.source_sha256===pin(I.dependencies.donor_1.content).sha256&&fr.source_bytes===pin(I.dependencies.donor_1.content).bytes,{paired_origin:I.dependencies.donor_1.commit,original_source_packet_commit:fr.original_source_packet_commit,source_sha256:fr.source_sha256,source_bytes:fr.source_bytes});
check("accepted.Fourth.stages",fr.stage_receipts.length===3&&fr.stage_receipts.every(x=>x.status==="PASS")&&JSON.stringify(fr.stage_receipts.map(x=>x.name))===JSON.stringify(["01-compile","01-replay","01-audit"]),fr.stage_receipts);
check("accepted.Fourth.allowed_axioms",Object.values(fr.observed_axioms).every(xs=>JSON.stringify([...xs].sort())===JSON.stringify(["Classical.choice","Quot.sound","propext"].sort())),fr.observed_axioms);
const oldPublic=decls(I.dependencies.donor_0.content).find(x=>x.name==="actual196_returned_nine_fourteen_incoming_profile");
check("supplier.public_api_exact",oldPublic.raw===reuse.public_api_inspection.complete_public_type,pin(oldPublic.raw));
check("supplier.nonmatching_third_and_fourth",oldPublic.raw.includes("(h2 : columnSum d W 2 = 1+9*v)")&&oldPublic.raw.includes("(h3 : columnSum d W 3 = 2+9*w)")&&!source.includes("theorem actual196_returned_nine_fourteen_incoming_profile"),"accepted public endpoint not substituted for the new 9/18 targets");
check("supplier.no_public_proof_copy",reuse.public_api_inspection.accepted_public_theorem_copies===0&&reuse.old_scalar_or_proof_reruns===0,{copied_public_proofs:0,reruns:0});
for(const [name,block] of Object.entries(I.foundation_selected)){
 check("foundation.interface."+name,I.dependencies.foundation.content.includes(block),pin(block));
}
const nine=pub[0],eighteen=pub[1];
const nineClauses=["6 ≤ W","5 ≤ L","[4,17,4+5*z]","[0,0,1,z]","[0,1,0,0]","(L = 6 → z = 0)","[18,5+9*b,4+9*c]","[0,1,b,c]","[1,b,c,h]","(L = 5 → c = 0 ∧ h = b)","(L = 6 → h = c)","carry (columnSum r L) L = 0 ∧ L = W","carry (columnSum r L) L = 1 ∧ L+1 = W"];
for(const [i,s] of nineClauses.entries())check("nine.contract_clause."+i,nine.raw.includes(s),s);
const eighteenClauses=["5 ≤ W ∧ W ≠ 6","5 ≤ L","[4,17,8]","[0,0,1,0]","[0,1,0,1]","carry (columnSum r L) L = 0 ∧ L = W"];
for(const [i,s] of eighteenClauses.entries())check("eighteen.contract_clause."+i,eighteen.raw.includes(s),s);
check("eighteen.width5_not_removed",!eighteen.raw.includes("6 ≤ W")&&!eighteen.raw.includes("7 ≤ W")&&!eighteen.raw.includes("W ≠ 5"),"W>=5 and W!=6 only");
check("nine.current_width4_reflection",nine.body.includes("have hi : W-1-1 = 2 := by omega\n      rw [hi, h1, h2] at hs"),"columnSum_symmetric at target index1");
check("eighteen.current_width4_reflection",eighteen.body.includes("have hi : W-1-1 = 2 := by omega\n      rw [hi, h1, h2] at hs"),"columnSum_symmetric at target index1");
check("nine.current_width5_parity",nine.body.includes("change d 2 + d 2 = 9 at hcenter"),"odd center9 excludes target width5");
check("nine.NG_width6_identity",nine.body.includes("have hn : carry (columnSum r L) 3 = 0")&&nine.body.includes("exact hl3.symm.trans hn"),"typed carry3=z and carry3=0");
check("nine.G_width5_parity_and_carry",nine.body.includes("change r 2 + r 2 = 4+9*c at hcenter")&&nine.body.includes("exact ⟨hc0,hn.symm.trans hl2⟩"),"c=0 and reflected cut at index2 equals b");
check("nine.G_width6_identity",nine.body.includes("have hn : carry (columnSum r L) 3 = h")&&nine.body.includes("exact hn.symm.trans hl3"),"same carry3 gives h=c");
check("eighteen.width6_typed_contradiction",eighteen.body.includes("have hfalse : (0 : Nat) = 1 := hl3.symm.trans hn\n      cases hfalse"),"explicit same-index 0=1 elimination");
check("eighteen.G_elimination_same_row",eighteen.body.includes("growing_nine_fourteen_eighteen_impossible\n      (columnSum r L) L ha hL hg ht0 ht1 ht2"),"same r,L,ha and target joins");
check("local.NG9_keeps_wrap",body("nongrowing_nine_fourteen_nine_profile").includes("ng_nine_with_wrap\n    (p 2) (carry p 3) (carry p (L-3)) 1 (by decide)"),"accepted wrap at incoming low1");
check("local.NG18_new_scalar",body("nongrowing_nine_fourteen_eighteen_profile").includes("ng_one_zero_eighteen\n    (p 2) (carry p 3) (carry p (L-3))"),"actual third cell passed unchanged");
check("scalar.NG18_exact",raw("ng_one_zero_eighteen").includes("NgCell x 1 0 18 a b")&&raw("ng_one_zero_eighteen").includes("x = 8 ∧ a = 0 ∧ b = 1"),"new exact scalar statement");
check("scalar.G9_backward_and_output",raw("growing_nine_third").includes("(_hback : c = (x+d)/10)")&&raw("growing_nine_third").includes("(_hout : (x+b)%10 + (5+9*b+c)%10 = 9)")&&raw("growing_nine_third").includes("x = 4+9*c ∧ (x+b)/10 = c"),"correlated reflected quotient retained");
check("scalar.G9_constructs_two_conjuncts",body("growing_nine_third").includes("at _hback _hout ⊢ <;> constructor <;> omega"),"bit cases retain nontrivial x and quotient goals; source-only inspection");
check("scalar.G18_remainder_bound",body("growing_eighteen_third_impossible").includes("Nat.mod_lt (x+b) (by decide)")&&raw("growing_eighteen_third_impossible").includes("(hout : (x+b)%10 + (5+9*b+c)%10 = 18)"),"universal remainder <10 and bit-bounded delayed digit");
for(const n of ["growing_nine_fourteen_nine_profile","growing_nine_fourteen_eighteen_impossible"]){
 const b=body(n);
 check("local.growth_same_second."+n,b.includes("high_transition p L 1 ha (by omega)")&&b.includes("five_nine_low_carry (carry p (L-1)) 1 hb (by decide)"),"head/second actual reflected transition and low2 identity");
}
check("local.G9_same_third_quotient",body("growing_nine_fourteen_nine_profile").includes("(high_transition p L 2 ha (by omega)) he2.symm")&&body("growing_nine_fourteen_nine_profile").includes("exact ht.trans hquot"),"same high2 and low3 quotients");
check("current.no_native_claim",api.native_acceptance===false&&api.lean_parse_verified===false&&checkpoint.native_acceptance===false&&checkpoint.lean_parser_execution===false,"new source remains native pending");
check("current.author_results_attributed",checkpoint.current_author_checks.passed===113&&checkpoint.current_author_checks.failed===0,"113 author checks are not reviewer checks");
check("current.saved_diagnostic_only",author.scalar_result.assignments===304&&author.scalar_result.antecedents===9&&Array.isArray(author.scalar_result.failures)&&author.scalar_result.failures.length===0&&I.review_scope.prohibited_operations.scalar_enumerations===0,author.scalar_result);
check("current.operations_zero",Object.values(I.review_scope.prohibited_operations).every(x=>x===0),I.review_scope.prohibited_operations);
check("current.review_authorship_disclosed",I.review_scope.source_authorship.includes("R134")&&I.review_scope.prior_participation.includes("R126")&&I.review_scope.fourth_donor.includes("R134"),I.review_scope);
const failed=checks.filter(x=>x.status!=="PASS");
return{schema:"p196-r126-independent-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed_checks:failed,extracted_api:{module,endpoints:fqns,explicit_imported_types:2,direct_imports:["P196.Foundations.LychrelDigitSums"],...maps},literal_donors:donorRows,accepted_supplier_records:{returned:rr,fourth:fr},declarations:ds.map(d=>({name:d.name,private:d.private,kind:d.kind,pin:pin(d.whole),header_pin:pin(d.header)})),scope:{source_api_static_only:true,lean_parse_verified:false,native_acceptance:false,new_scalar_enumeration:false,accepted_proof_execution:false,original_endpoint_access:false,binary_access:false,ref_action:false}};
}
