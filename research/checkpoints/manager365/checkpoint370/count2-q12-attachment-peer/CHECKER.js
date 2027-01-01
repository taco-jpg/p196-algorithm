function reviewCountTwoAttachment(manifest, blobs, helperText) {
 const {H,P}=Function(helperText)(),checks=[];
 function auditCounts(body,P){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){
   if("([{".includes(t[j]))depth++;
   else if(")]}".includes(t[j]))depth--;
   else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}
  }
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
}
 const eq=(name,a,b)=>checks.push({name,passed:JSON.stringify(a)===JSON.stringify(b)});
 const ok=(name,x)=>checks.push({name,passed:x===true});
 const ids=Object.fromEntries(manifest.inputs.map(x=>[x.role,x.identity]));
 const text=k=>{const pin=ids[k]?.git_blob;if(!pin||typeof blobs[pin]!=="string")throw Error("missing "+k);return blobs[pin];},json=k=>JSON.parse(text(k));
 for(const x of manifest.inputs)eq("identity."+x.role,H.ident(text(x.role)),x.identity);
 eq("helper.exact",H.ident(helperText),ids.helpers);
 const complete=json("author_complete"),receipt=json("author_receipt");
 complete.members.forEach(m=>eq("author.member."+m.path,H.ident(m.body),m.identity));
 eq("author.member_count",complete.members.length,16);eq("author.receipt.complete",receipt.complete,ids.author_complete);
 const member=path=>{const m=complete.members.find(m=>m.path===path);if(!m)throw Error("member "+path);return m.body;};
 const s=member("SOURCE.lean"),a=JSON.parse(member("API.json")),pub=member("PUBLIC.lean"),full=member("FULL.lean"),gen=JSON.parse(member("GENERATOR.json")),inv=JSON.parse(member("INVERSE.json"));
 const report=JSON.parse(member("REPORT.json")),original=JSON.parse(member("DECISION.json")),initial=JSON.parse(member("history/INITIAL_REPORT.json"));
 const ps=text("parent_source"),pa=json("parent_api"),pf=text("parent_full"),gs=text("generic_source"),ga=json("generic_api"),gp=text("generic_public");
 const contracts=json("contracts"),math=json("math");
 eq("source.selected",H.ident(s),manifest.candidate);eq("source.api",a.source,H.ident(s));
 eq("api.public",a.public,H.ident(pub));eq("api.full",a.full,H.ident(full));
 eq("fresh.count",a.declarations.length,4);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of a.declarations){const f=P.apiDecl(s,d.name,a.source.git_blob);for(const k of fields)eq("fresh."+d.name+"."+k,d[k],f[k]);ok("fresh.exact_span."+d.name,s.slice(d.offset,d.offset+d.declaration.length)===d.declaration);}
 eq("fresh.review_contracts",contracts.fresh,a.declarations);
 const key=d=>d.owner+"|"+d.qualified,expected=pa.inherited_contract_refs.slice(),by=new Map(expected.map(x=>[key(x),x]));
 for(const d of pa.declarations){const r={owner:d.owner,qualified:d.qualified,record_identity:H.ident(JSON.stringify(d)),provider:"FF325_API"};expected.push(r);by.set(key(r),r);}
 let shared=0;
 for(const d of ga.declarations.concat(ga.used_contracts)){const r={owner:d.owner,qualified:d.qualified,record_identity:H.ident(JSON.stringify(d)),provider:"Q12_API"};if(by.has(key(r))){eq("shared52."+d.qualified,by.get(key(r)).record_identity,r.record_identity);shared++;}else{expected.push(r);by.set(key(r),r);}}
 eq("shared52.count",shared,52);eq("inherited.count",a.inherited_contract_refs.length,344);
 expected.forEach((r,i)=>eq("inherited.literal."+i+"."+r.qualified,a.inherited_contract_refs[i],r));
 eq("inherited.review",contracts.inherited_refs,a.inherited_contract_refs);
 eq("contracts.total",a.declarations.length+expected.length,348);eq("contracts.owners",new Set(a.declarations.concat(expected).map(d=>d.owner)).size,76);
 eq("provider_map",a.providers,{...pa.providers,FF325_API:H.ident(text("parent_api")),Q12_API:H.ident(text("generic_api"))});
 const parentComplete=json("parent_peer_complete");
 parentComplete.members.forEach(m=>eq("closed_parent.member."+m.path,H.ident(m.body),m.identity));
 const closedContracts=JSON.parse(parentComplete.members.find(m=>m.path==="CONTRACTS.json").body);
 const criticalExpected=[...new Map(closedContracts.critical_reused.concat(ga.declarations).map(d=>[key(d),d])).values()];
 eq("critical.count",contracts.critical_reused.length,21);
 criticalExpected.forEach((d,i)=>{eq("critical.literal."+d.qualified,contracts.critical_reused[i],d);eq("critical.reference."+d.qualified,by.get(key(d)).record_identity,H.ident(JSON.stringify(d)));});
 for(const [role,sourceRole,apiRole] of [["parent_peer","parent_source","parent_api"],["generic_peer","generic_source","generic_api"]]){const d=json(role);eq(role+".source",d.candidate.source,H.ident(text(sourceRole)));eq(role+".api",d.candidate.api,H.ident(text(apiRole)));eq(role+".status",d.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq(role+".source_findings",d.findings,[]);}
 eq("closed_parent.receipt",json("parent_peer_receipt").complete,ids.parent_peer_complete);
 eq("closed_parent.1603",[json("parent_peer").independent.passed,json("parent_peer").independent.total],[1603,1603]);
 eq("closed_generic.3668",[json("generic_peer").independent.core_passed,json("generic_peer").independent.core_total],[3668,3668]);
 const sourceImports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),sns=s.match(/^namespace (.+)$/m)[1];
 eq("source.imports",sourceImports,a.direct_imports.map(x=>x.module));
 for(const [owner,source,entry] of [[pa,ps,a.direct_imports[0]],[ga,gs,a.direct_imports[1]]]){eq("import.namespace."+entry.module,entry.namespace,source.match(/^namespace (.+)$/m)[1]);eq("import.module."+entry.module,entry.module,"P196."+owner.module);eq("import.owner."+entry.module,entry.source,H.ident(source));ok("import.opener."+entry.module,s.includes("\nopen "+entry.namespace+"\n"));}
 ok("namespace.end",s.trimEnd().endsWith("end "+sns));eq("namespace.own",a.module,sns);
 const ds=a.declarations,leaf=ds[0],local=ds[1],data=ds[2],endpoint=ds[3],oldEnd=pa.declarations[3];
 eq("original17.binders",endpoint.binders,oldEnd.binders);eq("original17.args",endpoint.args,oldEnd.args);eq("arities",[local.arity,endpoint.arity],[17,17]);
 eq("whole_parent_type",endpoint.type,"("+oldEnd.type+") ∧\n    "+data.name+" L W P a r u v q h p g b");
 ok("whole_parent_call_once",endpoint.body.split("have retained := "+oldEnd.name).length-1===1);
 ok("whole_parent_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 ok("leaf.old_first",leaf.body.startsWith(pa.declarations[0].name+" L W P a r u v q h p g s ∧\n"));
 const donor=ga.declarations.find(d=>d.name==="actual_earlier_seventeen_one_twelve_bands");
 eq("generic19.arity",donor.arity,19);eq("generic19.record",contracts.critical_reused.find(d=>key(d)===key(donor)),donor);
 ok("generic19.call_once",local.body.split("exact actual_earlier_seventeen_one_twelve_bands").length-1===1);
 ok("generic20.not_called",!/\bearlier_q_one_backward_seventeen_one_twelve_bands\b/.test(P.scanLean(s)));
 const def=name=>contracts.critical_reused.find(d=>d.name===name);
 ok("projection.known_previous",pa.declarations[0].body.startsWith("KappaZeroCountTwoSeventeenOnePreviousAt L W P a r u v q h p g s ∧"));
 ok("projection.previous_excluded",def("KappaZeroCountTwoSeventeenOnePreviousAt").body.startsWith("KappaZeroCountTwoEightOneExcludedAt L W P a r u v q h p g s ∧"));
 ok("projection.excluded_backward",def("KappaZeroCountTwoEightOneExcludedAt").body.startsWith("KappaZeroCountTwoBackwardPhaseAt L W P a r u v q h p g s ∧"));
 ok("projection.boundary",def("KappaZeroCountTwoBackwardPhaseAt").body.includes("EarlierQOnePreviousHistoryAt L W P a r u v q h p g (s - 6) ∧\n  EarlierQOneBackwardBoundaryAt L W P a r u v q h p g (s - 6) ∧"));
 ok("projection.lower",def("EarlierQOneBackwardBoundaryAt").body.startsWith("7 ≤ w ∧"));
 ok("projection.physical",def("KappaZeroCountTwoSeventeenOnePreviousAt").body.includes("(q (s - 8) = 1 →\n    EarlierSeventeenOnePreviousPhysicalAt L W P a r u v q h p g (s - 6))"));
 ok("projection.room",def("ActualAGrowingWindow").body.startsWith("0 < s ∧ s + 1 < L ∧ W = L + 1 ∧"));
 const localAnchors=["refine ⟨known, ?_⟩","intro earlierOne qTwelve","have base := known.1.1.1","have lower : 7 ≤ s - 6 := base.2.2.1.1","have physical := known.1.2 earlierOne","have eIndex : s - 6 - 3 = s - 9 := by omega","have tIndex : s - 6 - 4 = s - 10 := by omega","L W P a r u v q h p g (s - 6) system lower (by omega) physical","(by simpa only [eIndex] using atE)","(by simpa only [tIndex] using atT)","(by simpa only [eIndex] using qTwelve)"];
 localAnchors.forEach((x,i)=>ok("local.actual_supply."+i,local.body.includes(x)));
 const endAnchors=["supplied.2 count positive bounded walk eighteen","have known := profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero","intro countTwo","have exactEntry := known.2.2 countTwo","have base := exactEntry.2.1.1.1","have lower : 7 ≤ i + 2 * count - 6 := base.2.2.1.1","have lastA := incoming.1.1.2.2.1","have room := lastA.2.1","have eBefore : i + 2 * count - 12 < k := by omega","have tBefore : i + 2 * count - 13 < k := by omega","have eIndex : 3 + (i + 2 * count - 12) = i + 2 * count - 9 := by omega","have tIndex : 3 + (i + 2 * count - 13) = i + 2 * count - 10 := by omega","have atE := before (i + 2 * count - 12) eBefore","have atT := before (i + 2 * count - 13) tBefore","refine ⟨exactEntry.1, ?_⟩","(i + 2 * count) old.1.1.1 room exactEntry.2 atE atT"];
 endAnchors.forEach((x,i)=>ok("original.actual_supply."+i,endpoint.body.includes(x)));
 for(const [a,b]of[["have lower :","have atE :="],["have eIndex :","have atE :="],["have tIndex :","have atT :="],["have room :=","exact actual_count_two_"]])ok("source.order."+a,endpoint.body.indexOf(a)<endpoint.body.indexOf(b));
 function patch(text,spans){let out=text;for(const r of spans.slice().sort((a,b)=>b.offset-a.offset)){if(out.slice(r.offset,r.offset+r.before.length)!==r.before)throw Error("inverse span");out=out.slice(0,r.offset)+r.after+out.slice(r.offset+r.before.length);}return out;}
 for(const [name,before,after,x]of[["data",pa.declarations[2].declaration,data.declaration,inv.data_adapter],["header",oldEnd.header,endpoint.header,inv.endpoint_header]]){eq("inverse."+name+".before",H.ident(before),x.before);eq("inverse."+name+".after",H.ident(after),x.after);eq("inverse."+name+".forward",patch(before,x.spans),after);eq("inverse."+name+".reverse",patch(after,x.reverse_spans),before);}
 eq("public.generator",gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+gen.public_suffix_queries.join("\n")+"\n",pub);
 eq("full.generator",gen.full_prefix+pf+gen.full_middle+gen.full_suffix,full);
 eq("full.inverse",full.slice(inv.full_audit.prefix.length,full.length-inv.full_audit.suffix.length),pf);
 const pb=P.assertionBlocks(pub),fb=P.assertionBlocks(full),ob=P.assertionBlocks(pf),gb=P.assertionBlocks(gp);
 eq("full.inherited_assertions",fb.slice(0,ob.length),ob);eq("full.generic_assertions",fb.slice(ob.length,ob.length+gb.length),gb);eq("full.own_assertions",fb.slice(ob.length+gb.length),pb);
 ds.filter(d=>!d.header.startsWith("private ")).forEach((d,i)=>eq("public.complete."+d.name,pb[i],P.publicExample(d)));
 ga.declarations.filter(d=>!d.header.startsWith("private ")).forEach((d,i)=>eq("generic.complete."+d.name,gb[i],P.publicExample(d)));
 eq("public.counts",auditCounts(pub,P),{assertions:3,arguments:41,terminal:2,recursive:0,constructor:0,complete_bodies:2});
 eq("full.counts",auditCounts(full,P),{assertions:688,arguments:7862,terminal:390,recursive:5,constructor:1,complete_bodies:396});
 function header(body){let active=true,leading=0,late=0;for(const l of P.scanLean(body).split("\n")){if(!l.trim())continue;if(/^import\s/.test(l)){if(active)leading++;else late++;}else active=false;}return {leading,late};}
 for(const [label,body,count]of[["source",s,2],["public",pub,1],["full",full,114]]){eq(label+".header",header(body),{leading:count,late:0});ok(label+".autoImplicit",/^set_option autoImplicit false$/m.test(body));ok(label+".async",/^set_option Elab\.async false$/m.test(body));ok(label+".no_unchecked",!/\b(?:sorry|admit|axiom|by_contra|unsafe|native_decide)\b/.test(P.scanLean(body)));}
 ok("public.namespace_before_first",pub.indexOf("open "+sns+"\n")<pub.indexOf("\nexample "));
 const queries=t=>[...P.scanLean(t).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("full.all_queries",queries(full),queries(pf).concat(queries(gp),queries(pub)));
 eq("query.counts",[queries(pf).length,new Set(queries(pf)).size,queries(full).length,new Set(queries(full)).size],[1077,678,1084,685]);
 const clarified=json("clarified_decision"),correction=json("count_clarification"),changed=JSON.parse(JSON.stringify(original));
 changed.checks.total=228;changed.checks.total_contracts=348;
 eq("count.exact_additive_correction",clarified,changed);eq("count.original_preserved",original.checks.total,348);eq("count.selected_report",[report.passed,report.total],[228,228]);
 eq("count.clarification.old",correction.original_decision,H.ident(member("DECISION.json")));eq("count.clarification.new",correction.clarified_decision,ids.clarified_decision);
 eq("count.author_report_identity",correction.authority.report,H.ident(member("REPORT.json")));
 eq("initial.report_counts",[initial.passed,initial.total],[223,225]);eq("initial.failures",initial.failures.map(x=>x.id),["full.query_count","full.unique_queries"]);
 const reproduced=json("author_reproduction");eq("author.selected_reproduction",reproduced.selected.report,H.ident(member("REPORT.json")));eq("author.initial_reproduction",reproduced.initial.report,H.ident(member("history/INITIAL_REPORT.json")));eq("author.reproduced_selected",reproduced.selected.byte_exact,true);eq("author.reproduced_initial",reproduced.initial.byte_exact,true);
 eq("review.topic_count",math.topics.length,25);eq("review.source",math.source,H.ident(s));eq("review.no_source_findings",math.source_findings,[]);
 for(const [name,obj]of[["manifest",manifest],["api",a],["contracts",contracts],["math",math]])for(const k of ["native","lean","host","provider","ref","enumeration"]){ok("execution.required."+name+"."+k,Object.prototype.hasOwnProperty.call(obj.execution,k));eq("execution.zero."+name+"."+k,obj.execution[k],0);}
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-count2-q12-attachment-independent-report-v1",status:failed.length?"FAIL_SOURCE_DATA_CHECKS":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",source:a.source,passed:checks.length-failed.length,total:checks.length,failed,checks,counts:{fresh:4,inherited:344,total_contracts:348,owners:76,shared_generic:52,public:[3,41,2],full:[688,7862,396],terminal_subset:390,topics:25,inputs:manifest.inputs.length},resolved_metadata_finding:ids.count_clarification,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0},qualification:"Whole-source/API/identity/contract/audit checks. The closed ff325 and3998 mathematical proofs are reused. No Lean elaboration or native admission."};
}