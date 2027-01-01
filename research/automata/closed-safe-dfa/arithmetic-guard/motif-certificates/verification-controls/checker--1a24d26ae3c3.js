function checkCarryBudget(I) {
 const W=I.documents,H=I.textPin,J=k=>JSON.parse(W[k].raw),C=[],F=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),norm=s=>s.replace(/\s+/g,""),pin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,ck=(n,b)=>{C.push({name:n,pass:!!b});if(!b)F.push({name:n});},imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 for(const[k,w]of Object.entries(W))ck("whole Git identity "+k,pin(H(w.raw),w.pin));
 const A=J("API"),B=J("current_binding"),DD=J("declarations"),T=J("types"),K=J("contracts"),SDK=J("sdk"),G=J("closure"),P=J("actual124"),CTX=J("current1029"),R=J("parent_peer"),PA=J("parent_API"),N=J("addition"),PROV=J("provenance"),S=W.source.raw,D=W.driver.raw;
 ck("external source exact API",A.whole_source_utf8===S&&pin(A.subject.source,W.source.pin));
 ck("external driver exact API",A.complete_public_type_driver.whole_utf8===D&&pin(A.subject.driver,W.driver.pin));
 ck("sodium-qed source credit retained",A.ownership.mathematical_source_author==="sodium-qed"&&PROV.external_author==="sodium-qed"&&PROV.source_mutations===0&&PROV.driver_mutations===0);
 ck("provenance source and driver exact",pin(PROV.source,W.source.pin)&&pin(PROV.driver,W.driver.pin));
 ck("external whole issue body hash",pin(H(PROV.issue_comment.whole_body),PROV.issue_comment.body_identity));
 ck("one original parent import",eq(imports(S),["P196.OriginalMotifPortBalance"]));
 ck("driver imports exact own module",eq(imports(D),[A.subject.module]));
 ck("no forbidden own proof extension",!/^\s*(?:axiom|opaque|unsafe)\b/m.test(S)&&!/[\s(](?:sorry|admit|native_decide)\b/.test(S));
 const parsed=[...S.matchAll(/^(private\s+)?(def|theorem|lemma|structure|inductive)\s+([^\s:(]+)/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1]}));
 ck("thirteen exact declarations",parsed.length===13&&eq(parsed,DD.declarations.map(r=>({name:r.name,kind:r.kind,private:r.private}))));
 ck("complete API declaration rows",eq(A.own_declarations,DD.declarations));
 ck("two private only",DD.declarations.filter(r=>r.private).length===2);
 for(const r of DD.declarations){
  ck(r.name+" own complete slice",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.name+" own source hash",pin(r.source,W.source.pin));
  ck(r.name+" exact header",pin(H(r.full_header),r.header_identity));
  ck(r.name+" exact complete body",pin(H(r.full_declaration),r.declaration_identity));
  ck(r.name+" namespace exact",r.qualified_name===A.subject.namespace+"."+r.name);
 }
 ck("eleven full imported types",T.types.length===11&&A.public_types.length===11);
 ck("exact complete type table",eq(T.types,A.public_types));
 for(const r of T.types){
  const decl=DD.declarations.find(d=>d.qualified_name===r.qualified_name);
  ck(r.name+" correct public owner",decl&&!decl.private&&pin(r.source,W.source.pin)&&pin(r.driver,W.driver.pin));
  ck(r.name+" full source header",decl&&r.full_header===decl.full_header);
  ck(r.name+" full own declaration",decl&&r.full_declaration===decl.full_declaration&&S.slice(r.source_declaration_start_utf16,r.source_declaration_end_utf16)===r.full_declaration);
  ck(r.name+" exact driver span",D.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
  ck(r.name+" full imported assignment",norm(r.full_imported_example)===norm("example : "+r.complete_imported_type+" := @"+r.qualified_name));
  ck(r.name+" driver example hash",pin(H(r.full_imported_example),r.example_identity));
  const h=r.full_header.replace(/^(?:theorem|def)\s+\S+\s*/,"");let depth=0,at=-1;
  for(let j=0;j<h.length;j++){if("({[".includes(h[j]))depth++;if(")}]".includes(h[j]))depth--;if(h[j]===":"&&depth===0){at=j;break;}}
  const bind=h.slice(0,at).trim(),con=h.slice(at+1).trim(),derived=bind?"∀ "+bind+", "+con:con;
  ck(r.name+" complete quantified source type",at>=0&&norm(derived)===norm(r.complete_source_type));
  if(r.name==="prefixSum")ck("prefixSum nondependent Pi arrow identity",norm(r.complete_source_type)==="∀(a:Nat→Nat),Nat→Nat"&&norm(r.complete_imported_type)==="(Nat→Nat)→Nat→Nat");
  else ck(r.name+" unchanged full imported type",norm(r.complete_source_type)===norm(r.complete_imported_type));
 }
 const sa=audits(S).map(s=>s.includes(".")?s:A.subject.namespace+"."+s),da=audits(D);
 ck("eight source audits normalize exactly",sa.length===8&&eq(sa,A.ordered_audits));
 ck("eight driver audits exact",eq(da,A.ordered_audits)&&eq(T.ordered_qualified_audits,A.ordered_audits));
 ck("public audit order matches declarations",eq(A.ordered_audits,DD.declarations.filter(r=>!r.private&&r.kind==="theorem").map(r=>r.qualified_name)));
 ck("ten current supplier contracts",K.contracts.length===10&&K.whole_sources.length===4);
 for(const r of K.contracts){const w=K.whole_sources.find(w=>pin(w.source,r.source));ck(r.qualified_name+" complete supplier source span",w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.qualified_name+" complete supplier header hash",pin(H(r.full_header),r.header_identity));ck(r.qualified_name+" complete supplier declaration hash",pin(H(r.full_declaration),r.declaration_identity));const n=G.nodes.find(n=>n.module===r.module);ck(r.qualified_name+" current closure source",n&&pin(n.source,r.source));}
 for(const w of K.whole_sources)ck(w.module+" full supplier source hash",pin(H(w.full_source_utf8),w.source));
 ck("fourteen exact SDK contracts",SDK.contracts.length===14&&SDK.whole_sources.length===5);
 for(const r of SDK.contracts){const w=SDK.whole_sources.find(w=>pin(w.source,r.source));ck(r.qualified_name+" exact SDK source span",w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.qualified_name+" SDK header hash",pin(H(r.full_header),r.header_identity));ck(r.qualified_name+" SDK body hash",pin(H(r.full_declaration),r.declaration_identity));ck(r.qualified_name+" official Lean4.19 reference",/lean4.*v4\.19\.0|v4\.19\.0.*lean4/.test(r.url??r.official_url??""));}
 for(const w of SDK.whole_sources)ck("complete SDK source "+w.source.git_blob,pin(H(w.full_source_utf8),w.source));
 ck("current source-only graph counts",G.nodes.length===15&&G.counts.qualified_providers===13&&G.counts.pending_parents===1&&G.counts.own_pending===1);
 const expectedEdges=[],expectedStd=[];
 for(const n of G.nodes){ck(n.module+" full graph source identity",pin(H(n.full_source_utf8),n.source));ck(n.module+" exact direct imports",eq(imports(n.full_source_utf8),n.imports));
  for(const q of n.imports)(q.startsWith("P196.")?expectedEdges:expectedStd).push({from:n.module,to:q});
  const p=P.providers.find(p=>p.module===n.module);
  if(p){ck(n.module+" exact current124 source/object",pin(p.source,n.source)&&pin(p.object,n.object));}
  else{ck(n.module+" only permitted pending",["P196.OriginalMotifPortBalance",A.subject.module].includes(n.module)&&n.object===null);}
 }
 const sortE=e=>e.map(x=>x.from+"->"+x.to).sort();ck("every project edge exact",eq(sortE(expectedEdges),sortE(G.edges)));ck("every SDK edge exact",eq(sortE(expectedStd),sortE(G.standard_edges)));
 ck("topology complete unique",G.topological_order.length===15&&new Set(G.topological_order).size===15);
 for(const e of G.edges)ck(e.from+" after "+e.to,G.topological_order.indexOf(e.to)>=0&&G.topological_order.indexOf(e.to)<G.topological_order.indexOf(e.from));
 ck("Root124 authority table count",P.providers.length===124&&CTX.count===1029);
 ck("external subject is fresh",!CTX.excluded_source_ids.includes(W.source.pin.git_blob));
 ck("parent fresh repair is unconsumed",!CTX.excluded_source_ids.includes(W.parent_source.pin.git_blob));
 ck("old measured parent is consumed",CTX.excluded_source_ids.includes(B.historical_parent_snapshot.source.git_blob));
 ck("fresh exact parent source/API/peer",pin(B.current_parent.source,W.parent_source.pin)&&pin(B.current_parent.API,W.parent_API.pin)&&pin(B.current_parent.distinct_peer,W.parent_peer.pin));
 ck("exact own tuple in additive qualification",pin(B.subject.source,W.source.pin)&&pin(B.subject.driver,W.driver.pin)&&pin(B.subject.API,W.API.pin));
 ck("fresh parent peer is closed",R.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&R.findings.length===0);
 ck("parent peer tuple exact",pin(R.subject.source,B.current_parent.source)&&pin(R.subject.driver,B.current_parent.driver)&&pin(R.subject.API,B.current_parent.API));
 ck("exact current parent source whole API",(PA.subject.full_source_utf8??PA.whole_source_utf8)===W.parent_source.raw&&pin(PA.subject.source,B.current_parent.source));
 ck("authoritative contract and closure documents",pin(B.current_project_contracts,W.contracts.pin)&&pin(B.current_complete_closure,W.closure.pin));
 for(const[k,oldk,newk]of [["contracts_inverse","old_contracts","contracts"],["closure_inverse","old_closure","closure"]]){const V=J(k);ck(k+" full old bytes",V.before_whole_utf8===W[oldk].raw&&pin(V.before,W[oldk].pin));ck(k+" full current bytes",V.after_whole_utf8===W[newk].raw&&pin(V.after,W[newk].pin));ck(k+" forward hash",pin(H(V.after_whole_utf8),V.after));ck(k+" inverse hash",pin(H(V.before_whole_utf8),V.before));}
 for(const r of N.regions){ck("whole addition "+r.name,r.before===""&&pin(H(r.after),r.after_identity)&&(r.after===S||r.after===D));}
 ck("local carry threshold proof uses exact transition projections",S.includes("have hlo := congrArg State.low he.2.2.2.2")&&S.includes("change t.low = (q + s.low) / 10 at hlo"));
 ck("same complete original path ports retained",S.includes("ys.sum + 9 * c + t.low + s.high + portDelay t")&&S.includes("2 * xs.sum + s.low + t.high + portDelay s"));
 ck("prefix bound and exact loop reused",S.includes("path_charge_budget e.prefixPath")&&S.includes("path_charge_budget e.loop hp"));
 ck("bridge sum cancellation explicit",S.includes("congrArg (fun xs : List Nat => xs.sum) e.bridge_layout"));
 ck("full Frame return explicit",T.types.filter(r=>r.name.startsWith("returning_cycle")).every(r=>r.full_header.includes("(hr : f p = f 0)")));
 ck("no-nine premise remains bounded",T.types.find(r=>r.name==="returning_cycle_no_nine_balance").full_header.includes("(hn : ∀ j, j < p → 9 ∉ (f j).motif)"));
 return {schema:"P196_ORIGINAL_MOTIF_CARRY_BUDGET_FRONTIER_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,findings:F,checks:C,scope:"Independent pure static whole source/type/contract/closure/current-parent comparison. No source, type, provider, helper, kernel or native execution."};
}
