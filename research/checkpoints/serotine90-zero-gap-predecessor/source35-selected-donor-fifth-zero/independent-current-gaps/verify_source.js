"use strict";
function verifySource35FifthZeroPeer(I){
 const U=Function(I.byte_utility.raw+"\nreturn P196RawDataBytes;")(),checks=[],cache=new Map();
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const id=s=>{if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
 const match=(s,p)=>{const r=id(s);return r.computed_git_blob===(p.git_blob||p.computed_git_blob)&&(p.bytes===undefined||r.bytes===p.bytes)&&(p.sha256===undefined||r.sha256===p.sha256);};
 const count=(s,x)=>s.split(x).length-1;
 const imports=s=>Array.from(s.matchAll(/^import\s+([^\n\r]+)/gm),m=>m[1].trim()).flatMap(x=>x.split(/\s+/));
 const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);return a<0||b<0?null:s.slice(a,b);};
 const args=h=>{let s=h.replace(/^theorem\s+\S+/,""),p=0,out=[];while(p<s.length){while(p<s.length&&/\s/.test(s[p]))p++;if(s[p]!=="(")break;let d=1,j=p+1;for(;j<s.length&&d;j++){if(s[j]==="(")d++;else if(s[j]===")")d--;}if(d)return null;let b=s.slice(p+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));p=j;}return out;};
 check("independent schema",I.schema==="p196-source35-fifth-zero-independent-input-v1"&&I.reviewer==="/root/current_gaps");
 check("utility fixed",id(I.byte_utility.raw).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
 const fixed={index:"abcf7aa5220e3c857218e71bf910a65d6a3b5922",input:"de3e1e0b568f3bd6609eb2bf8d8a7c5adefc5351",verifier:"74e872aaec46d3a936c48723e0bb65fb2e8807a7",checks:"e5f63192b88f7b286e90d8ae41fe11eedb418ed8"};
 for(const [k,p]of Object.entries(fixed))check("author exact "+k,match(I.author[k].raw,I.author[k])&&id(I.author[k].raw).computed_git_blob===p);
 const A=JSON.parse(I.author.input.raw),idx=JSON.parse(I.author.index.raw),ac=JSON.parse(I.author.checks.raw),E=I.expected,F=A.files;
 const api=JSON.parse(F.api.content),types=JSON.parse(F.types.content),graph=JSON.parse(F.closure.content),contract=JSON.parse(F.contract.content),inv=A.complete_inverse;
 const source=F.source.content,audit=F.audit.content,parent=A.parent.source,supplier=A.selected_supplier.source;
 const name="source35_selected_nongrowing_donor_fifth_parameter_zero",parentName="source35_selected_nongrowing_donor_fifth_context_incoming_nine",supplierName="actual196_five_two_seven_nine_fifth_exact_nine";
 const module="P196.Actual196NongrowthAdjacency.ZeroGapSource35SelectedDonorFifthZero",parentModule="P196.Actual196NongrowthAdjacency.ZeroGapSource35FourteenParentFifthContext",supplierModule="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine";
 check("author213 PASS",ac.status==="PASS"&&ac.check_count===213&&ac.passed===213&&ac.failed===0&&ac.checks.every(x=>x.pass));
 const rep=I.author.reproduction;
 check("author213 exact once",rep.exact===true&&rep.executions===1&&rep.passed===213&&rep.failed===0&&rep.native===false&&match(I.author.checks.raw,rep.identity));
 check("parent independent318 exact index",match(I.reviewed_parent.raw,I.reviewed_parent)&&id(I.reviewed_parent.raw).computed_git_blob==="458410eab6755b8d7025c20a0b7b9bec691bfb53");
 const parentReview=JSON.parse(I.reviewed_parent.raw);
 check("parent318 no correction",parentReview.status==="PASS_SOURCE_ONLY_NO_CORRECTION"&&parentReview.evidence.passed===318&&parentReview.evidence.failed===0);
 check("seven complete artifact files",Object.keys(F).length===7);
 for(const [k,f]of Object.entries(F)){
   check("whole artifact identity "+k,match(f.content,f));
   check("isolated path "+k,f.path.startsWith(idx.directory+"/"));
 }
 check("fixed source/audit",F.source.git_blob===E.source&&F.audit.git_blob===E.audit&&E.source==="e90d84c99842b5ef2a448620388a66fe9092a1ad"&&E.audit==="b12b90336d97adf4d5e6865032f868fad51e69b6");
 const h=header(source,name),ph=header(parent,parentName),sh=header(supplier,supplierName);
 check("entire source header exact",h===E.full_source_header&&h.trimEnd()===api.full_public_header&&api.full_public_header===types.full_public_header);
 check("literal header delimiter",source.includes(api.full_public_header+api.delimiter)&&api.delimiter===" := by"&&types.delimiter===" := by");
 check("full13 caller names",same(args(h),E.argument_names)&&same(api.argument_names,E.argument_names)&&same(types.argument_names,E.argument_names)&&args(h).length===13);
 check("parent caller names exact",same(args(ph),args(h))&&api.full_explicit_arguments===13&&types.full_explicit_arguments===13);
 check("same parent caller types",h.slice(h.indexOf("\n"),h.indexOf(" :\n"))===ph.slice(ph.indexOf("\n"),ph.indexOf(" :\n")));
 check("parent literal complete result prefix",h.trimEnd()===ph.trimEnd().replace(parentName,name)+E.appended);
 check("parent complete source/audit immutable",match(parent,A.parent.source_identity)&&id(parent).computed_git_blob==="fa938f844e146c10d8a48efda000803d9eb97cfb"&&id(A.parent.audit).computed_git_blob==="5b96a6bf87ce3383dcb6fb6aedca98adee0c960f");
 check("parent source linked to peer318",parentReview.selected_sources.some(x=>x.git_blob===A.parent.source_identity.git_blob));
 check("parent complete header interfaces",ph.trimEnd()===A.parent.full_header&&ph.trimEnd()===api.retained_parent.full_header&&ph.trimEnd()===types.retained_parent_full_header);
 check("parent original author index exact",id(A.parent.index).computed_git_blob==="856c039c2afc07df5e36c2dad9bb7ac95c6a7ceb");
 const ex="example"+h.trimEnd().slice(("theorem "+name).length)+" := by\n  exact "+module+"."+name+" "+E.argument_names.join(" ");
 check("full13 unspecialized audit",count(audit,ex)===1&&(audit.match(/^example\b/gm)||[]).length===1);
 check("audit namespace resolution",audit.includes("open P196Research82.Source35OriginalRowIdentification"));
 check("sole audit import",same(imports(audit),[module]));
 check("axiom queries",source.includes("#print axioms "+name)&&audit.includes("#print axioms "+module+"."+name));
 check("only one theorem no helper reproof",(source.match(/^theorem\b/gm)||[]).length===1&&!/^private theorem\b/m.test(source));
 check("no unsafe/unavailable proof tactics",!/\b(?:sorry|admit|native_decide|norm_num|by_contra)\b|^(?:axiom|unsafe|opaque)\b/m.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 check("selected exact-nine fixed source",match(supplier,A.selected_supplier.source_identity)&&id(supplier).computed_git_blob==="6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d");
 check("full9 complete supplier header",sh.trimEnd()===A.selected_supplier.full_header&&args(sh).length===9&&types.exact_nine_supplier.full_public_header===sh.trimEnd()&&api.selected_exact_nine_supplier.full_header===sh.trimEnd());
 check("supplier final field is SAME d4",sh.trimEnd().endsWith("e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9"));
 check("one direct exact-nine invocation",count(source,supplierName)===1);
 const old=/obtain ⟨([\s\S]*?)⟩ :=\n    source35_selected_nongrowing_donor_fifth_context_incoming_nine/.exec(source);
 const out=/  exact ⟨([\s\S]*?)⟩\n\n#print/.exec(source);
 check("all11 parent constructor terms",old&&same(old[1].split(",").map(x=>x.trim()),E.old_terms)&&same(types.old_constructor_terms,E.old_terms)&&same(inv.old_constructor_terms,E.old_terms));
 check("all16 same result constructor terms",out&&same(out[1].split(",").map(x=>x.trim()),E.new_terms)&&same(types.new_constructor_terms,E.new_terms)&&same(inv.new_constructor_terms,E.new_terms));
 check("no predecessor existential replacement",same(E.new_terms.slice(0,11),E.old_terms)&&E.old_terms[2]==="d");
 const exact=/obtain ⟨(_p,[\s\S]*?)⟩ :=\n    actual196_five_two_seven_nine_fifth_exact_nine/.exec(source);
 check("full supplier tuple field position",exact&&exact[1].split(",").length===22&&exact[1].trim().endsWith("hd4"));
 for(const m of I.source_obligations)check("physical source obligation "+m.name,source.includes(m.literal));
 check("16 explicit physical obligations",I.source_obligations.length===16);
 check("copied parent width proof exact",source.includes(inv.copied_width_proof.body)&&parent.includes(inv.copied_width_proof.body)&&match(parent,inv.copied_width_proof.source));

 const pool=A.source_closure_bodies,order=graph.nodes.map(n=>n.module),edges=[];
 check("23 source nodes/33 edges",graph.node_count===23&&graph.nodes.length===23&&graph.edge_count===33&&graph.edges.length===33&&Object.keys(pool).length===23);
 check("complete graph body keys",same(Object.keys(pool).sort(),Object.keys(E.source_map).sort()));
 for(const n of graph.nodes){
   const b=pool[n.module],im=imports(b);
   check("graph exact source "+n.module,match(b,n.source)&&match(b,E.source_map[n.module]));
   check("graph actual imports "+n.module,same(im,n.imports));
   check("graph topological closure "+n.module,order[n.topological_ordinal]===n.module&&im.every(x=>x==="Std"||order.indexOf(x)>=0&&order.indexOf(x)<n.topological_ordinal));
   check("graph canonical path/current NULL "+n.module,n.canonical_path==="lean/"+n.module.replace(/\./g,"/")+".lean"&&n.current_runtime_authority===null);
   edges.push(...im.filter(x=>x!=="Std").map(x=>({from:n.module,to:x})));
 }
 check("complete actual33 edge list",same(edges,graph.edges));
 check("external Std only",same(graph.external_toolchain_imports,["Std"])&&graph.toolchain==="leanprover/lean4:v4.19.0");
 check("two minimal direct imports",same(imports(source),[parentModule,supplierModule]));
 check("retained same parent and supplier bodies",pool[parentModule]===parent&&pool[supplierModule]===supplier);
 check("graph corrected679 retained",id(pool["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"]).computed_git_blob==="679145c7099c9b240474804fc64104377522ada9");
 check("API closure exact",match(F.closure.content,api.source_closure));
 check("API source/audit exact",match(source,api.source)&&match(audit,api.full_audit));
 check("full38 donor definition retained",types.inherited_definition.declaration.split(" ∧\n").length===38&&pool[types.inherited_definition.module].includes(types.inherited_definition.declaration));
 check("donor same as reviewed parent38",id(pool[types.inherited_definition.module]).computed_git_blob===types.inherited_definition.source_blob&&types.inherited_definition.source_blob==="babc3348d95c38e983c948a7913ece850b6a7bda");
 check("complete inverse immutable",match(JSON.stringify(inv,null,2)+"\n",A.complete_inverse_identity)&&id(JSON.stringify(inv,null,2)+"\n").computed_git_blob==="24c49f43758981f8805c5a57d7d9dc2fd83f9c88");
 check("seven whole creation pairs",inv.pairs.length===7&&inv.whole_file_pairs===7&&inv.creation_stages===7);
 for(const p of inv.pairs){
   check("full creation identity "+p.key,p.before===""&&p.after===F[p.key].content&&p.path===F[p.key].path&&match(p.before,p.before_identity)&&match(p.after,p.after_identity));
   check("complete forward/reverse "+p.key,p.forward.before===""&&p.forward.after===p.after&&p.inverse.before===p.after&&p.inverse.after==="");
 }
 let cur=ph.trimEnd();
 for(let i=0;i<inv.header_derivation.stages.length;i++){
   const st=inv.header_derivation.stages[i];
   check("whole header stage input "+i,st.before===cur);
   check("whole header stage derivation "+i,st.span?count(cur,st.span.before)===1&&cur.replace(st.span.before,st.span.after)===st.after:cur+st.append===st.after);
   cur=st.after;
 }
 check("two exact header stages",inv.header_derivation.stages.length===2&&cur===h.trimEnd());
 check("whole header inverse",inv.header_derivation.inverse.before===h.trimEnd()&&inv.header_derivation.inverse.after===ph.trimEnd());
 check("no parent source mutations",inv.historical_sources_modified===0);
 check("original12 projection still unresolved",api.original_global_caller.arity===12&&api.original_global_caller.modified===false&&api.original_global_caller.selected_branch_projection_proved===false);
 check("selected caller all contexts remain",h.includes("(hT : 110 ≤ T)")&&h.includes("(hDonor : DonorNongrowingRows T L q z y x r 0 1 1 1)")&&h.includes("(hq4 : columnSum q L 4 = 2+9*e) (he : e ≤ 1)"));
 check("no new age/width/palindrome caller",!h.includes("(hL")&&!h.includes("Palindrome")&&same(args(h),E.argument_names));
 check("future authority allNULL",Object.values(api.runtime_authority).every(x=>x===null)&&Object.values(contract.new_runtime).every(x=>x===null)&&Object.values(idx.future_native).every(x=>x===null));
 check("bounded duplicate scope only",contract.duplicate_check.scope===A.duplicate_scope.qualification&&contract.duplicate_check.scope.includes("not a repository-wide absence claim"));
 check("no accepted theorem reproof or census",contract.duplicate_check.new_reproof_of_exact_nine===false&&contract.duplicate_check.new_finite_census===false);
 check("complete manual source proof read",I.mathematical_read.length===5&&I.mathematical_read.every(x=>x.status.startsWith("PASS_")&&x.detail));
 check("no prohibited actions",Object.values(A.operations).every(x=>x===0)&&Object.values(contract.operations).every(x=>x===0)&&Object.values(I.qualification).filter(x=>typeof x==="number").every(x=>x===0));
 check("source-only scope explicit",I.qualification.source_only===true&&I.qualification.original_full12_projection===false&&I.qualification.no_new_caller===true);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-source35-fifth-zero-independent-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,scope:{new_modules:1,endpoints:1,explicit_arguments:13,old_constructor_terms:11,new_constructor_terms:16,donor_facts:38,source_nodes:23,project_edges:33,creation_pairs:7,header_stages:2},author213_exact_once:rep.exact&&rep.executions===1,source_corrections:0,qualification:"Independent full source/API/inverse review; no Lean run, accepted replay, new census or original full12 global projection.",checks};
}

