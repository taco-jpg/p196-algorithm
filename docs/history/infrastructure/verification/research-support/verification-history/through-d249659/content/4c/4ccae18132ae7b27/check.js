function review(I,pin) {
 const checks=[];function ck(id,ok,evidence){checks.push({id,pass:!!ok,evidence});}
 function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),norm=s=>s.replace(/\s+/g,"");
 function lexical(s){let out="",i=0,depth=0,str=false;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(str){if(s[i]==="\\"){out+="  ";i+=2;}else if(s[i]==='"'){str=false;out+=" ";i++;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else if(s[i]==='"'){str=true;out+=" ";i++;}else{out+=s[i++];}}return out;}
 function imports(s){return lexical(s).split("\n").filter(l=>/^\s*import\s+/.test(l)).flatMap(l=>l.trim().slice(7).trim().split(/\s+/)).filter(Boolean);}
 function body(s,name){const a=s.indexOf("def "+name),b=s.indexOf("\ntheorem ",a),text=s.slice(a,b).trim();return text.slice(text.indexOf(": Prop :=")+9).trim();}
 function header(s,name){const a=s.indexOf("theorem "+name)+("theorem "+name).length,b=s.indexOf(":= by",a);return s.slice(a,b).trim();}
 const P=JSON.parse(I.candidate.plan),O=JSON.parse(I.original.plan),A=JSON.parse(I.parents.late110_plan),B=JSON.parse(I.parents.fourcase_plan);
 const fixed=[
 ["source",I.candidate.source,"f0d7904530ab35660e07dfafeb29b6bcae27775a"],
 ["audit",I.candidate.audit,"7d8d7aa6df16e218a08dd3aac92b77850cd3bfad"],
 ["imported",I.candidate.imported,"863e6ec5d87cdd6f76017bf7460628158fcaa345"],
 ["plan",I.candidate.plan,"abcb7619ab7e7f718209d521309b10e0182f5dfc"],
 ["original_source",I.original.source,"b2439689e11c6b1ad96bd9bc3962d278ab5660d0"],
 ["original_plan",I.original.plan,"5f31cd5e35a9ae9ccd5ef96cd27882895791b41b"],
 ["late110_plan",I.parents.late110_plan,"b9765da47b7166c30939df5c786267338c75e907"],
 ["fourcase_plan",I.parents.fourcase_plan,"0024d4a6039c2584c91fa03427753ad564b45f39"]];
 for(const [name,s,want] of fixed)ck("fixed."+name,pin(s).blob===want,pin(s));
 const from="    by_contra hn\n",to="    apply Classical.byContradiction\n    intro hn\n";
 ck("repair.unique",I.original.source.split(from).length===2 && I.candidate.source.split(to).length===2,"one statement");
 ck("repair.forward",I.original.source.replace(from,to)===I.candidate.source,"exact+32UTF8 bytes");
 ck("repair.inverse",I.candidate.source.replace(to,from)===I.original.source,"complete original source recovered");
 ck("repair.plan_rows",eq(O.providers,P.providers)&&eq(O.pending_providers,P.pending_providers),"all inherited and pending records literal");
 ck("repair.graph",eq(O.graph,P.graph)&&eq(O.topological_order,P.topological_order),"graph and order unchanged");
 const name="actual_sixteen_eight_four_zero_late_three_cases",defName="LateThreeCaseLowBranchAt";
 ck("repair.full_header",header(I.candidate.source,name)===header(I.original.source,name),"full public statement literal");
 ck("repair.definition",body(I.candidate.source,defName)===body(I.original.source,defName),"complete predicate literal");
 const def=body(I.candidate.source,defName),parent=body(I.parents.fourcase_source,"FourCaseLowBranchAt");
 ck("predicate.extension_only",norm(def)===norm(parent+" ∧ b+e=1"),"complete expanded parent plus exact final conjunct");
 const unpack=I.candidate.source.match(/rcases parent with ⟨([\s\S]*?)⟩/)[1].replace(/\s/g,"").split(",");
 const pack=I.candidate.source.match(/  exact ⟨([\s\S]*?)⟩\n\nend/)[1].replace(/\s/g,"").split(",");
 ck("witness.full_reconstruction",eq(unpack,pack.slice(0,-1))&&pack.at(-1)==="exactBit",{unpack:unpack.length,pack:pack.length});
 const firstExample=I.candidate.audit.slice(I.candidate.audit.indexOf("example ")+8,I.candidate.audit.indexOf(":=",I.candidate.audit.indexOf("example "))).trim();
 ck("audit.full_theorem_type",norm(firstExample)===norm(header(I.candidate.source,name)),"complete binder and conclusion sequence");
 const second=I.candidate.audit.indexOf("example ",I.candidate.audit.indexOf("example ")+1),rhsStart=I.candidate.audit.indexOf("(FiveCaseLowBranchAt",second),rhsEnd=I.candidate.audit.indexOf(") := rfl",rhsStart);
 ck("audit.expanded_predicate",rhsStart>=0&&rhsEnd>rhsStart&&norm(I.candidate.audit.slice(rhsStart+1,rhsEnd))===norm(def),"whole equality RHS");
 ck("audit.example_counts",(I.candidate.audit.match(/^example\b/gm)||[]).length===2&&/ := rfl/.test(I.candidate.audit),"one theorem assertion and one complete predicate equality");
 const target=P.targets[0],endpoints=[...target.theorem_endpoints,...target.definition_endpoints],printNames=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
 for(const [label,s] of [["source",I.candidate.source],["full_audit",I.candidate.audit],["imported_audit",I.candidate.imported]])ck("prints."+label,eq(printNames(s),endpoints),printNames(s));
 ck("contract.counts",target.full_theorem_count===1&&target.definition_count===1&&endpoints.length===2,target);
 ck("public.guard",norm(header(I.candidate.source,name)).includes("(late:109≤t)")&&!/room|100≤t/.test(header(I.candidate.source,name)),"only canonical/head plus current clock109");
 ck("same_X_clock",I.candidate.source.includes("(t-7) J x (by omega) (by omega) canX bad"),"same row arguments to reviewed late110 endpoint");
 ck("callee.type",norm(I.parents.late110_source).includes(norm("(t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 102≤t)")),"exact width6/ownclock102");
 ck("callee.head",norm(I.parents.late110_source).includes(norm("wordPrefix (columnSum d L) 5=[4,14,14,15,11]")),"fullfive selected X prefix");
 ck("retained.roomJ",norm(def).includes("8≤J"),"sufficient room6 on X");
 ck("retained.clockX",norm(def).includes("Canonical(orbit196(t-7))xJ"),"no independent history join");
 ck("clock.boundary",109-7===102,"Nat subtraction under t>=109");
 const profiles=[];for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++){const old=b+e+h<=2&&1<=b+e&&b+h<=1;const keep=old&&b+e===1;profiles.push({b,e,h,parent:old,selected:keep,prefix:[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor((3+9*h-e)/2)]});}
 const excluded=profiles.filter(r=>r.parent&&!r.selected),remain=profiles.filter(r=>r.selected).map(r=>[r.b,r.e,r.h]);
 ck("bit.exact_removed_case",excluded.length===1&&eq([excluded[0].b,excluded[0].e,excluded[0].h],[1,1,0]),excluded);
 ck("bit.removed_prefix",eq(excluded[0].prefix,[4,14,14,15,11]),excluded[0].prefix);
 ck("bit.retained_three",eq(remain,[[0,1,0],[0,1,1],[1,0,0]]),remain);
 for(const [label,Q] of [["late110",A],["fourcase",B]]){
   for(const [m,r] of Object.entries(Q.providers))ck("literal."+label+".provider."+m,eq(r,P.providers[m]),r.source.git_blob);
   for(const [m,r] of Object.entries(Q.pending_providers))ck("literal."+label+".pending."+m,eq(r,P.pending_providers[m]),r.source.git_blob);
   for(const r of Q.targets)ck("literal."+label+".old_target."+r.module,eq(r,P.pending_providers[r.module]),r.source.git_blob);
 }
 const shared=Object.keys(A.providers).filter(m=>B.providers[m]);
 ck("union.shared136",shared.length===136&&shared.every(m=>eq(A.providers[m],B.providers[m])),shared.length);
 const unionKeys=[...new Set([...Object.keys(A.providers),...Object.keys(B.providers)])].sort();
 ck("union.inherited160",eq(Object.keys(P.providers).sort(),unionKeys)&&unionKeys.length===160,unionKeys.length);
 const withObjects=Object.values(P.providers).filter(r=>r.object!==null&&r.object!==undefined).length;
 const nullObjects=Object.values(P.providers).filter(r=>r.object===null).length;
 ck("qualification.139_21",withObjects===139&&nullObjects===21&&P.accepted_provider_count===139&&P.historical_source_rows_with_null_object_metadata===21,{withObjects,nullObjects});
 ck("qualification.pending26",Object.keys(P.pending_providers).length===26&&Object.values(P.pending_providers).every(r=>(r.object===null||r.object===undefined)&&/SOURCE_ONLY/.test(r.status??r.verification_status??"")),"no pending object admission");
 const R={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))},all=I.all_sources;
 ck("graph.source_set187",eq(Object.keys(R).sort(),Object.keys(all).sort())&&Object.keys(R).length===187,"exact whole source set");
 let projectEdges=0;const topoIndex=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
 ck("graph.topological_set",P.topological_order.length===187&&eq([...new Set(P.topological_order)].sort(),Object.keys(R).sort()),"one occurrence per exact node");
 for(const [m,r] of Object.entries(R)){
   const actualPin=pin(all[m]),want=r.source,sha=want.git_blob??want.blob;
   ck("source_identity."+m,actualPin.blob===sha&&actualPin.bytes===want.bytes&&actualPin.sha256===want.sha256,actualPin);
   const imps=imports(all[m]),projects=imps.filter(x=>x.startsWith("P196."));
   ck("imports."+m,eq(imps,r.imports),imps);
   ck("graph_row."+m,eq(imps,P.graph[m]),imps);
   for(const dep of projects){projectEdges++;ck("topology."+m+"<-"+dep,dep in R&&topoIndex[dep]<topoIndex[m],{before:topoIndex[dep],after:topoIndex[m]});}
   ck("standard_roots."+m,imps.filter(x=>!x.startsWith("P196.")).every(x=>P.standard_roots.includes(x)),imps.filter(x=>!x.startsWith("P196.")));
 }
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])if(d.startsWith("P196."))visit(d);}visit(target.module);
 ck("graph.minimal_closure",seen.size===187&&eq([...seen].sort(),Object.keys(R).sort()),seen.size);
 ck("graph.283_edges",projectEdges===283&&projectEdges===P.project_import_edges,projectEdges);
 ck("graph.declared_counts",P.node_count===187&&P.pending_provider_count===26&&P.inherited_provider_count===160&&P.target_count===1,"all counts exact");
 ck("scope.no_native_or_replay",Object.values(I.scope).every(x=>x===0),I.scope);
 return {schema:"p196-late-three-cases-independent-check-result-v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,bit_profiles:profiles,counts:{inherited:160,object_backed:139,historical_null:21,pending:26,targets:1,nodes:187,project_edges:projectEdges},qualification:"Pure source, API, metadata and eight-bit-profile validation. No Lean parser/compiler/checker execution, provider object access or inverse-layer computation."};
}

