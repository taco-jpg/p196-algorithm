function checkTenFourEightOneReview(I,B,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),J=k=>JSON.parse(B[k]),M=k=>JSON.parse(I.custody[k].body);
 const declarations=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??s.indexOf("\nend ",m.index);if(end<0)end=s.length;return{name:m[3],private:!!m[1],full:s.slice(m.index,end).replace(/\n\/--[\s\S]*?-\x2f\s*$/,"").trimEnd()+"\n"};});};
 const S=B.source,A=B.audit,P=J("api"),ds=declarations(S),D=Object.fromEntries(ds.map(d=>[d.name,d.full])),has=(n,...p)=>p.every(x=>D[n]?.includes(x)),count=(s,p)=>s.split(p).length-1;
 for(const[k,r]of Object.entries(I.references))ok("whole ordinary reference "+k,pin(H(B[k]),r));
 for(const[k,r]of Object.entries(I.custody))ok("saved actual metadata "+k,pin(H(r.body),r.pin));
 const cm=M("core_meta"),dm=M("author_meta"),fm=M("final_meta");
 ok("actual source core",cm.sha===I.reviewed_commit&&cm.tree.sha==="87b42f3a066321a70fe8e27928a2506d11c0419f");
 ok("actual core parent",eq(cm.parents.map(x=>x.sha),["1e78f843cc1c3c1830510f880424f805f9a5eb5a"]));
 ok("actual author child",dm.sha===I.author_commit&&eq(dm.parents.map(x=>x.sha),[I.reviewed_commit]));
 ok("actual receipt child",fm.sha===I.author_final&&eq(fm.parents.map(x=>x.sha),[I.author_commit])&&fm.tree.sha==="41a5911ad53eb4ecef5001eb8c1c55a84cdaf888");
 for(const[k,n]of[["core_delta",4],["author_delta",12],["final_delta",1]])ok("exact additions "+k,M(k).files.length===n&&M(k).files.every(x=>x.status==="added"));
 ok("final receipt only",M("final_delta").files[0].filename.endsWith("/PUBLICATION_READBACK.json"));
 const leaves=[...M("directory").filter(x=>x.type==="file"),...M("sources_directory")];
 for(const[k,r]of Object.entries(I.references).filter(([k])=>!k.startsWith("donor")&&!["foundation","prefix_obstruction"].includes(k))){const leaf=leaves.find(x=>x.path===r.path);ok("actual current leaf "+k,!!leaf&&leaf.sha===r.git_blob&&leaf.size===r.bytes);}
 const binding=J("binding"),receipt=J("receipt");
 ok("exact original source",eq(binding.source,I.source_origin)&&pin(H(S),I.source_origin)&&I.source_origin.commit===I.reviewed_commit);
 ok("exact original audit",eq(binding.audit,I.audit_origin)&&pin(H(A),I.audit_origin)&&I.audit_origin.commit===I.reviewed_commit);
 ok("source binding exact",binding.core===I.reviewed_commit&&binding.tree===cm.tree.sha&&binding.native_acceptance===false);
 ok("author receipt chain",receipt.source_commit===I.reviewed_commit&&receipt.documentation_commit===I.author_commit&&receipt.documentation_tree===dm.tree.sha);
 ok("hundred author checks attributed separately",receipt.returned_reproducer.checks_passed===100&&receipt.returned_reproducer.checks_failed===0&&receipt.proof_status.native_acceptance===false);
 const names=["actual196_one_five_ten_fourteen_incoming","actual196_ten_four_eight_one_four_step_frontier"],fqs=names.map(n=>I.module+"."+n),args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 ok("all thirty-two declarations",ds.length===32&&ds.filter(x=>x.private).length===30&&eq(ds.filter(x=>!x.private).map(x=>x.name),names));
 const examples=[...A.matchAll(/^example([\s\S]*?):=\s*by\s*\n\s*exact ([^\n]+)/gm)];
 ok("numeric two endpoint audit",examples.length===2&&P.full_type_count===2&&P.full_endpoint_count===2&&P.explicit_imported_types===2);
 function argumentsOf(s){let p=0,out=[];while(p<s.length){while(p<s.length&&/\s/.test(s[p]))p++;if(s[p]!=="(")break;const st=++p;let depth=1;for(;p<s.length&&depth;p++){if(s[p]==="(")depth++;if(s[p]===")")depth--;}if(depth)throw Error("binder");const b=s.slice(st,p-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}return out;}
 const rawTypes=[];
 for(let i=0;i<2;i++){const n=names[i],fq=fqs[i],m=new RegExp("^theorem "+n+"\\b","m").exec(S),p=m.index+m[0].length,r=S.slice(p,S.indexOf(":=",p));rawTypes.push(r);
  ok(n+" raw byte count",H(r).bytes===[1226,3389][i]);
  ok(n+" complete source audit type",r===examples[i][1]);
  for(const[k,v]of[["raw_public_types",r],["raw_expanded_types",r],["full_public_types",r.trim()],["full_expanded_types",r.trim()]])ok(n+" "+k,P[k][fq]===v);
  ok(n+" actual explicit arguments",eq(argumentsOf(r),args)&&eq(P.argument_order[fq],args)&&P.explicit_argument_counts[fq]===9);
  ok(n+" exact audit call",examples[i][2]===fq+" "+args.join(" "));
 }
 for(const k of["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])ok("exact endpoint map "+k,eq(Object.keys(P[k]),fqs));
 for(const[k,s]of[["source",S],["audit",A]])ok("complete diagnostic "+k,eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),fqs));
 ok("source namespace",S.includes("namespace "+I.module+"\n")&&S.includes("\nend "+I.module+"\n"));
 ok("accepted direct imports only",eq([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),I.direct_imports)&&eq(I.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ok("audit imports candidate",eq([...A.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[I.module]));
 for(const o of["set_option autoImplicit false","set_option Elab.async false"])ok("strict options "+o,S.includes(o)&&A.includes(o));
 ok("no admitted proof or hidden evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide|norm_num|implemented_by|partial_fixpoint)\b/.test(S.replace(/\/-[\s\S]*?-\x2f/g,"")));
 const ai=J("author_inputs"),reuse=J("reuse");
 ok("full saved author input agrees",ai.source===S&&ai.audit===A&&eq(ai.api,P));
 ok("exact seventeen donor declarations",I.helper_bindings.length===17&&reuse.literal_declarations.length===17);
 for(const h of I.helper_bindings){const d=declarations(B[h.source_key]).find(d=>d.name===h.name);
  ok("literal declaration "+h.name,d?.full===D[h.name]&&pin(H(D[h.name]),h.pin));
  ok("author double LF convention "+h.name,pin(H(D[h.name]+"\n"),reuse.literal_declarations.find(d=>d.name===h.name).hash));
 }
 for(const t of["Task26","Task25","Task29"]){const g=J("donor_review:"+t),p=H(B["donor:"+t]),a=ai.donors.find(d=>"Task"+d.task===t);
  ok("whole donor genuine "+t,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.source.git_blob===p.git_blob&&g.source.sha256===p.sha256);
  ok("complete embedded donor "+t,a.source_text===B["donor:"+t]&&a.review_text===B["donor_review:"+t]);
 }
 const closure=J("dependencies");
 ok("no pending direct imports",closure.unaccepted_supplier_order.length===0&&closure.supplier_module_count===0&&closure.supplier_endpoint_count===0);
 ok("accepted closure modules",eq(closure.accepted_provider_metadata.map(x=>x.module),I.direct_imports));
 ok("candidate slice one module two endpoints",eq(closure.with_candidate_order,[I.module])&&closure.with_candidate_module_count===1&&closure.with_candidate_endpoint_count===2);
 ok("bounded scalar consultation distinct",ai.scalar_consultation.agent==="/root/native117_retry"&&ai.scalar_consultation.source_api_genuine===false&&ai.scalar_consultation.native_acceptance===false);
 ok("actual predecessor complete canonical join",has("actual_predecessor","Canonical (orbit 196 (k-1)) a L","same_canonical_columns","representation_next","∀ i : Nat, i < W"));
 ok("positive clocks from accepted width",has("actual_positive_clock","canonical_clock_width_upper")&&has("canonical_clock_width_upper","decimalLength_of_canonical","numeric196_width_bounds"));
 ok("full growing alternative rejected",has("ten_four_eight_one_forces_nongrowing","p 0 = 9","carry p 1 = 0","carry p (L-1) = 1","growing_ten_four_second_scalar","growing_ten_four_eight_third_scalar","2 ≤ (3+9*a+b)%10","rw [h3,hp2,hl3] at he3"));
 ok("growing third quotient retained",has("growing_ten_four_eight_third_scalar","a = (x+b)/10","8 = (x+1)%10+(14+a)%10","x = 3+9*a"));
 for(const[n,pre,post]of[
 ["ng_zero_one_two","NgCell x 0 1 2 a b","x = 11 ∧ a = 1 ∧ b = 0"],
 ["ng_one_zero_four","NgCell x 1 0 4 a b","x = 1 ∧ a = 0 ∧ b = 1"],
 ["ng_zero_one_zero","NgCell x 0 1 0 a b","x = 10 ∧ a = 1 ∧ b = 0"],
 ["ng_zero_one_one","NgCell x 0 1 1 a b","x = 10 ∧ a = 1 ∧ b = 1"],
 ["ng_one_one_ten","NgCell x 1 1 10 a b","x = 14 ∧ a = 1 ∧ b = 1"]])ok("exact NG cell "+n,has(n,pre,post,"Nat.reduceDiv","exact ⟨hx,ha,hb⟩"));
 const profiles=[
 ["incoming_ten_four_eight_one_profile","ten_four_eight_one_forces_nongrowing","[5,2,4,0]","[0,0,0,0,0]","[0,0,0,0,1]"],
 ["incoming_five_two_four_zero_profile","five_two_forces_nongrowing","[2,11,1,10]","[0,0,1,0,1]","[0,1,0,1,0]"],
 ["incoming_two_eleven_one_ten_profile","two_eleven_small_third_forces_nongrowing","[1,5,10,14]","[0,0,0,1,1]","[0,0,1,1,1]"]];
 for(const[n,g,cols,lo,hi]of profiles){
  ok("complete NG profile "+n,has(n,"Admissible L p","4 ≤ L",g,cols,lo,hi,"carry p (L-4)","refine ⟨hng,?_,?_,?_⟩"));
  ok("four same-array cell applications "+n,count(D[n],"(ng_cell p L ")===4);
 }
 ok("terminal third all binary branches",has("one_five_ten_third_scalar","b = (x+c)/10","10 = (x+a)%10+(4+9*a+b)%10","x = 6+9*b","rcases haCases with rfl | rfl","rcases hbCases with rfl | rfl"));
 ok("terminal fourth all binary branches",has("one_five_ten_fourteen_fourth_scalar","c = (x+t)/10","14 = (x+b)%10+(6+9*b+c)%10","x = 8+9*c","rcases hbCases with rfl | rfl","rcases hcCases with rfl | rfl"));
 ok("source width4 5 6 reflection exclusions",has("one_five_ten_fourteen_source_width_seven","L = 4 ∨ L = 5 ∨ L = 6","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2","rw [hind,h0,h3]","rw [hind,h1,h3]","rw [hind,h2,h3]"));
 const first=names[0],second=names[1],fr=rawTypes[0],sr=rawTypes[1];
 ok("actual outer1 growth and width decrement",has(first,"no_overflow_outer_ge_two","L+1 = W","L = W-1","subst L"));
 ok("four reflected ports and bounds",has(first,"let a := carry q ((W-1)-1)","let b := carry q ((W-1)-2)","let c := carry q ((W-1)-3)","let t := carry q ((W-1)-4)")&&count(D[first],":= carry_bounded q ")===4);
 ok("same linked low carry recurrences",has(first,"carry q 2 = a","carry q 3 = b","carry q 4 = c","rw [hp1,hl1]","rw [hp2,hl2]","rw [hp3,hl3]"));
 ok("central width-eight boundary retained",has(first,"W = 8 → c = 0","ha.2.2.2.2 3","change q 3 % 2 = 0","rw [hp3] at hcentral"));
 ok("terminal original canonical and join returned",has(first,"hcanP,ha,hg,hnext,hjoin","hboundary⟩"));
 for(const p of["a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1","[10,4+9*a,6+9*b,8+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","(W = 8 → c = 0)"])ok("complete terminal field "+p,fr.includes(p)&&sr.includes(p));
 ok("three actual predecessor selections",count(D[second],":=\n    actual_predecessor ")===3);
 ok("three NG widths substituted",has(second,"[nextWidth,if_pos hngP]","[nextWidth,if_pos hngQ]","[nextWidth,if_pos hngR]","subst L","subst J","subst M"));
 ok("actual positive clock each retained row",has(second,"actual_positive_clock k W d hcanon hW","actual_positive_clock (k-1) W p hcanP hW","actual_positive_clock ((k-1)-1) W q hcanQ hW"));
 ok("terminal theorem applied to SAME r",has(second,"actual196_one_five_ten_fourteen_incoming (((k-1)-1)-1) W r hcanR hW\n      hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"));
 for(const[v,c,w,t]of[["p","(k-1)","W","d"],["q","((k-1)-1)","W","p"],["r","(((k-1)-1)-1)","W","q"],["s","((((k-1)-1)-1)-1)","(W-1)","r"]]){
  ok("actual canonical clock row "+v,sr.includes("Canonical (orbit 196 "+c+") "+v+" "+w));
  ok("full same-row target join "+v,sr.includes("= columnSum "+t+" W i"));
  ok("whole retained row returned "+v,has(second,"hcan"+v.toUpperCase()+",ha"+v.toUpperCase()));
 }
 ok("four full column joins",count(sr,"(∀ i : Nat, i < W →")===4);
 ok("four strict adjacent clocks",["(k-1) < k","((k-1)-1) < (k-1)","(((k-1)-1)-1) < ((k-1)-1)","((((k-1)-1)-1)-1) < (((k-1)-1)-1)"].every(p=>sr.includes(p)));
 ok("all first three complete carry profiles survive",profiles.every(([, ,c,l,h])=>sr.includes(c)&&sr.includes(l)&&sr.includes(h)));
 ok("no silently collapsed natural clock",!sr.includes("k-4")&&!sr.includes("k-3")&&!sr.includes("k-2"));
 const hist=J("history");ok("documented actual four-row history",hist.rows.length===4&&eq(hist.rows.map(x=>x.v),["p","q","r","s"])&&eq(hist.rows.map(x=>x.growth),[0,0,0,1])&&eq(hist.rows.map(x=>x.width),["W","W","W","W-1"]));
 ok("no occurrence or universal exclusion",hist.assertion_of_occurrence===false&&hist.assertion_of_global_exclusion===false);
 ok("candidate source-only status",P.native_acceptance===false&&J("status").native_acceptance===false&&J("status").lean_compilation_performed===false);
 ok("no forbidden operation",Object.values(I.operations).every(v=>v===0));
 ok("reset history separate from current results",I.qualification.reset.prior_checker_body_lost===true&&I.qualification.reset.prior_counts_not_current_credit===true);
 return{schema:"p196-independent-ten-four-eight-one-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass),full_type_count:2,explicit_imported_types:2,raw_type_bytes:[1226,3389],argument_counts:[9,9],declarations:32,literal_helper_count:17,native_acceptance:false};
}