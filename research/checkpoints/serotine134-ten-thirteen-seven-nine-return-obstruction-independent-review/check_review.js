function checkTenThirteenSevenNineReview(I,B,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),J=k=>JSON.parse(B[k]),M=k=>JSON.parse(I.custody[k].body);
 const declarations=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??s.indexOf("\nend ",m.index);if(end<0)end=s.length;return{name:m[3],private:!!m[1],full:s.slice(m.index,end).replace(/\n\/--[\s\S]*?-\x2f\s*$/,"").trimEnd()+"\n"};});};
 const S=B.source,A=B.audit,P=J("api"),ds=declarations(S),D=Object.fromEntries(ds.map(d=>[d.name,d.full])),has=(n,...p)=>p.every(x=>D[n]?.includes(x)),count=(s,p)=>s.split(p).length-1;
 for(const[k,r]of Object.entries(I.references))ok("complete ordinary reference "+k,pin(H(B[k]),r));
 for(const[k,r]of Object.entries(I.custody))ok("complete retained Git metadata "+k,pin(H(r.body),r.pin));
 const cm=M("core_meta"),fm=M("final_meta");
 ok("actual Task41 source core",cm.sha===I.reviewed_commit&&cm.tree.sha==="74f573c697d73e3ef56acc7ba94955b42d87f6c3");
 ok("actual source parent",eq(cm.parents.map(x=>x.sha),["872b0ad20abb4ad9d67c87321963b520b9cad5ba"]));
 ok("actual receipt child",fm.sha===I.author_final&&fm.tree.sha==="bd7b36e3ab58728c12fd359da55867e6336689a0"&&eq(fm.parents.map(x=>x.sha),[I.reviewed_commit]));
 ok("exact twelve source additions",M("core_delta").files.length===12&&M("core_delta").files.every(x=>x.status==="added"));
 ok("exact receipt-only final",M("final_delta").files.length===1&&M("final_delta").files[0].status==="added"&&M("final_delta").files[0].filename.endsWith("/PUBLICATION_READBACK.json"));
 const leaves=[...M("directory").filter(x=>x.type==="file"),...M("sources_directory")];
 for(const[k,r]of Object.entries(I.references).filter(([k])=>!k.includes(":")&&!["foundation","prefix_obstruction"].includes(k))){const l=leaves.find(x=>x.path===r.path);ok("current complete leaf "+k,!!l&&l.sha===r.git_blob&&l.size===r.bytes);}
 ok("original source authority",I.source_origin.commit===I.reviewed_commit&&pin(H(S),I.source_origin));
 ok("original audit authority",I.audit_origin.commit===I.reviewed_commit&&pin(H(A),I.audit_origin));
 const receipt=J("receipt"),dep=J("dependencies"),st=J("status");
 ok("actual author receipt source",receipt.source_core===I.reviewed_commit&&receipt.source_tree===cm.tree.sha&&receipt.whole_read_files.length===12);
 ok("author twelve whole source readbacks",receipt.whole_read_files.every(x=>x.whole_read&&leaves.some(l=>l.path===x.path&&l.sha===x.git_blob&&l.size===x.bytes)));
 ok("author91 separate",receipt.author_source_checks===91&&receipt.returned_source_checks===91&&J("author_checks").checks_passed===91&&J("author_checks").checks_failed===0);
 ok("author finite scalar evidence not rerun",receipt.scalar_checks===4&&receipt.scalar_valuations===304&&receipt.profile_checks===12&&receipt.arithmetic_reexecutions_after_readback===0&&I.qualification.scalar_census_executed===false);
 const names=["actual196_ten_thirteen_seven_nine_impossible","actual196_ten_four_seventeen_one_low_second_frontier"],fqs=names.map(n=>I.module+"."+n),args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 ok("all26 complete declarations",ds.length===26&&ds.filter(x=>x.private).length===24&&eq(ds.filter(x=>!x.private).map(x=>x.name),names));
 const examples=[...A.matchAll(/^example([\s\S]*?):=\s*by\s*\n\s*exact ([^\n]+)/gm)];
 ok("two numeric full imported types",examples.length===2&&P.explicit_imported_types===2&&eq(P.endpoints,fqs));
 function argumentsOf(s){let p=0,out=[];while(p<s.length){while(p<s.length&&/\s/.test(s[p]))p++;if(s[p]!=="(")break;const st=++p;let depth=1;for(;p<s.length&&depth;p++){if(s[p]==="(")depth++;if(s[p]===")")depth--;}if(depth)throw Error("binder");const b=s.slice(st,p-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}return out;}
 function rawType(s,n){const m=new RegExp("^theorem "+n+"\\b","m").exec(s);if(!m)throw Error("theorem "+n);const p=m.index+m[0].length;return s.slice(p,s.indexOf(":=",p));}
 const raw=names.map(n=>rawType(S,n));
 for(let i=0;i<2;i++){const n=names[i],fq=fqs[i],r=raw[i];
  ok(n+" raw length",H(r).bytes===[223,3329][i]);
  ok(n+" trimmed length",H(r.trim()).bytes===[217,3323][i]);
  ok(n+" exact full imported type",r===examples[i][1]);
  for(const[k,v]of[["raw_public_types",r],["raw_expanded_types",r],["full_public_types",r.trim()],["full_expanded_types",r.trim()]])ok(n+" "+k,P[k][fq]===v);
  ok(n+" full raw pin",pin(H(r),P.raw_public_type_pins[fq]));
  ok(n+" nine explicit callers",eq(argumentsOf(r),args)&&eq(P.argument_order[fq],args)&&P.explicit_argument_counts[fq]===9);
  ok(n+" exact imported application",examples[i][2]===fq+" "+args.join(" "));
 }
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok("complete endpoint map "+k,eq(Object.keys(P[k]),fqs));
 for(const[k,s]of[["source",S],["audit",A]])ok("two exact axiom-print diagnostics "+k,eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),fqs));
 ok("source namespace",S.includes("namespace "+I.module+"\n")&&S.includes("\nend "+I.module+"\n"));
 ok("four exact direct imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),I.direct_imports)&&eq(P.imports,I.direct_imports)&&I.direct_imports.length===4);
 ok("audit imports exact candidate",eq([...A.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[I.module]));
 for(const o of["set_option autoImplicit false","set_option Elab.async false"])ok("strict option "+o,S.includes(o)&&A.includes(o));
 ok("no admitted proof or hidden evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide|norm_num|implemented_by|partial_fixpoint)\b/.test(S.replace(/\/-[\s\S]*?-\x2f/g,"")));
 const before=B["donor:Task30"],current=B["supplier:Task30"],delta=I.task30_exact_source_delta;
 ok("actual Task30 exact one-byte repair",delta.before===""&&delta.after==="_"&&delta.offset===8853&&before.slice(0,delta.offset)+"_"+before.slice(delta.offset)===current&&H(current).bytes===H(before).bytes+1);
 ok("Task30 repaired only private unused binder",before.slice(delta.offset-8,delta.offset+11)===" ≤ 18) (ha : a ≤ 1)"||before.slice(delta.offset-100,delta.offset+30).includes("private theorem one_six_second_scalar"));
 const oldDecls=Object.fromEntries(declarations(before).map(d=>[d.name,d])),newDecls=Object.fromEntries(declarations(current).map(d=>[d.name,d]));
 const task30Examples=[...B["audit:Task30"].matchAll(/^example([\s\S]*?):=\s*by\s*\n\s*exact ([^\n]+)/gm)];
 const task30Names=declarations(before).filter(x=>!x.private).map(x=>x.name);
 ok("Task30 all four public declarations unchanged",task30Names.length===4&&task30Names.every(n=>oldDecls[n].full===newDecls[n].full));
 ok("Task30 original four imported types unchanged",task30Examples.length===4&&task30Names.every((n,i)=>rawType(before,n)===task30Examples[i][1]&&rawType(current,n)===task30Examples[i][1]));
 ok("Task30 consumed complete eight-caller bound",rawType(current,"actual196_one_six_thirteen_fourth_ge_seven")===task30Examples[1][1]&&H(task30Examples[1][1]).bytes===211&&eq(argumentsOf(task30Examples[1][1]),["k","W","d","hcanon","hW","h0","h1","h2"]));
 const oldReview=J("review_old:Task30"),repairBinding=J("binding:Task30");
 ok("original whole Task30 genuine remains exact",oldReview.schema==="p196-independent-source-api-review-v1"&&oldReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&oldReview.source.commit===I.references["donor:Task30"].commit&&pin(oldReview.source,I.references["donor:Task30"])&&oldReview.checks_passed===220&&oldReview.native_acceptance===false);
 ok("original Task30 genuine consumed bound exact",oldReview.raw_public_types["P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven"]===task30Examples[1][1]&&oldReview.raw_expanded_types["P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven"]===task30Examples[1][1]);
 ok("repair author does not promote old review",repairBinding.historical_genuine.report===I.references["review_old:Task30"].commit&&repairBinding.historical_genuine.current_repair_approval===false&&repairBinding.source_origin_commit===I.references["supplier:Task30"].commit);
 const currentAPI=J("api:Task30");
 ok("current Task30 all four complete maps unchanged",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>eq(currentAPI[k],oldReview[k]))&&currentAPI.explicit_imported_types===4);
 ok("current Task30 complete caller orders unchanged",eq(currentAPI.argument_order,oldReview.argument_order)&&eq(currentAPI.explicit_argument_counts,oldReview.explicit_argument_counts));
 ok("seventeen whole copied private declarations",I.helper_bindings.length===17&&dep.literal_donors.length===17);
 for(const h of I.helper_bindings){const a=dep.literal_donors.find(x=>x.name===h.name);
  ok("literal original helper "+h.name,D[h.name]===oldDecls[h.name].full&&pin(H(D[h.name]),h.pin));
  ok("literal current supplier helper "+h.name,D[h.name]===newDecls[h.name].full);
  ok("exact helper donor/frame "+h.name,h.origin.commit===a.commit&&h.origin.path===a.path&&pin(H(D[h.name]+"\n"),a.block_pin)&&h.current_supplier_origin.commit===I.references["supplier:Task30"].commit);
 }
 ok("repair outside literal donor slice",!I.helper_bindings.some(x=>x.name==="one_six_second_scalar"));
 ok("seven new private bodies complete",I.new_private_declarations.length===7&&eq(ds.filter(d=>d.private&&!I.helper_bindings.some(h=>h.name===d.name)).map(d=>d.name),I.new_private_declarations));
 for(const t of["Task30","Task39"]){if(!B["review:"+t]){ok("current supplier review locator pending "+t,false);continue;}const g=J("review:"+t),r=I.references["supplier:"+t],a=I.references["audit:"+t];
  ok("current complete supplier genuine "+t,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.source.commit===r.commit&&g.source.git_blob===r.git_blob&&g.source.sha256===r.sha256&&g.audit.commit===a.commit&&g.audit.git_blob===a.git_blob&&g.native_acceptance===false);
  ok("supplier actual original source/audit aliases "+t,g.source_origin_commit===r.commit&&g.source_origin_path===r.path&&g.audit_origin_commit===a.commit&&g.audit_origin_path===a.path);
 }
 ok("current repaired Task30 review not old bytes",!!B["review:Task30"]&&I.qualification.Task30_current_genuine.commit===I.references["review:Task30"].commit&&J("review:Task30").source_origin_commit==="8c71b5b9163fae7428ad1f5730aec0255dab859c");
 ok("historical pending statuses remain attributed",dep.new_dependency_source.every(x=>x.status.includes("PENDING")||x.status.includes("PROGRESS"))&&I.qualification.historical_supplier_statuses_preserved===true);
 ok("accepted Foundation source identity",pin(H(B.foundation),I.references.foundation)&&dep.accepted_base_modules[0].source.sha256===I.references.foundation.sha256);
 ok("accepted Prefix source identity",pin(H(B.prefix_obstruction),I.references.prefix_obstruction)&&dep.accepted_base_modules[1].source.original_source_authority.sha256===I.references.prefix_obstruction.sha256);
 const currentLeaf=M("task30_current_source_directory").find(x=>x.path===I.references["supplier:Task30"].path),oldLeaf=M("task30_original_source_directory").find(x=>x.path===I.references["donor:Task30"].path),auditLeaf=M("task30_original_source_directory").find(x=>x.path===I.references["audit:Task30"].path);
 ok("actual repaired Task30 core identity",M("task30_current_meta").sha===I.references["supplier:Task30"].commit&&M("task30_current_meta").tree.sha==="f26a3029e5b768969f43288da8d99d68c39ed335");
 ok("actual repaired Task30 source leaf",currentLeaf.sha===I.references["supplier:Task30"].git_blob&&currentLeaf.size===I.references["supplier:Task30"].bytes);
 ok("actual old Task30 source and original audit leaves",oldLeaf.sha===I.references["donor:Task30"].git_blob&&auditLeaf.sha===I.references["audit:Task30"].git_blob&&auditLeaf.size===I.references["audit:Task30"].bytes);
 ok("NG complete cell equations",has("NgCell","a = (x + lo) / 10","hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"));
 ok("NG actual port index normalization",has("ng_cell","L-1-i = L-(i+1)","folded_carry_transition","next_column_no_overflow"));
 ok("full actual predecessor canonical join",has("actual_predecessor","Canonical (orbit 196 (k-1)) a L","representation_next","decimalLength_of_canonical","same_canonical_columns","exact (hcols i hi).symm.trans heq.symm"));
 ok("all positive clocks backed by accepted width",has("actual_positive_clock","canonical_clock_width_upper")&&has("canonical_clock_width_upper","2*W ≤ k+7","numeric196_width_bounds","decimalLength_of_canonical"));
 ok("growing output ten-thirteen rejected",has("growing_ten_thirteen_impossible","p 0 = 9","carry p 1 = 0","carry p (L-1) = 1","Nat.mod_lt (p 1)"));
 ok("growing output five-six-high rejected",has("growing_five_six_high_third_impossible","12 ≤ nextColumns p L 2","five_six_second_scalar","(1+9*a+b)%10 ≤ 2","Nat.mod_lt (p 2+a)"));
 ok("growing output two-thirteen rejected",has("growing_two_thirteen_impossible","growing_head_small _ _ _ 2","(11+carry p (L-1))%10 ≤ 2","Nat.mod_lt (p 1+1)"));
 for(const[n,p,c]of[["ng_zero_one_seven","NgCell x 0 1 7 a b","x = 13 ∧ a = 1 ∧ b = 1"],["ng_one_one_nine","NgCell x 1 1 9 a b","x = 14 ∧ a = 1 ∧ b = 0"],["ng_one_zero_thirteen","NgCell x 1 0 13 a b","x = 6 ∧ a = 0 ∧ b = 0"],["ng_one_zero_seven","NgCell x 1 0 7 a b","x = 3 ∧ a = 0 ∧ b = 0"]]){
  ok("new scalar complete assumptions "+n,has(n,p,c,"rcases h with ⟨hx,ha,hb,hl,hh,he⟩"));
  ok("new scalar all binary branches "+n,has(n,"a = 0 ∨ a = 1","b = 0 ∨ b = 1","rcases ha01 with rfl | rfl","rcases hb01 with rfl | rfl"));
 }
 const lit=a=>"["+a.join(",")+"]";
 for(const row of I.obstruction_rows){const n=row.profile;
  ok("complete same-array profile "+n,has(n,"Admissible L p","4 ≤ L","carry p L = 0",lit(row.columns),lit(row.low),lit(row.high),"refine ⟨hng,?_,?_,?_⟩"));
  ok("four consecutive profile cells "+n,count(D[n],":= ng_cell p L ")===4);
  for(const port of row.ports)ok(n+" exact cell "+port[0],has(n,":= ng_cell p L "+port.join(" ")+"\n    ha (by omega) hng"));
  ok("profile all carry boundaries returned "+n,has(n,"hh1'","hh2'","hh3'","hh4'","[hng,hh1',hh2',hh3',hh4']"));
 }
 const obstruction=names[0],selector=names[1];
 ok("three actual predecessor calls",count(D[obstruction],":=\n    actual_predecessor ")===3);
 ok("each actual positive clock renewed",has(obstruction,"actual_positive_clock k W d hcanon hW","actual_positive_clock (k-1) W p hcanP hW","actual_positive_clock ((k-1)-1) W q hcanQ hW"));
 ok("all three widths preserved",has(obstruction,"[nextWidth,if_pos hngP]","[nextWidth,if_pos hngQ]","[nextWidth,if_pos hngR]","subst L","subst M","subst N"));
 for(const row of I.obstruction_rows){const u=row.row.toUpperCase();ok("same column joins into profile "+row.row,has(obstruction,row.profile+" (columnSum "+row.row+" ","hcan"+u,"hjoin"+u+" 0","hjoin"+u+" 1","hjoin"+u+" 2","hjoin"+u+" 3"));}
 ok("bound applied to same actual third predecessor",has(obstruction,"TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven (((k-1)-1)-1) W r hcanR hW\n    hr.1 hr.2.1 hr.2.2.1"));
 ok("terminal contradiction uses exact same fourth3",has(obstruction,"have hlast : columnSum r W 3 = 3 := hr.2.2.2","omega"));
 const parentName="actual196_ten_four_seventeen_one_four_step_frontier",parentRaw=rawType(B["supplier:Task39"],parentName),frame=I.parent_type_frame;
 ok("entire3319 parent type exact",H(parentRaw).bytes===3319&&frame.before===parentRaw&&J("api:Task39").raw_public_types[frame.source_endpoint]===parentRaw);
 ok("only exact ten-byte conclusion insertion",frame.after===raw[1]&&frame.after===parentRaw.slice(0,-1)+" ∧ a = 0 "&&H(frame.after).bytes-H(frame.before).bytes===10);
 ok("inverse recovers full original parent",frame.after.slice(0,-" ∧ a = 0 ".length)+" "===parentRaw);
 ok("parent called with unchanged original nine callers",has(selector,"TenFourSeventeenOneReturnFrontier."+parentName+"\n      k W d hcanon hW h0 h1 h2 h3"));
 const witness="hW9,hk,hstrict,p,q,r,s,a,hab,\n    hcanP,haP,hngP,hnextP,hjoinP,hpreP,hlowP,hhighP,hstrictQ,\n    hcanQ,haQ,hngQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ,hstrictR,\n    hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR,hstrictS,\n    hcanS,haS,hgS,hnextS,hjoinS,hpreS,hlowS,hhighS";
 ok("same complete obtained and returned parent tuple",has(selector,"obtain ⟨"+witness+"⟩ :=","refine ⟨"+witness+",?_⟩"));
 ok("selection uses binary a guard only",has(selector,"by_contra hnot","have ha1 : a = 1 := by omega","have hs := hpreS"));
 ok("new obstruction applied to SAME oldest s",has(selector,"actual196_ten_thirteen_seven_nine_impossible ((((k-1)-1)-1)-1) (W-1) s\n    hcanS (by omega) hs.1"));
 ok("same second coefficient rewritten to13",has(selector,"simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hs.2.1","hs.2.2.1 hs.2.2.2"));
 ok("original width9 supplies source width>=5",raw[1].includes("9 ≤ W")&&raw[1].includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)")&&has(selector,"hcanS (by omega)"));
 for(const row of I.retained_parent_history){ok("retained full parent row "+row.row,raw[1].includes("Canonical (orbit 196 "+row.clock+") "+row.row+" "+row.width)&&raw[1].includes(lit(row.columns))&&raw[1].includes(lit(row.low))&&raw[1].includes(lit(row.high)));}
 ok("all four full parent joins remain",count(raw[1],"(∀ i : Nat, i < W →")===4);
 ok("all four strict clocks remain",["(k-1) < k","((k-1)-1) < (k-1)","(((k-1)-1)-1) < ((k-1)-1)","((((k-1)-1)-1)-1) < (((k-1)-1)-1)"].every(p=>raw[1].includes(p)));
 ok("source and audit native pending",P.native_acceptance===false&&st.native_acceptance===false&&st.lean_parse_verified===false&&receipt.native_acceptance===false);
 ok("no P196 resolution claimed",st.original196_status==="UNDECIDED"&&receipt.original196_status==="UNDECIDED");
 ok("no prohibited operation",Object.values(I.operations).every(v=>v===0));
 return{schema:"p196-independent-ten-thirteen-seven-nine-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass),full_type_count:2,explicit_imported_types:2,raw_type_bytes:[223,3329],argument_counts:[9,9],declarations:26,literal_helper_count:17,native_acceptance:false};
}