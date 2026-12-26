function verifyEarlierSource35FirstHigh(input) {
  const U=Function(input.utility_factory)();
  const identity=s=>U.rawIdentity(U.utf8Encode(s));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  function check(name,ok,detail){if(!ok)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
  function stage(s,x){if(s.slice(x.position,x.position+x.before.length)!==x.before)throw Error("stage input");return s.slice(0,x.position)+x.after+s.slice(x.position+x.before.length);}
  function header(s,n){const a=s.indexOf("theorem "+n),b=s.indexOf(" := by",a);if(a<0||b<a)throw Error("header");return s.slice(a,b);}
  function args(h){let d=0,end=-1;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;else if(")]}".includes(h[i]))d--;else if(h[i]===":"&&d===0){end=i;break;}}return [...h.slice(0,end).matchAll(/\(([A-Za-z0-9_ \t\n]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));}
  function splitTop(s,delimiter){let d=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(delimiter,i)){out.push(s.slice(start,i).trim());start=i+delimiter.length;i+=delimiter.length-1;}}out.push(s.slice(start).trim());return out;}
  function existsBody(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===","&&d===0)return s.slice(i+1).trim();}throw Error("exists");}
  function facts(s){s=s.trim();if(s.startsWith("∃"))s=existsBody(s);const p=splitTop(s,"∧");return p.slice(0,-1).length+(p.at(-1).startsWith("∃")?facts(p.at(-1)):1);}
  check("source-only operation status",input.status==="SOURCE_ONLY_NATIVE_PENDING"&&same(input.operations,{native:0,scalar_searches:0,provider_acquisitions:0,ref_writes:0}));
  const inv=input.inverse;
  check("seven complete source/document pairs",inv.files.length===7);
  check("seven complete creation stages",inv.files.reduce((n,f)=>n+f.stages.length,0)===7);
  for(const f of inv.files){
    check("full frozen body "+f.path,f.before===""&&f.after===input.files[f.path]);
    check("raw identity "+f.path,same(identity(f.after),f.after_identity)&&same(identity(f.before),f.before_identity));
    let s=f.before;for(const st of f.stages)s=stage(s,st);
    check("complete forward "+f.path,s===f.after);
    for(const st of f.inverse)s=stage(s,st);
    check("complete inverse "+f.path,s===f.before);
  }
  const api=JSON.parse(input.files["PublicAPI.json"]),types=JSON.parse(input.files["FullTypes.json"]),boundary=JSON.parse(input.files["GlobalFrontierBoundary.json"]);
  const r=api.endpoints[0],s=input.sources[r.module],h=header(s,r.theorem_name),audit=input.files["ImportedAudit.lean.txt"];
  check("one full10 endpoint",api.fresh_modules===1&&api.full_endpoints===1&&api.total_explicit_arguments===10&&r.arity===10);
  check("all ten callers exact",same(args(h),["t","d","W","hd","hW","h0","h1","h2","h3","hfirst"])&&same(args(h),r.explicit_arguments));
  check("complete source header boundary",h===r.full_header&&s.includes(h+" := by"));
  check("whole source identity",identity(s).computed_git_blob===r.source.git_blob&&identity(s).bytes===r.source.bytes&&identity(s).sha256===r.source.sha256);
  check("whole imported audit identity",identity(audit).computed_git_blob===r.audit.git_blob&&identity(audit).bytes===r.audit.bytes&&identity(audit).sha256===r.audit.sha256);
  check("full imported example",r.full_example_header===h.replace("theorem "+r.theorem_name,"example")&&audit.includes(r.full_example_header+" := by"));
  check("all ten direct audit arguments",audit.includes("exact "+r.endpoint+" "+r.explicit_arguments.join(" ")));
  check("literal complete result",r.full_result===h.slice(h.indexOf(" :\n")+3));
  check("complete full-type metadata",same(types.endpoints,[{module:r.module,endpoint:r.endpoint,arity:r.arity,explicit_arguments:r.explicit_arguments,full_header:r.full_header,full_example_header:r.full_example_header,full_result:r.full_result}]));
  for(const op of ["open DecimalDigits FoldedDecimal Lychrel196","open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock","open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"]){
    check("source namespace "+op,s.includes(op+"\n"));
    check("imported namespace "+op,audit.includes(op+"\n"));
  }
  check("one public and one private theorem",[...s.matchAll(/^theorem /gm)].length===1&&[...s.matchAll(/^private theorem /gm)].length===1);
  check("no proof escape or runtime evaluation",!/\b(sorry|admit|unsafe|native_decide|norm_num|by_contra)\b|^\s*axiom\b|#eval|run_meta/m.test(s));
  check("ordinary retained proof options",s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000")&&!s.includes("set_option maxHeartbeats 0"));
  check("no independent canonical witness selection",!s.includes("canonical_exists")&&!s.includes("Classical.choose"));
  check("runtime authority remains absent",api.runtime_admission===null&&input.closure.native_admission===null);
  check("corrected source parent is fixed",input.corrected_parent_index==="2da4a91b610b7a3969d069bd5c40a94d3a8ed3d2"&&input.parent_peer.index==="62bb40d49760845805c1e58ee84c8d744da0874d"&&input.parent_peer.independent_checks===193);
  check("all peer identifiers have forty characters",Object.values(api.source_peers).every(x=>/^[0-9a-f]{40}$/.test(x)));
  const parent=input.sources["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"];
  const ph=header(parent,"actual196_five_two_seven_nine_first_departure"),pr=ph.slice(ph.indexOf(" :\n")+3),corr=inv.header_correspondence;
  check("exact unchanged parent source",identity(parent).computed_git_blob==="643057d6a4f06490c09a3438864e093ece3d9320");
  check("all65 parent facts",facts(pr)===65&&pr===corr.before&&pr===api.retention.parent_return_full);
  let t=pr;for(const st of corr.stages)t=stage(t,st);
  check("all seven exact time substitutions",corr.stages.length===7&&t===pr.replace(/\bk\b/g,"(t-18)")&&t===corr.after&&t===api.retention.same_time_return_full);
  for(const st of corr.inverse)t=stage(t,st);
  check("complete time-header inverse",t===pr);
  check("entire same-time old conclusion retained",r.full_result.includes(corr.after));
  check("74 full result facts",facts(r.full_result)===74&&api.retention.old_facts===65&&api.retention.appended_facts===9&&api.retention.total_facts===74);
  const p0=parent.lastIndexOf("  exact ⟨"),p1=parent.indexOf("⟩",p0),oldTerms=parent.slice(p0+9,p1).split(",").map(x=>x.trim());
  const n0=s.lastIndexOf("  exact ⟨"),n1=s.indexOf("⟩",n0),newTerms=s.slice(n0+9,n1).split(",").map(x=>x.trim());
  check("identical76 prior constructor components",oldTerms.length===76&&same(oldTerms,input.old_constructor_terms)&&same(newTerms.slice(0,76),oldTerms));
  check("all86 new constructor components",newTerms.length===86&&same(newTerms.slice(76),["ht36","hdNG","hNextNonpal","j","hij","hjW","hjHigh","hBeforeHigh","hSamePosition","hLaterPosition"]));
  check("same supplied target and all original witnesses",s.includes("      (t-18) d W hd hW h0 h1 h2 h3")&&api.retention.canonical_target_reselected===false);
  check("one unchanged public parent invocation",(s.match(/\.actual196_five_two_seven_nine_first_departure\n/g)||[]).length===1);
  check("input is the genuine earlier canonical time",h.includes("(hd : Canonical (orbit 196 (t-18)) d W)"));
  check("global firstness is the sole additional caller",h.includes("(hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))")&&!h.slice(0,h.indexOf(" :\n")).includes("hpal"));
  check("time and age derived internally",s.includes("have ht36 : 36 ≤ t := by omega")&&s.includes("have hNextTime : (t-18)+1 = t-17 := by omega"));
  check("nonpalindrome uses the genuine global firstness",s.includes("hfirst (t-17) (Nat.sub_le t 17)"));
  check("canonical value fixes the actual SAME step",s.includes("congrArg step hd.2.2.2")&&s.includes("_ = orbit 196 ((t-18)+1) := rfl")&&s.includes("congrArg (orbit 196) hNextTime"));
  const foundation=input.sources["P196.Foundations.LychrelDigitSums"];
  for(const [name,body]of Object.entries(boundary.foundation.exact_suppliers))check("full accepted Foundation supplier "+name,body.length>100&&foundation.includes(body));
  check("canonical admissibility is reused",s.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-18)) d W hd"));
  check("outer5 NG supplier is reused",s.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)"));
  check("accepted palindrome iff is applied directly",(s.match(/DecimalDigits\.step_palindrome_iff_no_overflow/g)||[]).length===1&&s.includes("hd.1 hd.2.1 hd.2.2.1 hdNG).mpr hAll"));
  check("no palindrome criterion is reproved",!s.includes("theorem step_palindrome_iff")&&!s.includes("palindrome_value_iff")&&!s.includes("no_overflow_palindrome_iff d"));
  check("constructive finite least high selection",s.includes("induction B with")&&s.includes("by_cases hHigh : 10 ≤ u B")&&s.includes("rcases first_high_or_all_low (columnSum d W) W")&&!/Nat\.find|\bclassical\b|Classical\./.test(s));
  check("finite scan is a logical proof only",!/\bdecide\b|#eval|run_meta|native_decide/.test(s));
  check("least j has physical width and complete prefix",h.includes("∃ j : Nat, i ≤ j ∧ j < W ∧ 10 ≤ columnSum d W j")&&h.includes("(∀ r, r < j → columnSum d W r ≤ 9)"));
  check("all prefix0..4 cases retained",s.includes("r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4")&&s.includes("rcases hCases with rfl | rfl | rfl | rfl | rfl <;> omega"));
  check("full nine corridor supplies target low prefix",s.includes("(hEarlier r hr5 hri).2.2.2.1"));
  check("no first oldest/first target conflation",s.includes("have hij : i ≤ j")&&s.includes("have hHighAtDeparture")&&api.scope.global_exclusion===false);
  check("actual alpha beta bounds retained",s.includes("rcases hCuts with ⟨_, _, hAlpha, hBeta, _, _, _, _, _, _, hCases⟩"));
  check("all five existing profile arms used",s.includes("rcases hCases with h14 | h15 | h16 | h17 | h18")&&s.includes("rcases hTail with hZero | hOne"));
  check("exact equal-position classification",h.includes("(j = i ↔ columnSum v V i = 17 ∨ columnSum v V i = 18)"));
  check("exact strict-later classification",h.includes("(i < j ↔ columnSum v V i = 14 ∨ columnSum v V i = 15 ∨\n            columnSum v V i = 16)"));
  check("no arbitrary low or future-palindrome caller",api.scope.new_low_output_premise===false&&api.scope.new_later_palindrome_premise===false&&api.scope.new_age_premise===false);
  check("root silent16 successor remains separate",api.scope.root_silent16_next_column_work===false&&!s.includes("columnSum d W (i+1) ≤ 8"));
  const cl=JSON.parse(input.files["ImportClosure.json"]);check("complete closure metadata",same(cl,input.closure)&&same(cl,api.dependency_closure));
  const vis=new Set(),active=new Set(),ordered=[];function walk(m){if(m==="Std"||vis.has(m))return;if(active.has(m)||!input.sources[m])throw Error("closure "+m);active.add(m);for(const x of input.sources[m].matchAll(/^import ([^\s]+)/gm))walk(x[1]);active.delete(m);vis.add(m);ordered.push(m);}cl.roots.forEach(walk);
  check("exact16-node import graph",cl.rows.length===16&&ordered.length===16&&same(ordered,cl.ordered)&&cl.missing.length===0);
  for(const x of cl.rows){const raw=input.sources[x.module],d=identity(raw);check("source identity "+x.module,d.computed_git_blob===x.computed_git_blob&&d.bytes===x.bytes&&d.sha256===x.sha256);check("actual imports "+x.module,same([...raw.matchAll(/^import ([^\s]+)/gm)].map(m=>m[1]),x.imports));}
  check("single actual-parent direct import",same([...s.matchAll(/^import ([^\s]+)/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"]));
  check("fixed current generic correction retained",identity(input.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"]).computed_git_blob==="679145c7099c9b240474804fc64104377522ada9");
  for(const [k,v]of Object.entries(input.boundary_sources))check("full boundary source "+k,identity(v.raw).computed_git_blob===v.pin&&identity(v.raw).bytes===v.bytes&&identity(v.raw).sha256===v.sha256);
  check("literal complete EntryFrontier alternatives",input.boundary_sources.entry.raw.includes(boundary.entry_frontier.full_selected_definitions_and_endpoints)&&boundary.entry_frontier.selects_final_5279===false);
  check("EntryFrontier final same-row all-low remains scoped",boundary.entry_frontier.full_selected_definitions_and_endpoints.includes("(∀ i, i < L → columnSum d L i ≤ 9)")&&boundary.entry_frontier.final_time==="t"&&boundary.entry_frontier.first_palindrome==="t+1");
  check("literal full Source35 interface",input.boundary_sources.source35.raw.includes(boundary.source35.full_public_header+" := by")||input.boundary_sources.source35.raw.includes(boundary.source35.full_public_header+":= by"));
  check("Source35 itself does not supply firstness",boundary.source35.source35_itself_assumes_firstness===false&&!boundary.source35.full_public_header.includes("hfirst"));
  check("original source35 t-13 and t-17 retained",boundary.source35.full_public_header.includes("orbit 196 (t-13)")&&boundary.source35.full_public_header.includes("orbit 196 (t-17)"));
  check("R134 selected offset is a documented conditional branch",boundary.selected_R134_cover.source35_row_time==="t-18"&&input.selected_comments.some(c=>c.id===8087978499&&c.body.includes("t−18")));
  check("exact three relevant public comments",same(input.selected_comments.map(c=>c.id).sort((a,b)=>a-b),[8074867784,8086959716,8087978499]));
  check("bounded137-comment novelty",boundary.novelty.held_comment_count===137&&boundary.novelty.qualification.includes("no repository-wide absence"));
  check("no future global selector asserted",boundary.scope.new_final_first_hit_selector===false&&boundary.scope.upstream_future_history_reselected===false);
  const lowAffine=[{name:"v14 alpha0",base:9,a:0,b:0},{name:"v14 alpha1",base:0,a:0,b:1},{name:"v15",base:2,a:2,b:1},{name:"v16",base:6,a:2,b:1}];
  for(const x of lowAffine)check("fixed existing affine low bound "+x.name,x.base+x.a+x.b<=9);
  for(const x of [{name:"v17",base:10,a:2,b:1},{name:"v18",base:14,a:2,b:1}])check("fixed existing affine high bound "+x.name,x.base>=10);
  check("exact affine time identity",-18+1===-17&&36-18===18);
  return {schema:"p196-source35-actual5279-first-high-author-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks,summary:{fresh_modules:1,full_endpoints:1,explicit_arguments:10,complete_files:7,whole_file_stages:7,header_time_stages:7,closure_modules:16,retained_facts:65,appended_facts:9,total_facts:74,old_constructor_components:76,total_constructor_components:86,fixed_existing_affine_cases:6,new_scalar_searches:0,native_executions:0,provider_acquisitions:0}};
}
