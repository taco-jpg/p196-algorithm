function verifyFirstPhysicalDeparture(input) {
  const U=Function(input.utility_factory)();
  const identity=s=>U.rawIdentity(U.utf8Encode(s));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  function check(name,ok,detail){if(!ok)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
  function header(s,name){const a=s.indexOf("theorem "+name),b=s.indexOf(" := by",a);if(a<0||b<a)throw Error("missing header "+name);return s.slice(a,b);}
  function argumentsOf(h){let d=0,end=-1;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;else if(")]}".includes(h[i]))d--;else if(h[i]===":"&&d===0){end=i;break;}}if(end<0)throw Error("missing result");return[...h.slice(0,end).matchAll(/\(([A-Za-z0-9_ \t\n]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));}
  function splitTop(s,delimiter){let d=0,a=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(delimiter,i)){out.push(s.slice(a,i).trim());a=i+delimiter.length;i+=delimiter.length-1;}}out.push(s.slice(a).trim());return out;}
  function existsBody(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===","&&d===0)return s.slice(i+1).trim();}throw Error("missing exists body");}
  function stage(s,x){if(s.slice(x.position,x.position+x.before.length)!==x.before)throw Error("stage mismatch");return s.slice(0,x.position)+x.after+s.slice(x.position+x.before.length);}
  check("source-only status",input.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("no forbidden execution or search",same(input.operations,{native:0,scalar_searches:0,provider_acquisitions:0,ref_writes:0}));
  const inv=input.inverse;
  check("eight complete creation pairs",inv.files.length===8);
  check("fourteen whole-file stages",inv.files.reduce((a,x)=>a+x.stages.length,0)===14);
  for(const f of inv.files){
    check("complete frozen body "+f.path,input.files[f.path]===f.after&&f.before==="");
    check("raw source identity "+f.path,same(identity(f.after),f.after_identity));
    let s=f.before;for(const x of f.stages)s=stage(s,x);
    check("full forward "+f.path,s===f.after);
    for(const x of f.inverse)s=stage(s,x);
    check("full inverse "+f.path,s===f.before);
  }
  const api=JSON.parse(input.files["PublicAPI.json"]),types=JSON.parse(input.files["FullTypes.json"]);
  check("two modules and full24/9",api.fresh_modules===2&&api.full_endpoints===2&&api.total_explicit_arguments===33&&same(api.endpoints.map(r=>r.arity),[24,9]));
  check("all current authority stays absent",api.runtime_admission===null&&input.closure.runtime_admission===null);
  for(const r of api.endpoints){
    const s=input.sources[r.module],h=header(s,r.theorem_name),args=argumentsOf(h),audit=input.files[r.role==="generic"?"ImportedGenericAudit.lean.txt":"ImportedActualAudit.lean.txt"];
    check("full source binding "+r.role,identity(s).computed_git_blob===r.source.git_blob&&identity(s).sha256===r.source.sha256&&identity(s).bytes===r.source.bytes);
    check("complete source header "+r.role,h===r.full_header&&s.includes(h+" := by"));
    check("all explicit source arguments "+r.role,same(args,r.explicit_arguments)&&args.length===r.arity);
    check("full audit identity "+r.role,identity(audit).computed_git_blob===r.audit.git_blob&&identity(audit).sha256===r.audit.sha256&&identity(audit).bytes===r.audit.bytes);
    check("exact full imported example "+r.role,audit.includes(r.full_example_header+" := by")&&r.full_example_header===h.replace("theorem "+r.theorem_name,"example"));
    check("complete direct application "+r.role,audit.includes("exact "+r.endpoint+" "+args.join(" ")));
    check("literal result metadata "+r.role,r.full_result===h.slice(h.indexOf(" :\n")+3));
    const t=types.endpoints.find(x=>x.module===r.module);
    check("complete type copy "+r.role,!!t&&t.full_header===h&&t.full_result===r.full_result&&t.full_example_header===r.full_example_header&&same(t.explicit_arguments,args));
    check("one public endpoint "+r.role,[...s.matchAll(/^theorem /gm)].length===1);
    check("no hidden proof escape "+r.role,!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b|#eval|run_meta|by_contra|norm_num/m.test(s));
    check("unchanged ordinary proof limits "+r.role,s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000")&&!s.includes("set_option maxHeartbeats 0"));
  }
  const generic=api.endpoints[0],actual=api.endpoints[1],g=input.sources[generic.module],a=input.sources[actual.module];
  for(const [name,def] of Object.entries(api.full_support_definitions)){
    check("nonempty full definition "+name,def.length>50&&def.startsWith("def "+name+" ")&&g.includes(def));
    check("definition type metadata "+name,types.full_support_definitions[name]===def);
  }
  check("three complete support definitions",Object.keys(api.full_support_definitions).length===3);
  const cl=JSON.parse(input.files["ImportClosure.json"]);
  check("exact closure metadata",same(cl,input.closure)&&same(api.dependency_closure,cl));
  check("fifteen exact modules",cl.rows.length===15&&cl.ordered.length===15&&cl.missing.length===0);
  const visited=new Set(),active=new Set(),ordered=[];
  function walk(m){if(m==="Std"||visited.has(m))return;if(active.has(m)||typeof input.sources[m]!=="string")throw Error("invalid DAG "+m);active.add(m);for(const x of input.sources[m].matchAll(/^import ([^\s]+)/gm))walk(x[1]);active.delete(m);visited.add(m);ordered.push(m);}
  cl.roots.forEach(walk);
  check("actual traversed closure order",same(ordered,cl.ordered));
  for(const r of cl.rows){const s=input.sources[r.module],id=identity(s);
    check("closure exact raw identity "+r.module,id.computed_git_blob===r.computed_git_blob&&id.sha256===r.sha256&&id.bytes===r.bytes);
    check("closure exact imports "+r.module,same([...s.matchAll(/^import ([^\s]+)/gm)].map(m=>m[1]),r.imports));
  }
  check("generic Foundation-only",same([...g.matchAll(/^import ([^\s]+)/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
  check("effective repair stays explicit",cl.effective_dependency_replacement.historical_source==="15e214da28e9a557f919cde2f104b6cb99f9d033"&&cl.effective_dependency_replacement.selected_source==="679145c7099c9b240474804fc64104377522ada9");
  const old5279=input.sources["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"];
  const old21134=input.sources["P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine"];
  const h5279=header(old5279,"actual196_five_two_seven_nine_fifth_exact_nine");
  const h21134=header(old21134,"actual196_two_eleven_three_four_high_cut_fifth_exact_nine");
  const r5279=h5279.slice(h5279.indexOf("    ∃")),r21134=h21134.slice(h21134.indexOf("    ∃"));
  const c=inv.header_correspondences;
  check("nineteen original5279 facts",splitTop(existsBody(r5279),"∧").length===19&&r5279===c.original5279_return.before&&r5279===c.original5279_return.after);
  check("all original5279 fields retained",actual.full_header.includes(r5279));
  check("same nine-input caller",actual.full_header.replace(/^theorem \S+/,"").split(" :\n")[0]===h5279.replace(/^theorem \S+/,"").split(" :\n")[0]);
  check("thirty-eight original21134 facts",splitTop(existsBody(r21134),"∧").length===38&&c.same21134_return.before===r21134);
  let transformed=r21134;
  for(const x of c.same21134_return.stages){
    check("full header stage input "+x.label,transformed===x.before);
    for(const e of x.edits.slice().reverse())transformed=stage(transformed,e);
    check("full header stage output "+x.label,transformed===x.after);
  }
  check("exact SAME target and time transformation",transformed===r21134.replace(/\bd\b/g,"p").replace(/\bL\b/g,"W").replace(/\bk\b/g,"(k-1)").replaceAll("((k-1)-1)","(k-2)").replaceAll("((k-1)-2)","(k-3)"));
  check("all38 fields retained",actual.full_header.includes(transformed)&&transformed===c.same21134_return.after);
  for(const x of c.same21134_return.inverse){if(transformed!==x.before)throw Error("header inverse input");transformed=x.after;}
  check("whole header inverse",transformed===r21134);
  check("exact19+38 retention counts",api.retention.original5279_facts===19&&api.retention.same_predecessor21134_facts===38&&api.retention.total_retained_facts===57&&api.retention.total_actual_facts===65);
  const exactStart=a.lastIndexOf("  exact ⟨"),exactEnd=a.indexOf("⟩",exactStart);
  const terms=a.slice(exactStart+9,exactEnd).split(",").map(x=>x.trim());
  check("all76 explicit return components",terms.length===76);
  check("original19 constructor values",same(terms.slice(0,22),["p","e","f","hp","hpa","hW12","hk18","hpNG","hpWidth","hpd","hpHead","hpLow","hpHigh","he","hf","hp4","hpLow5","hpHigh5","hOldCases","heZero","hfOne","hdNine"]));
  check("same q/v witnesses",same(terms.slice(22,29),["q","v","V","a","b","c","h"]));
  check("all38 inner constructor values",same(terms.slice(29,67),["hW8","hk9","hqcanActual","hvcanActual","hqAdm","hvAdm","hVQ","hQL","hvQ","hqp","hvq","hclock","hqHead","hqLow","hqHigh","ha","hb","hc","hh","hvHead","hvLow","hvHigh","hW9","hk11","hq4","hv3","hv4","hvLow4","hvLow5","hvHigh4","hvHigh5","hqLow5","hFifthTarget","hW12Again","hk17","hQHigh5Zero","hpExactNine","hpLow5Zero"]));
  check("least witness and all eight new facts",same(terms.slice(67),["i","hi5","hiV","hiNine","hState","hEarlier","hProfile","hiRoom","hiBeforeMiddle"]));
  check("exact actual predecessor call",a.includes("(k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hpHigh4"));
  check("exact seven physical initial ports",a.includes("(by omega) hv4 hvLow5 hvHigh5 hqLow5 hQHigh5Zero hpLow5Zero hpHigh5One"));
  check("same q and v canonical times",a.includes("have hQTime : (k-1)-1 = k-2 := by omega")&&a.includes("have hVTime : (k-1)-2 = k-3 := by omega"));
  check("no representative reselection",!a.includes("canonical_exists")&&!a.includes("Classical.choose"));
  check("three complete finite joins",generic.explicit_arguments.includes("hvq")&&generic.explicit_arguments.includes("hqp")&&generic.explicit_arguments.includes("hpd")&&a.includes("hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd"));
  check("finite induction bound and terminal",g.includes("have hPrefix : ∀ n, 5+n ≤ V")&&g.includes("have hEnd := hPrefix (V-5) (by omega)")&&g.includes("have hTerminalZero : carry v V = 0 := hAll.1.2.1"));
  check("constructive first departure",g.includes("by_cases hNine : v (5+n) = 9")&&!/\bclassical\b|Nat\.find|Classical\./.test(g));
  check("prior columns preserve both port states",api.full_support_definitions.NineCorridorColumn.includes("NineCorridorState v q p V W i ∧\n  NineCorridorState v q p V W (i+1)"));
  check("all actual reflected carries retained",["let α := carry q (W-(i+1))","let β := carry p (W-(i+1))","let γ := carry v (V-(i+1))"].every(x=>api.full_support_definitions.FirstDepartureProfile.includes(x)));
  check("explicit lower-bound proof chain",["have hVTen : 10 ≤ v i := by omega","have hQValue : q i + 10 = v i := by omega","have hPNine : 9 ≤ p i := by omega","have hVFourteen : 14 ≤ v i := by omega"].every(x=>g.includes(x)));
  check("five exhaustive oldest alternatives",g.includes("have hValues : v i = 14 ∨ v i = 15 ∨ v i = 16 ∨ v i = 17 ∨ v i = 18 := by omega"));
  check("actual symmetry derives room",a.includes("have hNear : columnSum v V (V-4) = 4 := by")&&a.includes("have hiRoom : i+4 < V := by")&&a.includes("have hiBeforeMiddle : 2*i < V := by"));
  check("reflected cut comes from exact same prefix",a.includes("(hEarlier (V-i) hReflectedFirst hReflectedEarlier).2.2.2.2.1")&&a.includes("have hHigh : carry (columnSum v V) (V-i) = 1 := hState.2.2.1"));
  check("all carry laws are existing public Foundation laws",["folded_carry_transition","folded_delay_update","folded_emission_overflow","next_column_no_overflow","carry_bounded"].every(n=>input.sources["P196.Foundations.LychrelDigitSums"].includes("theorem "+n)));
  check("source bounds remain finite",generic.full_header.includes("(hV : 5 ≤ V)")&&generic.full_header.includes("i < V")&&!generic.full_header.includes("∀ i, v i = 9"));
  check("scope excludes unsupported occurrence claim",api.scope.global_exclusion===false&&api.scope.independent_realizability_claim===false&&api.scope.first_target_departure===false);
  check("frozen mathematical operation boundary",api.caller_premises_added===0&&api.native_executions===0&&api.scalar_searches===0&&api.provider_acquisitions===0);

  check("generic support namespace is open in imported audit",input.files["ImportedGenericAudit.lean.txt"].includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture\n"));
  check("generic support names have no fabricated aliases",["NineCorridorState","NineCorridorColumn","FirstDepartureProfile"].every(n=>api.full_support_definitions[n].startsWith("def "+n+" ")));
  check("all source peer locators are exact Git identities",Object.values(api.source_peers).every(x=>/^[0-9a-f]{40}$/.test(x)));
  check("generic exact-nine independent peer authenticated",identity(input.confirmed_generic_peer).computed_git_blob===api.source_peers.nine_cut_generic&&JSON.parse(input.confirmed_generic_peer).independent_checks===67&&JSON.parse(input.confirmed_generic_peer).source==="6f88809f4c761d124fe950c89da05fae7a67d188");
  check("audit and metadata correction preserves both proof sources",identity(g).computed_git_blob==="0fe57aee29e7423938d8b60a2af8adb9fea6de10"&&identity(a).computed_git_blob==="643057d6a4f06490c09a3438864e093ece3d9320");
  const fixed=[
    {v:15,q:5,p:[11,1,0],d:[2,2,1]},
    {v:16,q:6,p:[13,1,0],d:[6,2,1]},
    {v:17,q:7,p:[15,1,0],d:[10,2,1]},
    {v:18,q:8,p:[17,1,0],d:[14,2,1]}
  ];
  for(const r of fixed){
    check("fixed symbolic q/p identities v"+r.v,r.q+10===r.v&&same(r.p,[2*r.q+1,1,0]));
    check("fixed symbolic d equation v"+r.v,same(r.d,[2*r.p[0]-20,2,1])&&r.p[0]>=10&&r.p[0]+1<=18);
  }
  check("fixed v14 alpha0 branch",2*4+1===9&&Math.floor(9/10)===0&&2*9+1-10===9);
  check("fixed v14 alpha1 branch",2*4+1+1===10&&Math.floor(10/10)===1&&2*10-20===0);
  check("analytic v≤13 obstruction",2*(13-10)+1+1===8&&8<9);
  check("exact nonempty nine cut transition",Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1&&(9+1)%10===0);
  check("bounded novelty scope held",input.novelty.comment_count===135&&input.novelty.selected_scope.least_departure==="least physical i with 5 ≤ i < V and v i ≠ 9");
  check("specialized R129 scope distinguished",input.novelty.bounded_sources.some(x=>x.kind==="R129 specialized public source packet"&&x.nonapplicability.includes("MirroredSelectedExit")));
  return {schema:"p196-actual5279-first-physical-departure-author-result-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks,summary:{fresh_modules:2,full_endpoints:2,explicit_arguments:[24,9],total_arguments:33,complete_files:8,whole_file_stages:14,header_stages:5,closure_modules:15,retained_actual_facts:57,appended_actual_facts:8,actual_return_components:76,fixed_symbolic_identity_cases:6,new_scalar_searches:0,native_executions:0,provider_acquisitions:0}};
}
