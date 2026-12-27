"use strict";
const {H,U,T}=new Function(input.engine+input.tree_parser+"return {H,U,T};")();
const files=input.files,checks=[];
function check(name,pass,evidence=null){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
const compact=s=>s.replace(/\s+/g,"");
function sig(s,name,kind="theorem"){
 const re=kind==="example"?/^example\b/gm:new RegExp("^(?:private )?"+kind+" "+U.esc(name)+"\\b","gm"),m=re.exec(s);if(!m)throw Error("signature "+name);
 const start=m.index,after=start+m[0].length,st=[],cl={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let j=after;j<s.length;j++){const c=s[j];if(!st.length&&colon<0&&c===":"&&s[j+1]!=="=")colon=j;if(!st.length&&s.slice(j,j+2)===":="){end=j;break;}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==cl[c])throw Error("header delimiters");}
 if(colon<0||end<0)throw Error("header boundary "+name);
 const binderText=s.slice(after,colon),groups=[],names=[];
 for(let j=0;j<binderText.length;){if(/\s/.test(binderText[j])){j++;continue;}const a=j,stack=[binderText[j++]];if(!"([{".includes(stack[0]))throw Error("binder token");while(stack.length&&j<binderText.length){const c=binderText[j++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==cl[c])throw Error("binder delimiters");}const g=binderText.slice(a,j),at=g.indexOf(":");if(at<0)throw Error("binder type");groups.push(g);names.push(...g.slice(1,at).trim().split(/\s+/));}
 return{start,after,colon,end,header:s.slice(start,end),binderText,groups,names,returnType:s.slice(colon+1,end).trim()};
}
function body(s,n,kind="theorem"){const d=sig(s,n,kind),tail=s.slice(d.end+2),end=tail.search(/^#print|^end /m);return(end<0?tail:tail.slice(0,end)).trim();}
function defBody(s,n){const d=U.decl(s,n),at=d.indexOf(":=");if(at<0)throw Error("definition "+n);return d.slice(at+2).trim();}
function args(s){const out=[],close={")":"(","]":"[","}":"{"};let j=0;while(j<s.length){while(j<s.length&&/\s/.test(s[j]))j++;if(j===s.length)break;const a=j;if("([{".includes(s[j])){const st=[s[j++]];while(st.length&&j<s.length){const c=s[j++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==close[c])throw Error("call argument");}if(st.length)throw Error("unclosed argument");}else while(j<s.length&&!/\s/.test(s[j]))j++;out.push(s.slice(a,j));}return out;}

const s=files["source.lean"],au=files["ImportedAudit.lean"],meta=JSON.parse(files["ENDPOINTS.json"]),old=files["zero26.lean"],oldAu=files["zero26.audit.lean"],current=files["current_zero.lean"],supplier=files["forward48.lean"],foundation=files["Foundation.lean"];
for(const p of input.members)check("Exact whole review member "+p.name,typeof files[p.name]==="string"&&["bytes","sha256","git_blob"].every(k=>H.textPin(files[p.name])[k]===p[k]),p);
const name="residual_third_f6_three_twelve",mod="P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion",d=sig(s,name),ad=sig(au,"","example"),od=sig(old,"residual_third_zero_nine_frontier"),oad=sig(oldAu,"","example"),cd=sig(current,"residual_third_zero_nine_frontier");
const n48="physical_zero_zero_nine_block",n30="physical_zero_one_zero_one_forward_cases",d48=sig(supplier,n48),d30=sig(supplier,n30);
check("Exact Root66 source identity",H.textPin(s).git_blob==="f6cd684f39241c71656274ab4f13cb925270c4d1");
check("Exact full66 interface",d.names.length===66&&JSON.stringify(d.names)===JSON.stringify(meta.argument_names),d.names);
check("Original26 ordered arguments retained",JSON.stringify(d.names.slice(0,26))===JSON.stringify(od.names));
check("Original26 complete binder groups retained",d.groups.slice(0,od.groups.length).map(compact).join("|")===od.groups.map(compact).join("|"));
check("Exactly40 added downstream arguments",d.names.length-od.names.length===40);
check("Audit whole66 domain exact",ad.binderText===d.binderText);
const result=T.split(d.returnType,"∧"),auditResult=T.split(ad.returnType,"∧");
check("Complete old zero result retained",result.length===2&&T.strip(result[0])===od.returnType);
check("Complete old literal audit retained",auditResult.length===2&&T.strip(auditResult[0])===oad.returnType);
check("Only new result is M6=3 or12",compact(T.strip(result[1]))==="m6=3∨m6=12"&&compact(T.strip(auditResult[1]))==="m6=3∨m6=12");
check("Current successor old26 API/proof unchanged",U.decl(current,"residual_third_zero_nine_frontier")===U.decl(old,"residual_third_zero_nine_frontier"));
const oldReview=JSON.parse(files["zero322_review.json"]),sharedReview=JSON.parse(files["shared309_review.json"]);
check("Old322+25 bound without rerun",H.textPin(files["zero322_review.json"]).git_blob==="218000ddaa981b75bd2a8bdaa106d7d33ff6c95c"&&oldReview.passed===322&&oldReview.findings.length===25);
check("Current shared309+21 bound without rerun",H.textPin(files["shared309_review.json"]).git_blob==="80b220d13e265dcb46c6a959eaa804e562ba735f"&&sharedReview.passed===309&&sharedReview.findings.length===21);
check("Exact two dependency imports",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier","import P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock"]));
check("Same current generic namespace",current.includes("namespace P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier"));
check("Exact forward30 and48 supplier arities",d30.names.length===30&&d48.names.length===48);
check("Forward supplier exact namespace",supplier.includes("namespace P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock"));
check("Single public endpoint/no private reproof",(s.match(/^theorem /gm)||[]).length===1&&!s.includes("private theorem"));
check("All required namespaces explicit",s.includes("OverflowCarryNormalization")&&s.includes("DecimalZeroGap")&&s.includes("open P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier"));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Unchanged option "+option,s.includes("set_option "+option));
const clean=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"");
check("No sorry/axiom/native escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
check("No extra M6-zero/low/back public premise",!d.binderText.includes("m 6=0")&&!d.binderText.includes("m 6 = 0")&&!d.names.includes("hMLow6")&&!d.binderText.includes("backCarry m"));
check("F5=6 remains explicit generic premise",d.groups.includes("(hF5 : f 5=6)"));
check("No fixed width or selected index added",!d.names.includes("selected")&&!d.groups.some(x=>/:\s*(?:P|Q)\s*=\s*\d+\)/.test(x)));
for(const q of ["#check @","#print ","#print axioms "])check("Audit qualified query "+q,au.includes(q+mod+"."+name));
check("Full66 audit direct exact application",compact(au.slice(ad.end+2))===compact("by exact "+mod+"."+name+" "+d.names.join(" ")));
check("Audit has no unexpanded exit/pair predicates",!ad.returnType.includes("ExitRows")&&!ad.returnType.includes("NinePair"));
check("Metadata source-only full1/66",meta.full===1&&meta.arguments===66&&meta.native===0&&meta.status==="SOURCE_ONLY_UNCOMPILED");
check("Metadata original/current dependency pins honest",meta.source_pins.zero_source===H.textPin(old).git_blob&&meta.source_pins.zero_audit===H.textPin(oldAu).git_blob&&meta.source_pins.forward_source===H.textPin(supplier).git_blob&&meta.source_pins.forward_audit===H.textPin(files["forward48.audit.lean"]).git_blob);


const proof=s.slice(d.end+2,s.indexOf("#print axioms",d.end)).trim();
function segment(after,before){const p=proof.indexOf(after);if(p<0)throw Error("call start "+after);const q=proof.indexOf(before,p+after.length);if(q<0)throw Error("call end "+before);return proof.slice(p+after.length,q).trim();}
const oldArgs=args(segment("ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier","  have hForwardRoom"));
check("Exact old26 application",JSON.stringify(oldArgs)===JSON.stringify(od.names),oldArgs);
const args48=args(segment("OlderThirdZeroDepartureNineBlock.physical_zero_zero_nine_block","    have hLower"));
const want48=["m","k","j","c","b","f","a","e","Q","1","hm","hk","hj","hc","hb","hf","ha","he","hForwardRoom","hMGrow","hKZero","hJZero","hCZero","hBZero","hFGrow","hAGrow","hMK","hKJ","hJC","hCB","hBF","hFA","hAE","hM5Form","hMLow6","hKLow6","hJLow6","hCLow6","hBLow6","hKBack6","hJBack6","hCBack6","hBBack6","hF5","hA5","hEBack6","hZero","hM7"];
check("Exact full48 application",JSON.stringify(args48)===JSON.stringify(want48)&&args48.length===48,args48);
const args30=args(segment("OlderThirdZeroDepartureNineBlock.physical_zero_one_zero_one_forward_cases","  refine ⟨hOld"));
const want30=["m","k","j","c","b","Q","1","hm","hk","hj","hc","hb","(by omega)","hMGrow","hKZero","hJZero","hCZero","(hMK 6 (by omega))","(hKJ 6 (by omega))","(hJC 6 (by omega))","(hCB 6 (by omega))","hM5Form","hMLow6","hKLow6","hJLow6","hCLow6","hKBack6","hJBack6","hCBack6","hBBack6"];
check("Exact full30 application",JSON.stringify(args30.map(compact))===JSON.stringify(want30.map(compact))&&args30.length===30,args30);
function typedGroups(groups){return groups.flatMap(g=>{const at=g.indexOf(":");return g.slice(1,at).trim().split(/\s+/).map(n=>({name:n,type:g.slice(at+1,-1).trim()}));});}
const environment=Object.fromEntries(typedGroups(d.groups).map(x=>[x.name,x.type]));
Object.assign(environment,{"1":"Nat",hForwardRoom:"8 < Q",hM5Form:"m 5 = 6+9*1",hMLow6:"carry m 6 = 1",hZero:"m 6 = 0",hM7:"m 7 = 0","(by omega)":"6 < Q","(hMK 6 (by omega))":"nextColumns m Q 6=k 6","(hKJ 6 (by omega))":"nextColumns k (Q+1) 6=j 6","(hJC 6 (by omega))":"nextColumns j (Q+1) 6=c 6","(hCB 6 (by omega))":"nextColumns c (Q+1) 6=b 6"});
const callMaps=[];
for(const [label,callee,call] of [["full48",d48,args48],["full30",d30,args30]]){
 const binders=typedGroups(callee.groups),map=Object.fromEntries(callee.names.map((n,i)=>[n,call[i]]));
 for(let i=0;i<binders.length;i++){const formal=binders[i],argument=call[i],expected=U.replaceNames(formal.type,map),actual=environment[argument];check(label+" typed argument "+formal.name,typeof actual==="string"&&compact(expected)===compact(actual),{argument,required_type:expected,provided_type:actual});}
 callMaps.push({supplier:label,arguments:call.map((argument,i)=>({parameter:callee.names[i],argument}))});
}
check("Forward room internally derived",proof.includes("have hForwardRoom : 8 < Q := by omega")&&d.groups.some(x=>compact(x)==="(hroom:7<P)")&&d.groups.some(x=>compact(x)==="(hwidth:Q=P+1)"));
check("M5=15 represented at g1 internally",proof.includes("have hM5Form : m 5 = 6+9*1 := by omega")&&d.groups.includes("(hm5 : m 5 = 15)"));
for(const t of ["have hMLow6 : carry m 6 = 1 := by","column_equation m 5","output_bounded m 5","carry_bounded m Q hm.2.2.1 5 (by omega)","simp only [Nat.reduceAdd] at heq","rw [hm5] at heq"])check("Internal M-low6 proof "+t,proof.includes(t));
check("Foundation helpers exist at exact supplier",H.textPin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&foundation.includes("theorem column_equation")&&foundation.includes("theorem output_bounded")&&foundation.includes("theorem carry_bounded"));
const mLowSolutions=[];for(const inCarry of[0,1])for(let out=0;out<=9;out++)for(let low=0;low<=1;low++)if(out+10*low===15+inCarry)mLowSolutions.push({inCarry,out,low});
check("Exact bounded low-carry solutions",mLowSolutions.length===2&&mLowSolutions.every(x=>x.low===1),{solutions:mLowSolutions,universal_bound:"10*low <=15+inCarry<=16 forces low<=1; output<=9 forces low>=1."});
function projection(path){return path.split(".").filter(Boolean).map(Number);}
const zeroProjection=projection(".1.2.2.2.1"),zeroConditional=T.at(od.returnType,zeroProjection),zeroValue=T.strip(zeroConditional.slice(zeroConditional.indexOf("→")+1));
check("Old zero branch projection exact",compact(T.split(zeroConditional,"→")[0])==="m6=0"&&proof.includes("hOld.1.2.2.2.1 hZero"));
check("SAME M7 zero projection exact",compact(T.at(zeroValue,projection(".2.2.2.2.2.2.2.1")))==="m7=0"&&proof.includes("hZeroColumns.2.2.2.2.2.2.2.1"));
const upperConditional=T.at(od.returnType,[2]),upperValue=T.strip(upperConditional.slice(upperConditional.indexOf("→")+1));
check("SAME M8 upper projection exact",compact(T.at(upperValue,[1]))==="m8≤4"&&proof.includes("(hOld.2 hZero).1"));
const lowerMatch=proof.match(/have hLower : 9 ≤ m 8 := hForward((?:\.[12])+)/);check("Full48 lower projection present",!!lowerMatch);
check("SAME M8 lower projection exact",compact(T.at(d48.returnType,projection(lowerMatch[1])))==="9≤m8",{path:lowerMatch[1]});
check("M6 zero used only inside contradiction branch",proof.includes("have hNoZero : m 6 ≠ 0 := by\n    intro hZero")&&proof.indexOf("intro hZero")<proof.indexOf("hM7 : m 7 = 0"));
check("Old M9 rejection projection exact",compact(T.at(od.returnType,projection(".1.2.2.1")))==="m6≠9"&&proof.includes("hOld.1.2.2.1 hNine.1"));
const fourCases=T.split(d30.returnType,"∨");
check("Full30 exact four M6 alternatives",fourCases.length===4&&JSON.stringify(fourCases.map(x=>compact(T.split(T.strip(x),"∧")[0])))===JSON.stringify(["m6=0","m6=3","m6=9","m6=12"]));
for(const t of ["refine ⟨hOld, ?_⟩","rcases hCases with hZero | hThree | hNine | hTwelve","False.elim (hNoZero hZero.1)","Or.inl hThree.1","False.elim (hOld.1.2.2.1 hNine.1)","Or.inr hTwelve.1"])check("Final complete case elimination "+t,proof.includes(t));
check("No reselected M or new existential histories",!proof.includes("Classical.choose")&&!proof.includes("Canonical")&&!proof.includes("obtain ⟨"));


check("Metadata old26 groups exact",JSON.stringify(meta.old26_domain)===JSON.stringify(od.groups));
check("Metadata extra groups exact",JSON.stringify(meta.additional_groups)===JSON.stringify(d.groups.slice(od.groups.length)));
const bi=JSON.parse(files["BUILD_INPUTS.json"]);
check("Frozen builder exact source inputs",bi.zero_source===old&&bi.zero_audit===oldAu&&bi.forward_source===supplier&&bi.forward_audit===files["forward48.audit.lean"]);
const rebuilt=new Function("input",files["build_source.js"])(bi);
check("Builder complete source byte-exact",rebuilt.source===s,H.textPin(s));
check("Builder complete audit byte-exact",rebuilt.audit===au,H.textPin(au));
check("Builder complete metadata byte-exact",JSON.stringify(rebuilt.metadata,null,2)+"\n"===files["ENDPOINTS.json"]);
const again=new Function("input",files["build_source.js"])(bi);
check("Two whole source constructions identical",JSON.stringify(again)===JSON.stringify(rebuilt));
check("No existing source/audit altered",H.textPin(old).git_blob==="3730040e2ae1d538d614958ad4251254d0a98b5a"&&H.textPin(oldAu).git_blob==="db5eecf0693b4a17b0db1d6a7ca346adc597c45d"&&H.textPin(current).git_blob==="4fef2b20c202ec291321d403231b82fbe72d87ee");
const findings=[
 {topic:"Scope",finding:"One new generic full1/66 composition. Its original upstream26 fields remain and40 explicit downstream frame arguments are added. No actual24 caller, native run, or global branch exclusion is claimed here."},
 {topic:"Old authority",finding:"The exact zero26 source/audit and completed independent322+25 review are bound without rerunning that checker."},
 {topic:"Current module compatibility",finding:"The current shared module4fef and completed309+21 review are also bound. Its old26 declaration/proof is literal, so the source-only dependency upgrade preserves this call."},
 {topic:"Whole conclusion",finding:"The complete original zero-frontier conclusion is retained as the first conjunct. Only M6=3 or12 is appended; all former correlated rows and finite histories remain."},
 {topic:"Forward hypotheses",finding:"The source explicitly assumes the eight downstream admissibility/width frames, seven transitions, clocks, actual low/reflected cuts, F5=6, A5=14, and E-back6=1. It does not silently derive these generic premises."},
 {topic:"No circular zero premise",finding:"M6=0 is introduced only locally for contradiction. Neither M6=0, M7=0, M-low6=1 nor M-back6 is an added caller hypothesis."},
 {topic:"Internal low carry",finding:"M5=15, the bounded incoming carry, the column equation, and output<=9 force M-low6=1. This matches the forward supplier's g=1 instance."},
 {topic:"Internal room",finding:"Original7<P and Q=P+1 give8<Q, covering the forward48 domain and all six-column projections used by forward30."},
 {topic:"Typed supplier maps",finding:"Every argument of the exact forward48 and forward30 applications is checked against its fully substituted domain. The maps use the same m/k/j/c/b/f/a/e and N=Q, g=1."},
 {topic:"Same zero columns",finding:"The old zero-branch projection supplies M7=0 on the same m. Its other conditional conjunct supplies M8<=4 on that same m; no row is replaced."},
 {topic:"Lower-bound join",finding:"The forward48 projection is exactly9<=M8. Combined with the unchanged upper4 it eliminates the local M6=0 case."},
 {topic:"Remaining cases",finding:"Forward30 supplies precisely M6=0/3/9/12. Zero is rejected by the bound join; nine is rejected by the old upstream theorem. Both3 and12 remain."},
 {topic:"Literal audit",finding:"The full66 audit has identical binders, the whole independently reviewed expanded old result, the exact new conclusion, qualified queries, and a complete66-argument application."},
 {topic:"Source API",finding:"The required lexical namespaces are explicit; the proof uses bounded natural arithmetic and exact conjunction projections. No concrete Lean API or index-normalization blocker was found."},
 {topic:"Reproduction",finding:"Two executions of the immutable constructor reproduce the complete source, audit, and metadata bytes. The review separately checks all immutable input pins and the proof/application structure."},
 {topic:"Supplier status",finding:"Forward30/48 source eccf2927 and its literal audit are bound as the new dependency; Root coordinates their separate independent mathematics review, currently assigned to verification_route. This composition review does not duplicate or claim that verdict."},
 {topic:"Readiness",finding:"Source-only composition passes. Lean compilation, same-object kernel replay, imported audit, resource behavior, and any actual24 attachment remain separate tasks."}
];
return{
 schema:"p196-independent-group3-forward-zero-exclusion-review-v1",
 status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICAL_COMPOSITION_NATIVE_PENDING",
 reviewer:"support_witness_lean",passed:checks.length,findings,checks,
 source:H.textPin(s),audit:H.textPin(au),metadata:H.textPin(files["ENDPOINTS.json"]),
 module:mod,endpoint:name,full_endpoints:1,argument_count:66,arguments:d.names,complete_public_header:d.header,complete_literal_audit:ad.header,
 retained_parent:{source:H.textPin(old),audit:H.textPin(oldAu),independent_review:H.textPin(files["zero322_review.json"]),passed:322,findings:25,reused_without_rerun:true,whole_result:true},
 current_zero_module:{source:H.textPin(current),review:H.textPin(files["shared309_review.json"]),passed:309,findings:21,old26_literal:true,reused_without_rerun:true},
 forward_dependency:{source:H.textPin(supplier),audit:H.textPin(files["forward48.audit.lean"]),full30_header:d30.header,full48_header:d48.header,separate_peer_review_owner:"verification_route; coordinated by Root",separate_peer_verdict_not_claimed_here:true},
 call_maps:callMaps,
 projection_bindings:{old_zero:zeroProjection,M7:projection(".2.2.2.2.2.2.2.1"),old_M8_upper:[2,1],forward_M8_lower:projection(lowerMatch[1]),old_M9_exclusion:projection(".1.2.2.1")},
 independent_arithmetic:{low_M6_solutions:mLowSolutions,zero_obstruction:"9<=m8<=4 is impossible for Nat; both bounds name the same m and index8.",remaining_M6:[3,12]},
 construction:{builder:H.textPin(files["build_source.js"]),input:H.textPin(files["BUILD_INPUTS.json"]),all_three_outputs_exact:true,two_whole_constructions_exact:true},
 qualification:{source_only:true,native:0,host:0,provider_original:0,ref:0,admission:false,no_actual24_review:true,no_full_word_census:true,no_global_P196_exclusion:true,no_forward_supplier_peer_claim:true}
};
