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

const source=files["ActualElevenOlderThirdGroupThreeSixExclusion.lean.txt"];
const audit=files["ImportedAudit.lean.txt"],meta=JSON.parse(files["ENDPOINTS.json"]);
const delta=JSON.parse(files["WHOLE_PARENT_INVERSE.json"]),provenance=JSON.parse(files["SOURCE_PROVENANCE.json"]);
const parent=files["context/parent.lean.txt"],parentAudit=files["context/parent.ImportedAudit.lean.txt"];
const common=files["context/Root66.lean.txt"],commonAudit=files["context/Root66.ImportedAudit.lean.txt"];
const zero=files["context/zero26.lean.txt"],currentZero=files["context/current_zero.lean.txt"];
const foundation=files["context/Foundation.lean.txt"];
for(const pin of input.members)check("Exact input member "+pin.name,
  typeof files[pin.name]==="string"&&["bytes","sha256","git_blob"].every(k=>H.textPin(files[pin.name])[k]===pin[k]),pin);
const name="actual196_older_third_group3_f6_three_twelve",mod="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeSixExclusion",full=mod+"."+name;
const d=sig(source,name),ad=sig(audit,"","example");
const pd=sig(parent,"actual196_older_third_group3_forward_necessity"),pad=sig(parentAudit,"","example");
const cd=sig(common,"residual_third_f6_three_twelve");
const proof=body(source,name),whole=T.split(d.returnType,"∧"),literal=T.split(ad.returnType,"∧");
check("Public endpoint keeps exact24 ordered names",d.names.length===24&&JSON.stringify(d.names)===JSON.stringify(pd.names),d.names);
check("Public24 complete binder text is literal",d.binderText===pd.binderText);
check("Literal audit24 complete domain is inherited",ad.binderText===pad.binderText&&ad.binderText===d.binderText);
check("Whole public parent is exact first conjunct",whole.length===2&&T.strip(whole[0])===pd.returnType);
check("Whole expanded audit parent is exact first conjunct",literal.length===2&&T.strip(literal[0])===pad.returnType);
check("New SAME record source inverse exact",U.one(whole[1],delta.added_six_leaf,"","source six inverse")===delta.old_source_tail);
check("New SAME record literal inverse exact",U.one(literal[1],delta.added_six_leaf,"","audit six inverse")===delta.old_literal_tail);
check("Source inverse points to complete previous tail",delta.old_source_tail===T.split(pd.returnType,"∧").at(-1));
check("Audit inverse points to complete previous literal tail",delta.old_literal_tail===T.split(pad.returnType,"∧").at(-1));
check("Only appended consequence has group3 and F5=6 guards",compact(delta.added_six_leaf)==="∧(wordPrefix(columnSumwQ)6=[1,6,8,5,6,14]→columnSumfU5=6→columnSummN6=3∨columnSummN6=12)");
check("Existing F15 entire leaf remains literal",whole[1].includes(delta.retained_fifteen_leaf)&&literal[1].includes(delta.retained_fifteen_leaf));
check("Exactly one new F6 clause in each fresh tail",U.count(whole[1],delta.added_six_leaf)===1&&U.count(literal[1],delta.added_six_leaf)===1);
check("One public theorem and no public helper broadening",(source.match(/^theorem /gm)||[]).length===1);
check("Two exact imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify([
"import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeForwardNecessity",
"import P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion"]));
check("All options preserved",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>source.includes("set_option "+x)));
check("Actual namespaces include backCarry and overflow",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory"));
check("Balanced source and literal audit",U.balanced(source)&&U.balanced(audit));
const clean=source.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
check("No admission placeholders or native-only proof shortcut",!(/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(clean)));
check("No unavailable classical shorthand",!(/\bby_contra\b/.test(clean)));
check("Full literal example applies exact endpoint once",audit.includes("exact "+full+"\n    "+d.names.join(" ")));
for(const marker of ["#check @"+full,"#print "+full,"#print axioms "+full])check("Audit contains "+marker,audit.includes(marker));
check("Metadata names full24 contract",meta.module===mod&&meta.full_endpoints===1&&meta.full_arguments[0]===24&&meta.endpoints[0].fully_qualified_name===full);
check("Metadata source and audit exact",meta.source.git_blob===H.textPin(source).git_blob&&meta.audit.git_blob===H.textPin(audit).git_blob);
check("Metadata complete public and literal headers exact",meta.endpoints[0].complete_public_header===d.header&&meta.endpoints[0].complete_literal_audit===ad.header);
check("Whole inverse source and audit exact",delta.source.git_blob===H.textPin(source).git_blob&&delta.audit.git_blob===H.textPin(audit).git_blob);
check("Native and independent source approval not invented",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.qualification.native===0&&meta.qualification.host===0&&meta.qualification.ref===0);
const parentReview=JSON.parse(files["context/parent_independent_299_22.json"]);
const coreReview=JSON.parse(files["context/Root66_independent_160_17.json"]);
check("Exact parent299+22 authority reused without rerun",H.textPin(files["context/parent_independent_299_22.json"]).git_blob==="574d54851169ff78180d9a4d8f92e993ef2d12f9"&&parentReview.passed===299&&parentReview.findings.length===22);
check("Exact Root66 independent160+17 authority reused",H.textPin(files["context/Root66_independent_160_17.json"]).git_blob==="f701760d77aa1af7648afc72518e67122a3d5fe7"&&coreReview.passed===160&&coreReview.findings.length===17);
check("Separate48 review is not credited here",provenance.qualification.separate_full48_peer.includes("Separate supplier review"));
check("Common66 exact frozen source/audit",H.textPin(common).git_blob==="f6cd684f39241c71656274ab4f13cb925270c4d1"&&H.textPin(commonAudit).git_blob==="b670390c8886229d2adacc111e4e144460361fd2");
check("Current zero successor keeps old26 theorem/proof",U.decl(zero,"residual_third_zero_nine_frontier")===U.decl(currentZero,"residual_third_zero_nine_frontier"));
const buildInput=JSON.parse(files["BUILD_INPUTS.json"]);
for(const n of ["fourth_quadruple","fourth_x_last","same_canonical_next_columns"])check("Literal parent private helper "+n,U.decl(source,n)===U.decl(parent,n));
check("Literal general growing emission helper",U.decl(source,"growing_emission_at")===U.decl(zero,"growing_emission_at"));
check("New adjacent helper exact authored input",U.decl(source,"same_actual_adjacent_columns").trim()===buildInput.adjacent_helper.trim());
check("New E carry helper exact authored input",U.decl(source,"growing_four_nine_to_fourteen_back").trim()===buildInput.eback_helper.trim());
check("Literal correlated prefix extraction reused",proof.includes(buildInput.prefix_block.trim()));
check("Literal SAME upstream transport reused",proof.includes(buildInput.upstream_block.trim()));
const fifth=T.at(pad.returnType,delta.projections.FIFTH.path);
for(const[key,p]of Object.entries(delta.projections)){
 const ancestor=p.parent==="FIFTH"?fifth:pd.returnType;
 check("Exact inherited projection "+key,compact(T.at(ancestor,p.path))===compact(p.type),{path:p.path,type:p.type});
 check("Concrete source projection used "+key,proof.includes(p.term));
}
check("E4 uses exact fifth prefix under retained r6",proof.includes("congrArg (fun z : List Nat => z[4]!) hEPrefix")&&proof.includes("change columnSum e W 4 = r-2 at hAtFour")&&proof.includes("simpa only [hr6] using hAtFour"));
check("E growth comes from slot3 of actual base clock",proof.includes("congrArg (fun z : List Nat => z[3]!) hClock")&&proof.includes("change carry (columnSum e W) W = 1 at hAtThree"));
check("F6 picks exact correlated future cuts",proof.includes("exact ⟨hKBack, hCBack, hBBack⟩")&&proof.includes("(hFifteen.1.symm.trans hF6)")&&proof.includes("(15 : Nat) ≠ 6"));
check("No new independent M back6 field",!proof.includes("have hMBack")&&!d.binderText.includes("backCarry"));
check("Same original guarded witness tuple retained",proof.includes("hUniform, hExistingFifteen⟩ := hExtra hM11")&&proof.includes("hUniform, hExistingFifteen, ?_⟩"));
check("Original parent called with all24 current arguments",proof.includes("actual196_older_third_group3_forward_necessity\n      "+d.names.join(" ")));
check("New guard appears only after same witness extraction",proof.indexOf("intro hGroup hF6")>proof.indexOf("hUniform, hExistingFifteen, ?_⟩"));
const adjacent=U.decl(source,"same_actual_adjacent_columns"),as=sig(source,"same_actual_adjacent_columns");
check("Adjacent helper has exact canonical source/target times",as.binderText.includes("orbit 196 (t-q)")&&as.binderText.includes("orbit 196 (t-(q-1))")&&as.binderText.includes("q ≤ t")&&as.binderText.includes("0 < q"));
check("Qualified accepted orbit_add namespace",adjacent.includes("LychrelCertificates.orbit_add 196 (t-q) 1")&&!adjacent.includes("Lychrel196.orbit_add"));
check("Explicit natural index equality before canonical map",adjacent.includes("rw [show t-q+1 = t-(q-1) by omega] at hAt")&&adjacent.includes("exact same_canonical_next_columns"));
const edges=[["KJ",7,"k","j","K","J","hk","hj"],["JC",6,"j","c","J","C","hj","hc"],["CB",5,"c","b","C","B","hc","hb"],["BF",4,"b","f","B","U","hb","hf"],["FA",3,"f","a","U","V","hf","ha"],["AE",2,"a","e","V","W","ha","he"],["ED",1,"e","d","W","L","he","hd"]];
for(const[e,q,a,b,L,W,ha,hb]of edges)check("SAME canonical adjacent edge "+e,
 proof.includes("same_actual_adjacent_columns t "+q+" "+a+" "+b+" "+L+" "+W+"\n    (by omega) (by decide) "+ha+" "+hb),
 {source_time:"t-"+q,target_time:"t-"+(q-1),input_width:L,output_width:W});
check("Internal t27 uses same numeric width witness",proof.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&proof.includes("(orbit 196 t) d z L D hd hz).1")&&proof.includes("have ht27 : 27 ≤ t := by omega"));
for(const [n,type]of Object.entries({hNQ:"N = Q",hKQ:"K = Q+1",hJQ:"J = Q+1",hCQ:"C = Q+1",hBQ:"B = Q+1",hUQ:"U = Q+1",hVQ:"V = Q+2",hWQ:"W = Q+3"}))
 check("Internal actual width "+n,proof.includes("have "+n+" : "+type+" := by omega"),type);
const expectedArguments=[
"(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)","(columnSum m N)","T","Q",
"hxAdm","hwAdm","hvAdmQ","hsAdmQ","(by omega)","hQT","hXGrow","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ",
"(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroup","hVPrefix","hSPrefix","hM5","hLast",
"(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","(columnSum a V)","(columnSum e W)",
"hmQ","hkQ","hjQ","hcQ","hbQ","hfQ","haQ","heQ","hMGrowQ","hKZeroQ","hJZeroQ","hCZeroQ","hBZeroQ","hFGrowQ","hAGrowQ",
"hMKQ","hKJQ","hJCQ","hCBQ","hBFQ","hFAQ","hAEQ","hKLow","hJLow","hCLow","hBLow","hKBackQ","hJBackQ","hCBackQ","hBBackQ","hF6","hA14","hEBackQ"];
const callTag="ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve";
const at=proof.indexOf(callTag),end=proof.indexOf("\n  exact hSixForward.2",at);
const callArgs=args(proof.slice(at+callTag.length,end).trim());
check("One complete Root66 application",U.count(proof,callTag)===1&&callArgs.length===66&&cd.names.length===66);
const rootMap={};for(let j=0;j<cd.names.length;j++)rootMap[cd.names[j]]=callArgs[j];
for(let j=0;j<cd.names.length;j++)check("Root66 argument "+(j+1)+" "+cd.names[j],compact(callArgs[j])===compact(expectedArguments[j]),{parameter:cd.names[j],argument:callArgs[j]});
const parameterTypes=[];for(const group of cd.groups){const c=group.indexOf(":"),names=group.slice(1,c).trim().split(/\s+/),type=group.slice(c+1,-1).trim();for(const n of names)parameterTypes.push({name:n,type,actual:rootMap[n],instantiated_type:U.replaceNames(type,rootMap)});}
const constants={hKLow6:"hKLow",hJLow6:"hJLow",hCLow6:"hCLow",hBLow6:"hBLow",hKBack6:"hKBackQ",hJBack6:"hJBackQ",hCBack6:"hCBackQ",hBBack6:"hBBackQ",hF5:"hF6",hA5:"hA14",hEBack6:"hEBackQ"};
for(const [name,arg]of Object.entries(constants))check("Actual correlated field supplied "+name,rootMap[name]===arg);
for(const[n,eq,from]of [["hKBackQ","hKQ","hFutureCuts.1"],["hJBackQ","hJQ","hJBack"],["hCBackQ","hCQ","hFutureCuts.2.1"],["hBBackQ","hBQ","hFutureCuts.2.2"],["hEBackQ","hWQ","hEBack.2"]])
 check("Reflected width normalization "+n,proof.includes("simpa only ["+eq+"] using "+from));
check("Actual E emission uses same D and original D5",proof.includes("(hEDMap 5 (by omega)).trans hD5"));
check("E helper consumes all inherited fields",proof.includes("(columnSum e W) W heAdm (by omega) hEGrow hEFour hE9\n    hELowFive hEBackFour hEDFive"));
const eb=U.decl(source,"growing_four_nine_to_fourteen_back"),es=sig(source,"growing_four_nine_to_fourteen_back");
check("E private helper states exact two reflected cuts",compact(es.returnType)==="backCarryqW5=1∧backCarryqW6=1"&&es.names.length===10);
check("E helper uses actual low and reflected equations",eb.includes("back_column_equation q W 4 hq.2.2.2.1")&&eb.includes("back_column_equation q W 5 hq.2.2.2.1")&&eb.includes("backCarry_bounded q W 6 hq.2.2.1"));
check("E helper normalizes numeric successor indices",eb.includes("simp only [Nat.reduceAdd] at hBackEqFour hBackEqFive"));
check("E output simplification uses literal low5 zero",eb.includes("simpa only [output, hNine, hLowFive]"));
check("E helper has no extra future-column premise",es.names.join(",")==="q,W,hq,hW,hg,hFour,hNine,hLowFive,hBackFour,hNext");
const cert=JSON.parse(files["ANALYTIC_BRIDGE.json"]);
for(const row of cert.combinations){
 const coeff=cert.variables.map((_,j)=>cert.equations.reduce((sum,e,k)=>sum+row.weights[k]*e.coeff[j],0));
 const rhs=cert.equations.reduce((sum,e,k)=>sum+row.weights[k]*e.rhs,0);
 check("Exact linear carry elimination "+row.name,JSON.stringify(coeff)===JSON.stringify(row.coeff)&&rhs===row.rhs,{coeff,rhs});
}
check("Final E-bound implication is exact nonnegative arithmetic",cert.combinations[1].coeff[3]===1&&cert.combinations[1].coeff[4]===-1&&cert.combinations[1].rhs===-1&&cert.final_order.includes("back6<=1"));
for(const[n,argsCount]of [["carry_bounded",5],["output_bounded",2],["folded_emission_overflow",5],["back_column_equation",5],["backCarry_bounded",4]]){
 const fd=sig(foundation,n);check("Foundation public API bound "+n,fd.names.length===argsCount,{arguments:fd.names});
}
check("Accepted Admissible symmetry and bound projections",foundation.includes("(∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))"));
check("Full actual result is the common66 new conjunct",proof.trim().endsWith("exact hSixForward.2"));
const rebuilt=new Function(files["build_source.js"])()(JSON.parse(files["BUILD_INPUTS.json"]));
for(const[k,p]of Object.entries({source:"ActualElevenOlderThirdGroupThreeSixExclusion.lean.txt",audit:"ImportedAudit.lean.txt",delta:"WHOLE_PARENT_INVERSE.json",provenance:"SOURCE_PROVENANCE.json",endpoints:"ENDPOINTS.json"}))check("Whole deterministic source reconstruction "+k,rebuilt[k]===files[p],H.textPin(rebuilt[k]));
const findings=[
{topic:"scope",finding:"New full24 consumer preserves all original binders and the entire e6cc conclusion."},
{topic:"same witnesses",finding:"The new clause uses the exact returned J/K/M/S/V/W/X tuple, not an independent existence witness."},
{topic:"guard",finding:"r=6, D5=14, third H-prefix, M1=11, group3 W-prefix and F5=6 remain conclusion-side guards."},
{topic:"F15",finding:"The complete previous F15 common25 and seventh34 leaf remains literal and is returned intact."},
{topic:"free cut",finding:"No M-back6 hypothesis or independent value is introduced."},
{topic:"upstream",finding:"The correlated prefix extraction and actual X/W/V/S/M transport are copied literally from the reviewed parent."},
{topic:"time",finding:"Retained N>=13 and L=N+4 support the existing numeric-width derivation t>=27."},
{topic:"canonical joins",finding:"Seven adjacent canonical maps K/J/C/B/F/A/E/D are derived with a single factored orbit_add helper."},
{topic:"width",finding:"N=Q and K=J=C=B=U=Q+1,V=Q+2,W=Q+3 are internal consequences."},
{topic:"clock",finding:"Actual B/F/A/E clock supplies E growth; FifthHistory supplies E-low5=0 and E-back4=0."},
{topic:"E bridge",finding:"E4=4,E5=9 and actual next E5=D5=14 force E-back5=E-back6=1 by linear reflected equations."},
{topic:"F6 cuts",finding:"The exact F6 correlated row supplies K/C back6=0 and B/J back6=1; the incompatible F15 row is eliminated by a typed numeral contradiction."},
{topic:"Root66",finding:"All66 ordered actual arguments are bound, including every width, map, low cut and reflected cut."},
{topic:"mathematics",finding:"The new conclusion is M6=3 or12, inherited from reviewed Root66 after completing its actual frame."},
{topic:"audit",finding:"The inherited literal audit is preserved whole; the fresh clause contains only the explicit M6 alternative."},
{topic:"data validation",finding:"Source/audit/metadata/inverse reconstruction and exact linear-combination checks are data checks, not Lean compilation."},
{topic:"supplier authority",finding:"Parent299+22 and Root66 composition160+17 are reused without rerun. The separate full48 peer review is not credited by this author."},
{topic:"execution",finding:"No host, Lean/native, provider-original, candidate or ref action occurred; independent source review and native remain pending."}
];
return {schema:"p196-actual-group3-f6-author-review-v1",status:"PASS_SOURCE_DATA_ONLY",author:"Support",passed:checks.length,findings,checks,
 module:mod,endpoint:full,arguments:d.names,source:H.textPin(source),audit:H.textPin(audit),
 complete_public_header:d.header,complete_literal_audit:ad.header,
 inverse:H.textPin(files["WHOLE_PARENT_INVERSE.json"]),parameter_map:parameterTypes,
 dependency_reviews:{parent:H.textPin(files["context/parent_independent_299_22.json"]),Root66:H.textPin(files["context/Root66_independent_160_17.json"])},
 qualification:{native:0,host:0,provider_original:0,ref:0,independent_review_pending:true,no_new_scalar_census:true,old_reviews_reused_not_reexecuted:true}};
