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


const mod="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh";
const name="actual196_older_third_group3_current_seventh",full=mod+"."+name;
const source=files["ActualElevenOlderThirdGroupThreeCurrentSeventh.lean.txt"],audit=files["ImportedAudit.lean.txt"];
const parent=files["context/parent_M8.lean.txt"],parentAudit=files["context/parent_M8.ImportedAudit.lean.txt"];
const f6=files["context/previous_F6.lean.txt"],n66=files["context/new66.lean.txt"],o66=files["context/Root66.lean.txt"];
const point=files["context/Root24.lean.txt"],pointAudit=files["context/Root24.ImportedAudit.lean.txt"];
const meta=JSON.parse(files["ENDPOINTS.json"]),delta=JSON.parse(files["WHOLE_PARENT_INVERSE.json"]),prov=JSON.parse(files["SOURCE_PROVENANCE.json"]);
const bi=JSON.parse(files["BUILD_INPUTS.json"]),spec=JSON.parse(files["CONSTRUCTION_SPEC.json"]);
for(const pin of input.members)check("Exact complete member "+pin.name,
 typeof files[pin.name]==="string"&&["bytes","sha256","git_blob"].every(k=>H.textPin(files[pin.name])[k]===pin[k]),pin);
const d=sig(source,name),ad=sig(audit,"","example");
const pd=sig(parent,"actual196_older_third_group3_eight_finite_frontier"),pad=sig(parentAudit,"","example");
const ns=sig(n66,"residual_third_f6_three_twelve_next"),os=sig(o66,"residual_third_f6_three_twelve");
const pt=sig(point,"physical_forward_seventh_one_two"),pta=sig(pointAudit,"","example");
const proof=body(source,name),whole=T.split(d.returnType,"∧"),lit=T.split(ad.returnType,"∧");
check("Exact24 public names and order",d.names.length===24&&JSON.stringify(d.names)===JSON.stringify(pd.names),d.names);
check("All original caller types remain byte-identical",d.binderText===pd.binderText);
check("Full literal audit keeps all24 original binders",ad.binderText===pad.binderText&&ad.binderText===d.binderText);
check("Whole current M8 parent is exact first conjunct",whole.length===2&&T.strip(whole[0])===pd.returnType);
check("Whole expanded M8 audit is exact first conjunct",lit.length===2&&T.strip(lit[0])===pad.returnType);
check("New SAME source tail exact inverse",U.one(whole[1],delta.added_current_leaf,"","source inverse")===T.split(pd.returnType,"∧").at(-1));
check("New SAME expanded tail exact inverse",U.one(lit[1],delta.added_current_leaf,"","audit inverse")===T.split(pad.returnType,"∧").at(-1));
check("Inverse file retains literal whole source parent",delta.whole_source_parent===pd.returnType);
check("Inverse file retains literal whole expanded parent",delta.whole_literal_parent===pad.returnType);
check("Entire finite frontier retained in both fresh tails",whole[1].includes(delta.retained_fifteen_leaf)&&lit[1].includes(delta.retained_fifteen_leaf));
check("Full finite leaf copied from build input unchanged",delta.retained_fifteen_leaf===bi.retained_fifteen_leaf);
check("Fresh current clause occurs once per new tail",U.count(whole[1],delta.added_current_leaf)===1&&U.count(lit[1],delta.added_current_leaf)===1);
check("No extra public premise",delta.new_public_premises===0&&meta.qualification.new_caller_premises===0);
check("One public endpoint only",(source.match(/^theorem /gm)||[]).length===1);
check("Exactly three intended imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify([
 "import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier",
 "import P196.Direct196Nongrowth.ResidualThirdThreeTwelveContinuation",
 "import P196.Direct196Nongrowth.CurrentSixForwardSeventhOneTwo"]));
check("Prior F6 is proof provenance and not a fourth import",!source.includes("import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeSixExclusion"));
check("All source options retained",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>source.includes("set_option "+x)));
check("DecimalZeroGap and overflow lexical scope present",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory"));
check("Both source and audit are balanced",U.balanced(source)&&U.balanced(audit));
const clean=source.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
check("No proof placeholder or unsafe shortcut",!/\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b/.test(clean));
check("No unavailable by_contra shorthand",!/\bby_contra\b/.test(clean));
check("Literal audit applies exact full endpoint once",audit.includes("exact "+full+"\n    "+d.names.join(" ")));
for(const marker of ["#check @"+full,"#print "+full,"#print axioms "+full])check("Complete audit query "+marker,audit.includes(marker));
check("Metadata full24 endpoint",meta.module===mod&&meta.full_endpoints===1&&meta.full_arguments[0]===24&&meta.endpoints[0].fully_qualified_name===full);
check("Metadata source and audit whole pins",meta.source.git_blob===H.textPin(source).git_blob&&meta.audit.git_blob===H.textPin(audit).git_blob);
check("Metadata complete public header",meta.endpoints[0].complete_public_header===d.header);
check("Metadata complete expanded header",meta.endpoints[0].complete_literal_audit===ad.header);
check("Current construction is not native acceptance",meta.status==="SOURCE_ONLY_UNCOMPILED"&&["native","host","provider_original","ref"].every(k=>meta.qualification[k]===0));
check("Current new66 peer status remains explicit",prov.qualification.new66_peer_status.includes("independent review pending"));
check("Current parent M8 peer pin not fabricated",prov.qualification.parent_M8_peer_status.includes("no separate completed peer pin"));
const parentPacket=JSON.parse(files["context/parent_M8.SOURCE_PACKET.json"]);
const newPacket=JSON.parse(files["context/new35_66.SOURCE_PACKET.json"]);
check("Genuine exact M8 packet bound",H.textPin(files["context/parent_M8.SOURCE_PACKET.json"]).git_blob==="4a5ba731cdc8bf95b327e25d319efadcb15bf7d2");
check("M8 packet source and audit bound",parentPacket.source.git_blob===H.textPin(parent).git_blob&&parentPacket.audit.git_blob===H.textPin(parentAudit).git_blob);
check("Genuine exact new35/66 packet bound",H.textPin(files["context/new35_66.SOURCE_PACKET.json"]).git_blob==="3aa1764a35cc825f288abae8a8786f19db4708c4");
check("New66 packet source and audit bound",newPacket.endpoints[1].source.git_blob===H.textPin(n66).git_blob&&newPacket.endpoints[1].audit.git_blob===H.textPin(files["context/new66.ImportedAudit.lean.txt"]).git_blob);
check("New35 packet source and audit bound",newPacket.endpoints[0].source.git_blob===H.textPin(files["context/new35.lean.txt"]).git_blob&&newPacket.endpoints[0].audit.git_blob===H.textPin(files["context/new35.ImportedAudit.lean.txt"]).git_blob);
check("New66 exact public domain is original66",ns.names.length===66&&ns.binderText===os.binderText);
check("New66 retains original66 whole return",T.strip(T.split(ns.returnType,"∧")[0])===os.returnType);
check("New66 M3/12 projection is exact",compact(T.at(ns.returnType,[1,2]))==="m6=3∨m6=12");
check("New66 B6=9 projection is exact",compact(T.at(ns.returnType,[2,1,2,2,2,1]))==="b6=9");
check("Root24 exact source and audit",H.textPin(point).git_blob==="3506045564988aca4351b8336669e3b461abb6c5"&&H.textPin(pointAudit).git_blob==="97555652c39a99411e80259d4e2a9013b695535b");
check("Root24 complete public/literal type match",JSON.stringify(pt.groups.map(compact))===JSON.stringify(pta.groups.map(compact))&&pt.returnType===pta.returnType);
check("Root24 arity and explicit branch are exact",pt.names.length===24&&pt.binderText.includes("(f 5=15 ∧ b 6=0) ∨")&&pt.binderText.includes("f 5=6 ∧ b 6=9 ∧ backCarry b P 6=1"));
const rp=JSON.parse(files["context/Root24_independent_91_16.json"]);
check("Root24 independent91+16 exact report reused",H.textPin(files["context/Root24_independent_91_16.json"]).git_blob==="90b9443e9f3056c52ac72174b11e649669628197"&&rp.checks===91&&rp.findings.length===16);
for(const[path,pin,n,f]of [
 ["context/parent_e6cc_independent_299_22.json","574d54851169ff78180d9a4d8f92e993ef2d12f9",299,22],
 ["context/Root66_independent_160_17.json","f701760d77aa1af7648afc72518e67122a3d5fe7",160,17]
]){const r=JSON.parse(files[path]);check("Prior source peer bound without rerun "+n,H.textPin(files[path]).git_blob===pin&&r.passed===n&&r.findings.length===f);}
check("Later exact forward48 peer retained separately",H.textPin(files["context/forward48_independent_333_20.json"]).git_blob==="5a273fda4f285d6fc1ba82284d94b08886e0158c");
const helperNames=["fourth_quadruple","fourth_x_last","same_canonical_next_columns","growing_emission_at","same_actual_adjacent_columns","growing_four_nine_to_fourteen_back"];
for(const n of helperNames)check("Exact literal ce3 private helper "+n,U.decl(source,n)===U.decl(f6,n),H.textPin(U.decl(source,n)));
check("Exactly six private helper declarations",(source.match(/^private theorem /gm)||[]).length===6);
const currentStart=proof.indexOf("    have hAt := of_decide_eq_true");
const currentEnd=proof.indexOf("    exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩",currentStart);
const currentEndLine=proof.indexOf("\n",currentEnd);
const exactF6=proof.slice(currentStart,currentEndLine+1).split("\n").map(s=>s?s.slice(2):s).join("\n");
check("Same F6 proof span only gains two-space indentation",exactF6===bi.new_f6_span);
let reversed=U.one(exactF6,"ResidualThirdThreeTwelveContinuation.residual_third_f6_three_twelve_next","ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve","theorem inverse");
reversed=U.one(reversed,"  exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩\n","  exact hSixForward.2\n","projection inverse");
check("Two-edit F6 inverse equals complete original span",reversed===bi.old_f6_span);
const fp=body(f6,"actual196_older_third_group3_f6_three_twelve");
check("Original F6 span belongs to exact ce3 source",fp.slice(fp.indexOf("  intro hGroup hF6\n")+("  intro hGroup hF6\n").length).trimEnd()+"\n"===bi.old_f6_span);
check("F6 inverse pins exact previous/current spans",delta.f6_transport.old_span.git_blob===H.textPin(bi.old_f6_span).git_blob&&delta.f6_transport.new_span.git_blob===H.textPin(bi.new_f6_span).git_blob);
check("Same66 domain and E-back proof remain unchanged",delta.f6_transport.public66_binders_unchanged&&delta.f6_transport.E_back6_body_unchanged);
const fifth=T.at(pad.returnType,delta.projections.FIFTH.path);
for(const[key,p]of Object.entries(delta.projections)){
 const ancestor=p.parent==="FIFTH"?fifth:pd.returnType;
 check("Exact current parent projection "+key,compact(T.at(ancestor,p.path))===compact(p.type),{path:p.path,type:p.type});
 check("Correct current projection appears "+key,proof.includes(p.term));
}
check("Only one same-parent actual24 call",U.count(proof,"ActualElevenOlderThirdGroupThreeEightFiniteFrontier.actual196_older_third_group3_eight_finite_frontier")===1&&proof.includes("\n      "+d.names.join(" ")));
check("Whole parent returned before any guarded extraction",proof.includes("refine ⟨hCurrent, ?_⟩\n  intro hr6 hD5 hThird"));
check("Exact original SAME witness extraction retained",proof.includes("hUniform, hExistingFifteen⟩ := hExtra hM11")&&proof.includes("hUniform, hExistingFifteen, ?_⟩"));
check("Group guard follows SAME X witness extraction",proof.indexOf("\n  intro hGroup\n")>proof.indexOf("hUniform, hExistingFifteen, ?_⟩"));
check("No second actual24 existence witness selected",!proof.includes("actual196_older_third_group3_f6_three_twelve\n"));
check("F6 implication is internal and not a caller assumption",proof.includes("have hSixBranch : columnSum f U 5 = 6 →")&&!d.binderText.includes("hF6"));
check("No independent M-back6 fixing",!proof.includes("have hMBack")&&!d.binderText.includes("backCarry"));
const adj=U.decl(source,"same_actual_adjacent_columns");
check("Canonical time bridge uses exact public namespace",adj.includes("LychrelCertificates.orbit_add 196 (t-q) 1")&&!adj.includes("Lychrel196.orbit_add"));
check("Canonical time bridge normalizes index explicitly",adj.includes("rw [show t-q+1 = t-(q-1) by omega] at hAt"));
const norm=s=>s.replace(/[ \t]+/g," ").replace(/\n[ \t]*/g,"\n");
const edges=[["KJ",7,"k","j","K","J","hk","hj"],["JC",6,"j","c","J","C","hj","hc"],["CB",5,"c","b","C","B","hc","hb"],["BF",4,"b","f","B","U","hb","hf"],["FA",3,"f","a","U","V","hf","ha"],["AE",2,"a","e","V","W","ha","he"],["ED",1,"e","d","W","L","he","hd"]];
for(const[e,q,x,y,L,W,hx,hy]of edges)check("SAME actual adjacent map "+e,norm(proof).includes("same_actual_adjacent_columns t "+q+" "+x+" "+y+" "+L+" "+W+"\n(by omega) (by decide) "+hx+" "+hy),{source_offset:q,target_offset:q-1,source_width:L,target_width:W});
check("Outer point copies exactly five downstream edge calls",["CB","BF","FA","AE","ED"].every(e=>U.count(proof,"have h"+e+"Map := same_actual_adjacent_columns")===2));
check("Only F6 uses additional KJ and JC maps",U.count(proof,"have hKJMap := same_actual_adjacent_columns")===1&&U.count(proof,"have hJCMap := same_actual_adjacent_columns")===1);
check("Both local time bounds follow same width witness",U.count(proof,"DecimalWidthGrowth.numeric196_width_bounds t")===2&&U.count(proof,"have ht27 : 27 ≤ t := by omega")===2&&U.count(proof,"(orbit 196 t) d z L D hd hz).1")===2);
for(const[n,type]of Object.entries({hNQ:"N = Q",hKQ:"K = Q+1",hJQ:"J = Q+1",hCQ:"C = Q+1",hBQ:"B = Q+1",hUQ:"U = Q+1",hVQ:"V = Q+2",hWQ:"W = Q+3",hCN:"C = N+1",hWU:"W = U+2"}))check("Internal exact width "+n,proof.includes("have "+n+" : "+type+" := by omega"),type);
const expected66=[
"(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)","(columnSum m N)","T","Q",
"hxAdm","hwAdm","hvAdmQ","hsAdmQ","(by omega)","hQT","hXGrow","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ",
"(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroup","hVPrefix","hSPrefix","hM5","hLast",
"(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","(columnSum a V)","(columnSum e W)",
"hmQ","hkQ","hjQ","hcQ","hbQ","hfQ","haQ","heQ","hMGrowQ","hKZeroQ","hJZeroQ","hCZeroQ","hBZeroQ","hFGrowQ","hAGrowQ",
"hMKQ","hKJQ","hJCQ","hCBQ","hBFQ","hFAQ","hAEQ","hKLow","hJLow","hCLow","hBLow","hKBackQ","hJBackQ","hCBackQ","hBBackQ","hF6","hA14","hEBackQ"];
const tag66="ResidualThirdThreeTwelveContinuation.residual_third_f6_three_twelve_next";
const at66=proof.indexOf(tag66),end66=proof.indexOf("    exact ⟨hSixForward.",at66);
const call66=args(proof.slice(at66+tag66.length,end66).trim()),map66={};
check("One exact complete new66 application",U.count(proof,tag66)===1&&call66.length===66);
for(let j=0;j<66;j++){map66[ns.names[j]]=call66[j];check("New66 actual argument "+(j+1)+" "+ns.names[j],compact(call66[j])===compact(expected66[j]),{parameter:ns.names[j],argument:call66[j]});}
check("F6 returns M3/12 plus B9 and correlated B-back",proof.includes("exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩"));
check("Actual E emission uses current D5",proof.includes("(hEDMap 5 (by omega)).trans hD5"));
check("Exact E-back6 bridge remains in F6 body",norm(proof).includes("(columnSum e W) W heAdm (by omega) hEGrow hEFour hE9\nhELowFive hEBackFour hEDFive"));
check("Exact E-back6 sent to same66",map66.hEBack6==="hEBackQ");
const cert=JSON.parse(files["ANALYTIC_E_BACK_BRIDGE.json"]);
for(const row of cert.combinations){const coeff=cert.variables.map((_,j)=>cert.equations.reduce((a,e,k)=>a+row.weights[k]*e.coeff[j],0)),rhs=cert.equations.reduce((a,e,k)=>a+row.weights[k]*e.rhs,0);check("Preserved linear E-back certificate "+row.name,JSON.stringify(coeff)===JSON.stringify(row.coeff)&&rhs===row.rhs,{coeff,rhs});}
const conditional=T.strip(delta.retained_fifteen_leaf.slice(1).trim()),arrows=T.split(conditional,"→"),fifteenReturn=arrows.slice(2).join("→");
check("Retained F15 conditional keeps exactly W group and F15",arrows.length===3&&compact(arrows[0])==="wordPrefix(columnSumwQ)6=[1,6,8,5,6,14]"&&compact(arrows[1])==="columnSumfU5=15");
check("Exact retained F15 C-output projection",compact(T.at(fifteenReturn,[1,1,2,2,2,1]))==="nextColumns(columnSumcC)(N+1)6=0");
check("F15 C-output instantiated on same N+1=C",proof.includes("simpa only [hCN] using\n          (hExistingFifteen hGroup hFifteen.1).1.1.2.2.2.1"));
check("F15 C output transported to actual B6",proof.includes("(hCBMap 6 (by omega)).symm.trans hCOutput"));
check("F15 branch preserves F15 and B0",proof.includes("exact Or.inl ⟨hFifteen.1, hB6⟩"));
check("F6 branch gets B9 from same66",proof.includes("have hSixFrame := hSixBranch hSix.1")&&proof.includes("exact Or.inr ⟨hSix.1, hSixFrame.2.1, hBackU⟩"));
check("F6 back cut normalized only by actual B=U",proof.includes("simpa only [hUB] using hSixFrame.2.2"));
check("B5 upper bound preserves both original correlated rows",proof.includes("columnSum b B 5 = 2 := hSix.2.2.2.1")&&proof.includes("columnSum b B 5 = 7 := hFifteen.2.2.2.1"));
check("E4 derived from retained r6 and E prefix",U.count(proof,"change columnSum e W 4 = r-2 at hAtFour")===2&&U.count(proof,"simpa only [hr6] using hAtFour")===2);
const expected24=["(columnSum b B)","(columnSum f U)","(columnSum a V)","(columnSum e W)","(columnSum d L)","U","hbU","hfAdm","haU","heU","(by omega)","hBZeroU","hFGrow","hAGrowU","hEGrowU","hBF6","hFA6","hAE6","hED6","hB5","hA14","hEFour","hE9","hBranch"];
const tag24="CurrentSixForwardSeventhOneTwo.physical_forward_seventh_one_two";
const at24=proof.indexOf(tag24),end24=proof.indexOf("\n  exact ⟨(fun hF6",at24);
const call24=args(proof.slice(at24+tag24.length,end24).trim()),map24={};
check("One complete point24 application",U.count(proof,tag24)===1&&call24.length===24);
for(let j=0;j<24;j++){map24[pt.names[j]]=call24[j];check("Root24 actual argument "+(j+1)+" "+pt.names[j],compact(call24[j])===compact(expected24[j]),{parameter:pt.names[j],argument:call24[j]});}
for(const[n,eq,from]of [["hbU","hUB","hbAdm"],["haU","hVU","haAdm"],["heU","hWU","heAdm"],["hBZeroU","hUB","hBZero"],["hAGrowU","hVU","hAGrow"],["hEGrowU","hWU","hEGrow"]])check("Actual Root24 width normalization "+n,proof.includes("simpa only ["+eq+"] using "+from));
for(const[n,eq,from]of [["hBF6","hUB","hBFMap"],["hAE6","hVU","hAEMap"],["hED6","hWU","hEDMap"]])check("Actual Root24 edge normalization "+n,proof.includes("simpa only ["+eq+"] using "+from+" 6 (by omega)"));
check("Root24 F→A map uses original U exactly",proof.includes("hFAMap 6 (by omega)"));
const pointMap={b:"(columnSum b B)",f:"(columnSum f U)",a:"(columnSum a V)",e:"(columnSum e W)",d:"(columnSum d L)",P:"U"};
const pointApplied=U.replaceNames(pt.returnType,pointMap);
check("New consequence returns full applied Root24 type",delta.root24.complete_return_type===pointApplied&&delta.added_current_leaf.includes("("+pointApplied+")"));
const newConditional=T.strip(delta.added_current_leaf.trim().slice(1).trim()),newArrows=T.split(newConditional,"→");
check("Only existing W group guards both F5 consequences",newArrows.length===2&&compact(newArrows[0])==="wordPrefix(columnSumwQ)6=[1,6,8,5,6,14]");
const newConj=T.split(newArrows[1],"∧");
check("F6 M alternative is implication on conclusion side",newConj.length===2&&compact(T.strip(newConj[0]))==="columnSumfU5=6→columnSummN6=3∨columnSummN6=12");
check("Both F5 alternatives get complete current E/D point",T.strip(newConj[1])===pointApplied);
check("D6=1/2 remains a literal full result field",compact(T.at(pointApplied,[2,1]))==="(columnSumdL)6=1∨(columnSumdL)6=2");
check("E6=D6+10 remains literal full result field",compact(T.at(pointApplied,[2,2,1]))==="(columnSumeW)6=(columnSumdL)6+10");
check("Complete final proof returns both promised conjuncts",proof.trim().endsWith("exact ⟨(fun hF6 => (hSixBranch hF6).1), hPoint⟩"));
const rebuilt=new Function(files["build_source.js"])()(bi);
for(const[k,p]of Object.entries({source:"ActualElevenOlderThirdGroupThreeCurrentSeventh.lean.txt",audit:"ImportedAudit.lean.txt",delta:"WHOLE_PARENT_INVERSE.json",provenance:"SOURCE_PROVENANCE.json",endpoints:"ENDPOINTS.json"}))check("Whole deterministic construction "+k,rebuilt[k]===files[p],H.textPin(rebuilt[k]));
const parameterTypes=(sg,map)=>sg.groups.flatMap(group=>{const c=group.indexOf(":"),names=group.slice(1,c).trim().split(/\s+/),type=group.slice(c+1,-1).trim();return names.map(name=>({name,type,actual:map[name],instantiated_type:U.replaceNames(type,map)}));});
const findings=[
 {topic:"scope",finding:"The original24 domain and entire actual M8 parent are retained literally."},
 {topic:"finite frontier",finding:"The complete existing F15/M8 finite6/3 frontier remains inside the SAME returned tuple and is also present in the whole first conjunct."},
 {topic:"same witnesses",finding:"The proof extracts the existing J/K/M/S/V/W/X record once and appends a consequence to it; no alternate actual existence witness is selected."},
 {topic:"guards",finding:"r6, D5=14, third prefix, M1=11 and group3 W-prefix remain conclusion-side. F5=6 is an internal implication, not a new public premise."},
 {topic:"both F5 arms",finding:"Original correlated cases give either F5=6/B5=2 or F5=15/B5=7; both feed the one Root24 endpoint."},
 {topic:"F6 proof reuse",finding:"The previous ce3 construction is preserved with exactly the same66 public-call replacement and result projection changes, plus indentation."},
 {topic:"E-back6",finding:"The internal E4=4/E5=9/low5=0/back4=0/growth/currentD5=14 bridge remains literal and its linear certificate is retained."},
 {topic:"new66",finding:"The new supplier has the exact old66 binder list and retains its whole result. Its checked projections provide M3/12 and B6=9."},
 {topic:"B back6",finding:"The actual F6 correlated row supplies B-back6=1; no independent M-back6 value is fixed."},
 {topic:"F15",finding:"The retained common25 projection gives next C6=0 and the SAME canonical C→B map gives B6=0."},
 {topic:"clock",finding:"All adjacent maps use actual canonical time offsets and the qualified orbit_add helper; no new physical map premise is added."},
 {topic:"width",finding:"N>=13, L=N+4, C=N+1, B=U, V=U+1 and W=U+2 are inherited or internally derived."},
 {topic:"time",finding:"The original numeric-width witness supplies t>=27 before adjacent canonical joins."},
 {topic:"point24",finding:"All24 point arguments are mapped to actual B/F/A/E/D with unchanged source widths and actual grow/nongrow cuts."},
 {topic:"current consequence",finding:"The result retains E6=11 or12, D6=1 or2, E6=D6+10, current E cuts and both correlated F5 branches."},
 {topic:"audit",finding:"The full literal audit preserves the whole previous expanded type and expands the new point result directly."},
 {topic:"helpers",finding:"All six private helpers are copied literally from the frozen ce3 source; no new scalar table or recurrence is introduced."},
 {topic:"authority",finding:"Root24 independent91+16 and prior299+22/160+17/333+20 records are bound without rerunning those reviews."},
 {topic:"pending dependencies",finding:"The frozen new35/66 and M8 packet peer-pending labels are preserved; no missing independent/native approval is invented."},
 {topic:"validation",finding:"Whole-source/audit reconstruction, exact inverses, public arities, argument maps and symbolic projections are DATA checks rather than Lean elaboration."},
 {topic:"execution",finding:"No host, Lean/native, original-provider, candidate, activation or ref action occurred."},
 {topic:"readiness",finding:"The complete new source is ready for independent source review; compilation and native acceptance remain separate."}
];
return {schema:"p196-actual-group3-current-seventh-author-review-v1",status:"PASS_SOURCE_DATA_ONLY",author:"Support",
 passed:checks.length,findings,checks,module:mod,endpoint:full,arguments:d.names,source:H.textPin(source),audit:H.textPin(audit),
 complete_public_header:d.header,complete_literal_audit:ad.header,
 exact66_parameter_map:parameterTypes(ns,map66),exact24_parameter_map:parameterTypes(pt,map24),
 whole_parent_inverse:H.textPin(files["WHOLE_PARENT_INVERSE.json"]),
 author_harness_history:{original_checker:"2caadfdd09f0c6d82424a325114b97049c2856d3",first_failure:"Root24 complete public/literal type match",correction:"Compare parsed ordered binder groups modulo whitespace; the audit puts P on a separate line. Full return type remains byte-identical.",source_audit_unchanged:true},
 dependency_reviews:{Root24:H.textPin(files["context/Root24_independent_91_16.json"]),Root66:H.textPin(files["context/Root66_independent_160_17.json"]),e6cc:H.textPin(files["context/parent_e6cc_independent_299_22.json"]),forward48:H.textPin(files["context/forward48_independent_333_20.json"])},
 qualification:{native:0,host:0,provider_original:0,ref:0,independent_review_pending:true,old_reviews_reused_not_reexecuted:true,no_new_scalar_census:true}};
