const checks=[];
const check=(name,ok,evidence=null)=>{checks.push({name,passed:!!ok,evidence});if(!ok)throw Error(name);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
const pin=s=>({bytes:HASH.utf8(s).length,sha256:HASH.sha256(HASH.utf8(s)),git_blob:HASH.gitBlob(HASH.utf8(s))});
const P=JSON.parse(INPUT.candidate_packet_text),F=Object.fromEntries(Object.entries(P.files).map(([k,v])=>[k,v.content]));
const B=JSON.parse(F["BUILD_INPUTS.json"]),M=JSON.parse(F["ENDPOINTS.json"]);
const source=F["ActualElevenOlderThirdSixthFourteen.lean.txt"],audit=F["ImportedAudit.lean.txt"];
check("Genuine whole candidate packet exact",eq(pin(INPUT.candidate_packet_text),INPUT.candidate_pin)&&INPUT.candidate_pin.git_blob==="f77f9d2cd3fd76d2fc22891f78327beeb7c327ba");
for(const [name,f]of Object.entries(P.files))check("Full member pin: "+name,eq(pin(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
check("Candidate source exact ef75",pin(source).git_blob==="ef75b0f03c403659821a2ea3bc271eb1e54510c5"&&eq(pin(source),M.source));
check("Candidate audit exact5a707",pin(audit).git_blob==="5a707963926895e29acc61c52c40490df1e564b4"&&eq(pin(audit),M.audit));
function typeHead(s,n){const a=s.indexOf("theorem "+n);if(a<0)throw Error("theorem "+n);return s.slice(a,s.indexOf(":=",a)).trimEnd();}
function exampleType(s){const a=s.indexOf("example\n");if(a<0)throw Error("example");return s.slice(a,s.indexOf(":=",a)).trimEnd();}
function splitType(h){let d=0;for(let i=h.indexOf("\n");i<h.length;i++){if("([{".includes(h[i]))d++;else if(")]}".includes(h[i]))d--;else if(h[i]===":"&&d===0)return{domain:h.slice(h.indexOf("\n")+1,i).trim(),conclusion:h.slice(i+1).trim()};}throw Error("outer type colon");}
function args(domain){let d=0,a=-1,out=[];for(let i=0;i<domain.length;i++){if(domain[i]==="("){if(d++===0)a=i;}else if(domain[i]===")"&&--d===0)out.push(...domain.slice(a+1,i).split(":")[0].trim().split(/\s+/));}return out;}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,z=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){z=i;break;}}if(z!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function splitTop(s,op){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===op&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("top operator "+op);}
function balanced(s){const st=[],pairs={")":"(","]":"[","}":"{"};for(const ch of s){if("([{".includes(ch))st.push(ch);else if(")]}".includes(ch)){if(!st.length||st.pop()!==pairs[ch])return false;}}return st.length===0;}
const name="actual196_older_third_sixth_fourteen",pname="actual196_older_third_sixth_frontier";
const head=typeHead(source,name),current=splitType(head),priorHead=typeHead(B.parent_source,pname),prior=splitType(priorHead),original=splitType(typeHead(B.accepted_original_source,"actual196_older_incoming_forks"));
const auditHead=exampleType(audit),currentAudit=splitType(auditHead),priorAudit=splitType(exampleType(B.parent_audit));
const currentPair=splitTop(current.conclusion,"∧"),auditPair=splitTop(currentAudit.conclusion,"∧"),extra=currentPair[1];
const expectedArgs=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
check("Exact all24 public argument names",eq(args(current.domain),expectedArgs));
check("Literal entire original24 premise list",current.domain===original.domain&&current.domain===prior.domain);
check("Literal all24 imported audit premise list",currentAudit.domain===current.domain&&priorAudit.domain===current.domain);
check("Whole prior source conclusion first conjunct inverse",strip(currentPair[0])===prior.conclusion,pin(prior.conclusion));
check("Whole prior expanded audit conclusion first conjunct inverse",strip(auditPair[0])===priorAudit.conclusion,pin(priorAudit.conclusion));
check("New consequence literally identical in source and audit",extra===auditPair[1]);
for(const [n,s]of [["current full type",head],["current full audit",auditHead],["prior full type",priorHead],["prior full audit",exampleType(B.parent_audit)],["new consequence",extra]])check("All delimiters balanced: "+n,balanced(s));
check("Only conclusion-side r6-D5-H8 guards",extra.startsWith("(r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
check("No sixth or H8 guard promoted into domain",!current.domain.includes("columnSum d L 5")&&!current.domain.includes("r = 6")&&!current.domain.includes("[4,14,2,16,8]"));
check("Original other branch and all r bounds retained",current.domain.includes("(hr0 : 5 ≤ r) (hr1 : r ≤ 8)")&&prior.conclusion.includes("[4,11,15,10,11]")&&prior.conclusion.includes("[4,14,2,16,6]"));
check("Prior guarded family2 exclusion retained",prior.conclusion.includes("(columnSum b B 4 = 13 → wordPrefix (columnSum c C) 5 ≠ [4,14,2,16,6])"));
check("Whole prior unguarded public profile retained",prior.conclusion.includes("OlderThirdBranchSixthFrontier.PublicSixthProfile"));
check("One complete source theorem",(source.match(/^theorem /gm)||[]).length===1);
check("One complete imported example",(audit.match(/^example\b/gm)||[]).length===1);
check("Exact public metadata arity",M.full_endpoint_count===1&&eq(M.public_argument_counts,[24])&&M.endpoints[0].argument_count===24&&eq(M.endpoints[0].argument_names,expectedArgs));
check("Entire metadata public header exact",M.endpoints[0].complete_public_header.trimEnd()===head);
check("Entire metadata source type exact",M.endpoints[0].source_type.trim()===current.domain+" :\n    "+current.conclusion);
const exStart=audit.indexOf("example\n"),exEnd=audit.indexOf("\n#print axioms",exStart);
check("Entire metadata expanded audit term exact",M.endpoints[0].definition_expanded_imported_example===audit.slice(exStart,exEnd).trimEnd()+"\n");
check("Audit exact full24 supplier application",audit.includes(M.endpoints[0].fully_qualified_name+" "+expectedArgs.join(" ")));
check("Exact single source axiom query",(source.match(/^#print axioms /gm)||[]).length===1&&source.includes("#print axioms "+name));
check("Exact single imported axiom query",(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+M.endpoints[0].fully_qualified_name));
check("Literal two module imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdSixthFrontier","P196.Direct196Nongrowth.ThreeGrowthSixthFourteen"]));
check("DecimalZeroGap explicitly in both scopes",/^open .*DecimalZeroGap/m.test(source)&&/^open .*DecimalZeroGap/m.test(audit));
check("Audit explicitly opens common namespace",audit.includes("open P196.Direct196Nongrowth"));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Original strict source option: "+option,source.includes("set_option "+option));
check("No holes custom axioms unsafe or native shortcut",!/\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source));
check("Exactly three private helpers",(source.match(/^private theorem /gm)||[]).length===3);

const priorReview=JSON.parse(B.parent_review),futureReview=JSON.parse(B.future_review);
check("Bound existing independent211+23 review",pin(B.parent_review).git_blob==="0ec68c3a19de5838443187b49d76ce18a36c7601"&&priorReview.independent_checks===211&&priorReview.findings_count===23&&priorReview.failed===0);
check("Prior review binds exact parent source and audit",eq(priorReview.actual.source,pin(B.parent_source))&&eq(priorReview.actual.audit,pin(B.parent_audit)));
check("Prior review binds exact third generic source",eq(priorReview.generic.source,pin(B.parent_generic)));
check("Bound existing independent188+14 future review",pin(B.future_review).git_blob==="5f87ba4f0c2b491fd323b0524dde3a02f0fe2f79"&&futureReview.checks===188&&futureReview.findings.length===14);
check("Future source and audit exact reviewed pair",pin(B.future_source).git_blob==="6a6f6ec3b56d89e8304ecf4dcf670bb42af2c525"&&pin(B.future_audit).git_blob==="e6ca7c230d4a05cf09d7a1ce9b8f7686f8833186");
for(const [key,path]of [["parent_source","prior/ActualElevenOlderThirdSixthFrontier.lean.txt"],["parent_audit","prior/ImportedAudit.lean.txt"],["parent_generic","prior/OlderThirdBranchSixthFrontier.lean.txt"],["parent_review","prior/INDEPENDENT_211_23.json"],["future_source","suppliers/ThreeGrowthSixthFourteen.lean.txt"],["future_audit","suppliers/FutureImportedAudit.lean.txt"],["future_review","suppliers/INDEPENDENT_188_14.json"],["accepted_fifth_history","suppliers/ElevenFifthSamePredecessors.lean.txt"]])check("Complete embedded authority matches member: "+key,B[key]===F[path]);
check("Accepted Foundation exact original bytes",pin(B.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("Accepted original OlderForks exact bytes",pin(B.accepted_original_source).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798");
check("Accepted TwoRank exact bytes",pin(B.two_rank).git_blob==="8cf6490d54ae995a1fa09c303dc949511e426189");
check("Accepted fifth history supplied source pinned",eq(pin(B.accepted_fifth_history),B.authorities.fifth_history_source));
check("Additional accepted canonical-agreement source pinned",pin(INPUT.additional_accepted_API.content).git_blob==="bddb63494cb05566e4013ecc37bb0ad00c35c7d6"&&pin(INPUT.additional_accepted_API.content).bytes===11637);
function privateDecl(s,n){const a=s.indexOf("private theorem "+n);if(a<0)throw Error("private "+n);const m=s.slice(a+1).match(/\n(?:private theorem|theorem|def|#print)/);return (m?s.slice(a,a+1+m.index):s.slice(a)).trimEnd();}
check("Canonical transport helper literal prior copy",privateDecl(source,"canonical_next_columns")===privateDecl(B.parent_source,"canonical_next_columns"));
check("Canonical helper uses accepted representation and canonical agreement",privateDecl(source,"canonical_next_columns").includes("representation_next n u (columnSum u U) U hu")&&privateDecl(source,"canonical_next_columns").includes("DecimalPrefixObstruction.canonical_columns_agree"));
for(const [n,t]of [["representation_next",B.foundation],["canonical_admissible",B.foundation],["numeric196_width_bounds",B.foundation],["backCarry_bounded",B.foundation],["canonical_columns_agree",INPUT.additional_accepted_API.content]])check("Exact public API present: "+n,new RegExp("^theorem "+n+"\\b","m").test(t));
check("Bound statuses stay source-only",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.source_dependencies.every(x=>x.status==="INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING"));
const proof=source.slice(source.indexOf(":=",source.indexOf("theorem "+name))+2,source.indexOf("\n#print axioms"));
check("Parent supplier exact24 caller",norm(proof).includes("ActualElevenOlderThirdSixthFrontier.actual196_older_third_sixth_frontier "+expectedArgs.join(" ")));
check("Whole parent immediately retained",proof.includes("refine ⟨hCurrent, ?_⟩")&&proof.includes("intro hr6 hDCurrent hThird"));
check("Original clock/history extracted from retained parent",proof.includes("have hParent := hCurrent.1.1")&&proof.includes("hParent.1.1.2.1")&&proof.includes("hParent.1.1.1"));
check("Original selected24 parent13 lower bound reused",proof.includes("have hL13 : 13 ≤ L := hParent.2.1"));
check("Actual width theorem derives time19 internally",proof.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&proof.includes("have ht19 : 19 ≤ t := by omega")&&B.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
check("Width13 and upper inequality imply time19",2*13-7===19);
function listOf(s,name){const d=s.indexOf("def "+name),a=s.indexOf("[",s.indexOf(":=",d));let n=1,z=a+1;for(;n;z++){if(s[z]==="[")n++;if(s[z]==="]")n--;}return JSON.parse(s.slice(a,z).replaceAll("(","[").replaceAll(")","]"));}
const table=listOf(B.two_rank,"retainedQuadruples"),targetA=[9,16,11,9,13],targetH=[4,14,2,16,8];
const guarded=table.filter(row=>eq(row[0],targetA)&&eq(row[3],targetH));
check("Exact existing11-row table projection",table.length===11&&guarded.length===1&&eq(guarded[0],[[9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]]),guarded);
check("Existing table predicate no added alternatives",privateDecl(source,"retained_third_sixth_ports").includes("ActualElevenTwoRankRefinedClock00111.retainedQuadruples.all")&&privateDecl(source,"retained_third_sixth_ports").includes("p.1 = [9,16,11,9,13] → p.2.2.2 = [4,14,2,16,8]")&&privateDecl(source,"retained_third_sixth_ports").includes("p.2.1 = [18,16,13,5,17] ∧ p.2.2.1 = [9,8,6,12,18]"));
check("Same accepted quadruple membership supplied",proof.includes("hParent.1.2.2.1")&&proof.includes("exact hAt hAP hThird"));
check("F4=17 uses actual retained F row",proof.includes("congrArg (fun w : Word => w[4]!) hFG.1")&&proof.includes("change columnSum f U 4 = 17 at hF4"));
check("A4=13 uses actual retained A row",proof.includes("congrArg (fun w : Word => w[4]!) hAP")&&proof.includes("change columnSum a V 4 = 13 at hA4"));
check("E4=4 uses actual FifthHistory and r6",proof.includes("congrArg (fun w : List Nat => w[4]!) hEPrefix")&&proof.includes("change columnSum e W 4 = r-2 at hE4")&&proof.includes("rw [hr6] at hE4"));
check("E growing bit projected from exact original four clocks",proof.includes("congrArg (fun w : List Nat => w[3]!) hClock4")&&original.conclusion.includes("= [0,1,1,1]"));
check("Both future widths normalized from actual identities",proof.includes("have hWU : W = U+2 := by omega")&&proof.includes("hWV")&&proof.includes("hVU"));
const edges=[
 ["FA",3,"f a U V hf haStep","hFAedge"],["AE",2,"a e V W ha heStep","hAEedge"],["ED",1,"e d W L he hdStep","hEDedge"],
 ["CB",5,"c b C B hc hbStep","hCB"],["BF",4,"b f B U hb hfStep","hBF"],
 ["GJ",7,"g j G J hg hjStep","hGJedge"],["JC",6,"j c J C hj hcStep","hJCedge"]
];
for(const [label,off,call,edge]of edges){
 const n="(t-"+off+")",m=off===1?"t":"(t-"+(off-1)+")";
 check("SAME adjacent time equality "+label,proof.includes("step (orbit 196 "+n+") = orbit 196 "+m));
 check("SAME canonical transport application "+label,proof.includes("canonical_next_columns (orbit 196 "+n+") "+call));
 check("Derived time room suffices "+label,19>=off&&19-off+1===19-(off-1));
}
check("No canonical function is freshly chosen after parent branch",proof.includes("obtain ⟨j, J, hj, hBranch⟩ := hParent.2.2")&&proof.includes("obtain ⟨g, h, G, H, hg, _hh")&&proof.includes("refine ⟨hFuture.1, hFuture.2.1, j, g, J, G,"));
check("Both inconsistent branches discharged only by original prefixes",proof.includes("(11 : Nat) ≠ 14")&&proof.includes("(6 : Nat) ≠ 8")&&proof.includes("hGrowing.2.2.1.symm.trans hThird")&&proof.includes("hSix.1.symm.trans hThird"));
check("Returned canonical names and times are exact",extra.includes("Canonical (orbit 196 (t-6)) j J")&&extra.includes("Canonical (orbit 196 (t-7)) k K")&&extra.includes("J = C ∧ K = J"));
check("Same older prefixes and nongrowth returned",extra.includes("wordPrefix (columnSum j J) 5 = [2,7,1,8,4]")&&extra.includes("wordPrefix (columnSum k K) 5 = [1,3,10,13,11]")&&extra.includes("carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0"));
check("Future API exact full17",args(splitType(typeHead(B.future_source,"three_growth_fourteen_forces_six_or_fifteen")).domain).length===17);
const futureCall="ThreeGrowthSixthFourteen.three_growth_fourteen_forces_six_or_fifteen (columnSum f U) (columnSum a V) (columnSum e W) U (NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f U hf) hAAdmissible hEAdmissible hU6 hfG hAGrow hEGrow hFA hAE hD5 (Or.inr hF4) hA4 hE4";
check("Future exact17 arguments with SAME F/A/E and actual r6 branch",norm(proof).includes(futureCall));
check("Actual D5 supplied from E-to-current edge",proof.includes("have hAt := (hEDedge 5 (by omega)).trans hDCurrent")&&proof.includes("simpa only [hWU] using hAt"));
check("Growing E/F/A clocks not replaced by independent bits",proof.includes("hAGrow")&&proof.includes("hEGrow")&&proof.includes("simpa only [hVU] using haG")&&proof.includes("simpa only [hWU] using heG"));
check("Third generic exact full24",args(splitType(typeHead(B.parent_generic,"third_prefix_sixth_frontier")).domain).length===24);
const genericCall="OlderThirdBranchSixthFrontier.third_prefix_sixth_frontier (columnSum g G) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) C hKAdmissible hJAdmissible (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc) hBAdmissible hC6 hKTerminal hJTerminal hcNG hBTerminal hKJ hJH hHG hGF hGP hJP hCP hBP hF4";
check("Third generic full24 actual argument composition",norm(proof).includes(genericCall));
check("Common width is actual C with J=G=B=C",proof.includes("have hGC : G = C := hGJ.trans hJC")&&proof.includes("simpa only [hGC] using")&&proof.includes("simpa only [hJC] using")&&proof.includes("simpa only [hBC] using"));
check("All four edges use SAME actual coefficient functions",proof.includes("nextColumns (columnSum g G) C i = columnSum j J i")&&proof.includes("nextColumns (columnSum j J) C i = columnSum c C i")&&proof.includes("nextColumns (columnSum c C) C i = columnSum b B i")&&proof.includes("nextColumns (columnSum b B) C i = columnSum f U i"));
check("All four back bits bounded by exact public API",proof.includes("backCarry_bounded (columnSum g G) C 6 hKAdmissible.2.2.1")&&proof.includes("backCarry_bounded (columnSum j J) C 6 hJAdmissible.2.2.1")&&proof.includes("backCarry_bounded (columnSum c C) C 6")&&proof.includes("backCarry_bounded (columnSum b B) C 6 hBAdmissible.2.2.1"));
check("Refiner consumes complete SAME generic profile and SAME future split",proof.includes("hKBack6 hJBack6 hCBack6 hBBack6 hData.2.1 hFuture.2.2"));
check("Final returned width aliases normalized consistently",proof.includes("simpa only [hGC, hJC, hBC] using hRefined"));

const refiner=privateDecl(source,"refine_sixth_future");
check("Refiner uses prior named SixthProfile without new producer premises",refiner.includes("(h : OlderThirdBranchSixthFrontier.SixthProfile")&&refiner.includes("(hFuture : v = 6 ∨ v = 15)"));
check("Refiner explicitly retains all four actual binary upper bounds",refiner.includes("(hbk : bk ≤ 1) (hbj : bj ≤ 1) (hbh : bh ≤ 1) (hbg : bg ≤ 1)"));
check("Refiner splits exactly prior three profiles",refiner.includes("rcases hCases with hEleven | hTwelve | hThirteen"));
const profile=B.parent_generic.slice(B.parent_generic.indexOf("def SixthProfile"),B.parent_generic.indexOf("def PublicSixthProfile")).trimEnd();
check("Existing first boundary fixes future9",profile.includes("x = 11 ∧ y = 4 ∧ z = 9 ∧ w = 9 ∧ v = 9"));
check("Existing last boundary keeps actual correlated bits",profile.includes("bh+bg ≤ 1 ∧ v+8*bh = 17+bg"));
check("Boundary9 cannot equal either guarded future value",![6,15].includes(9));
check("Last boundary possible future values exclude6and15",![6,15].includes(17)&&![6,15].includes(18)&&![6,15].includes(9),{bh0_bg01:[17,18],bh1_bg0:9});
check("Existing middle profile exact four-bit weighted formula",profile.includes("x = 12 ∧ y = 5+bk ∧ z = 10+2*bk+bj")&&profile.includes("w = 4*bk+2*bj+bh ∧ v = 1+8*bk+4*bj+2*bh+bg")&&profile.includes("lh = 1 ∧ lg = 0"));
check("Lower actual bits total at most7",4+2+1===7);
check("With bk fixed remaining lower bits total at most3",2+1===3);
const rows=[6,15].map(v=>{
 const n=v-1,bk=Math.floor(n/8),r=n-8*bk,bj=Math.floor(r/4),r2=r-4*bj,bh=Math.floor(r2/2),bg=r2-2*bh;
 return {K5:12,J5:5+bk,H5:10+2*bk+bj,G5:4*bk+2*bj+bh,F5:v,low6:[1,0,1,0],back6:[bk,bj,bh,bg]};
});
check("Exact two analytic bit decompositions",eq(rows,[{K5:12,J5:5,H5:11,G5:2,F5:6,low6:[1,0,1,0],back6:[0,1,0,1]},{K5:12,J5:6,H5:13,G5:7,F5:15,low6:[1,0,1,0],back6:[1,1,1,0]}]),rows);
for(const row of rows){
 const coeff=[row.K5,row.J5,row.H5,row.G5],next=[row.J5,row.H5,row.G5,row.F5],low5=[1,0,0,1],back5=[1,0,1,0];
 for(let i=0;i<4;i++){
  const out=(coeff[i]+low5[i])%10,lc=Math.floor((coeff[i]+low5[i])/10),rb=coeff[i]+row.back6[i]-10*back5[i];
  check("Supplied F"+row.F5+" row actual low equation "+i,lc===row.low6[i]&&out+10*lc===coeff[i]+low5[i]);
  check("Supplied F"+row.F5+" row actual reflected equation "+i,0<=rb&&rb<=9&&rb+10*back5[i]===coeff[i]+row.back6[i]);
  check("Supplied F"+row.F5+" row SAME nongrowing output "+i,out+rb===next[i]);
 }
}
const common=["columnSum k K 5 = 12","carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1"];
for(const s of common)check("Public exact common correlated field "+s,extra.includes(s));
const case6="columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧ columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧ backCarry (columnSum k K) K 6 = 0 ∧ backCarry (columnSum c C) C 6 = 0 ∧ backCarry (columnSum b B) B 6 = 1";
const case15="columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧ columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧ backCarry (columnSum k K) K 6 = 1 ∧ backCarry (columnSum c C) C 6 = 1 ∧ backCarry (columnSum b B) B 6 = 0";
check("All seven F6 correlated public fields exact",norm(extra).includes(case6));
check("All seven F15 correlated public fields exact",norm(extra).includes(case15));
check("A5 and E5 exact shared conclusion",extra.includes("columnSum a V 5 = 14 ∧ columnSum e W 5 = 9"));
check("No new opaque predicate in added consequence",!extra.includes("Profile")&&!extra.includes("History"));
check("Original nine boundary remains in parent audit",priorAudit.conclusion.includes("(columnSum c C 5) = 9 ∧ (columnSum b B 5) = 9 ∧ (columnSum f U 5) = 9")&&priorAudit.conclusion.includes("(columnSum f U 5)+8*(backCarry (columnSum c C) C 6)"));
const builder=new Function(F["build_source.js"])();
const rebuilt=builder(JSON.parse(F["BUILD_INPUTS.json"]));
for(const [k,n]of [["source","ActualElevenOlderThirdSixthFourteen.lean.txt"],["audit","ImportedAudit.lean.txt"],["metadata_raw","ENDPOINTS.json"]])check("Author deterministic construction whole exact: "+k,rebuilt[k]===F[n]);
const authorResult=new Function(F["check_source.js"])()(JSON.parse(F["BUILD_INPUTS.json"]),rebuilt);
check("Existing author90+18 reproduced exactly",authorResult.passed===90&&authorResult.findings_count===18&&JSON.stringify(authorResult,null,2)+"\n"===F["AUTHOR_CHECKS.json"]);
check("Source remains unchanged by author replay",pin(source).git_blob==="ef75b0f03c403659821a2ea3bc271eb1e54510c5"&&pin(audit).git_blob==="5a707963926895e29acc61c52c40490df1e564b4");
check("No native host provider or ref activity",INPUT.host===0&&INPUT.native===0&&INPUT.provider_originals===0&&INPUT.refs===0&&M.scope.native===0&&M.scope.host===0&&M.scope.provider_original===0&&M.scope.refs===0);
const findings=[
 {topic:"Exact public domain",finding:"All24 original actual196 arguments are literal. No r6, current sixth coefficient, third prefix, new room or predecessor assumption enters the domain."},
 {topic:"Whole parent preservation",finding:"The complete714d prior result is the first conjunct, byte-exact after removing only the added enclosing parentheses; the expanded parent audit has the same exact inverse."},
 {topic:"Guard boundary",finding:"Only the added conclusion uses r=6, current D5=14 and H-prefix[4,14,2,16,8]. All other branches and r values remain in the retained parent."},
 {topic:"Original acceptance",finding:"OlderForks d067 and its actual24 domain remain the accepted ancestor. The historical FULL16 label is separately corrected by the retained original binding."},
 {topic:"Prior supplier reviews",finding:"The third generic/actual211+23 and shared future188+14 verdicts are bound by exact bytes. Their mathematics is reused, and no supplier native acceptance is inferred."},
 {topic:"Expanded audit",finding:"One complete24 imported example preserves every original expanded parent field and adds the same fully literal consequence. Both source and audit delimiters are balanced."},
 {topic:"Lexical scope",finding:"DecimalZeroGap is explicitly open in both files. The audit also opens the common project namespace. No unqualified carry name depends on an imported open declaration."},
 {topic:"Helper provenance",finding:"canonical_next_columns is identical to the already reviewed parent helper and uses accepted representation_next and canonical_columns_agree with actual canonical rows."},
 {topic:"Retained table projection",finding:"The exact accepted eleven-row quadruple table, with r6/A4=13/H8, selects F-prefix[18,16,13,5,17] and G-prefix[9,8,6,12,18]."},
 {topic:"Internal time and widths",finding:"Retained L>=13 and numeric196_width_bounds give t>=19. V=U+1 and W=U+2 are derived from the original widths, permitting all seven adjacent canonical time equalities."},
 {topic:"Shared future composition",finding:"The exact17-argument theorem receives SAME F/A/E rows, actual growing clocks, F4=17,A4=13,E4=4 and E-to-D output5=14. It supplies A5=14,E5=9,F5=6 or15."},
 {topic:"SAME older witnesses",finding:"The proof extracts original j,J and g,G from the retained branch and returns j,g,J,G as J/K. The canonical times, widths, prefixes and nongrowth clocks are preserved; no replacement predecessor is chosen."},
 {topic:"Branch consistency",finding:"The first and middle alternatives are rejected only by their incompatible H-prefix entries. The third alternative provides the exact j-prefix[2,7,1,8,4]."},
 {topic:"Third physical composition",finding:"All24 arguments of third_prefix_sixth_frontier use actual coefficient functions at the common C width. K=J=C and B=C justify every normalization."},
 {topic:"Actual carry correlation",finding:"All four sixth reflected bits are bounded by the accepted backCarry_bounded API using corresponding admissibility. The refiner consumes the complete actual SixthProfile."},
 {topic:"Nine boundary retention",finding:"The x=11 and x=13 profiles conflict with guarded F5=6 or15, but remain fully present in the unguarded retained parent and audit."},
 {topic:"Unique new refinement",finding:"The x=12 formula is the binary expansion of F5-1. It yields exactly (K5,J5,H5,G5,F5)=(12,5,11,2,6) with back6=(0,1,0,1), or (12,6,13,7,15) with back6=(1,1,1,0). Both have low6=(1,0,1,0)."},
 {topic:"Independent arithmetic check",finding:"Each of the two supplied rows satisfies all four actual low-column, reflected-column and nongrowing emission equations. This checks the new consequence, not global realization."},
 {topic:"Reproduction",finding:"The deterministic published author builder reproduces all source/audit/metadata bytes and the whole90+18 report. Independent checks are recorded separately."},
 {topic:"Status",finding:"No source correction is requested. This is source/API/mathematical review only, with no Lean compile, object replay, axiom-audit execution, host, original provider or ref action."}
];
return {schema:"independent-third-actual-sixth-fourteen-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"/root/direct196_frontier",source_packet:INPUT.candidate_pin,source:pin(source),audit:pin(audit),independent_checks:checks.length,passed:checks.length,failed:0,checks,findings_count:findings.length,findings,full_endpoint:{name:M.endpoints[0].fully_qualified_name,arguments:expectedArgs,count:24,complete_public_header:head,complete_expanded_audit: auditHead},parent_source:pin(B.parent_source),parent_audit:pin(B.parent_audit),reused_review_bindings:{third:pin(B.parent_review),future:pin(B.future_review)},exact_rows:rows,scope:{source_unchanged:true,audit_unchanged:true,new_source_correction:false,new_scalar_search:false,new_global_realization:false,native:0,host:0,provider_originals:0,refs:0}};
