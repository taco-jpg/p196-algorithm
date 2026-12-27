const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
const checks=[];function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
const eq=(name,a,b)=>check(name,a===b), compact=T.compact;
const F=input.base.files,s=input.source,a=input.audit;
const PS=F["parent.lean.txt"],PA=F["parent.ImportedAudit.lean.txt"],GS=F["phase10.lean.txt"],GA=F["phase10.ImportedAudit.lean.txt"];
const pr=JSON.parse(F["parent_independent_582_22.json"]),gr=JSON.parse(F["phase10_independent_134_17.json"]),old=JSON.parse(F["parent.WHOLE_PARENT_INVERSE.json"]);
const fixed={"parent.lean.txt":"303eaf571b1e1b77d43416c8ff470e9959ecffad","parent.ImportedAudit.lean.txt":"fa50f2cdc74c0ad73fd445f5c952af87c7d8b0e2","parent.SOURCE_PACKET.json":"e74dc5e22795e58c1abe07770085bab83a349df6","parent.WHOLE_PARENT_INVERSE.json":"11cce79c5fb3d46f0b195d66f671f87bb3662809","parent_independent_582_22.json":"933fadff9d5756fc263802060fae304b077cdae4","phase10.lean.txt":"a6994329454f0f80011e8c0e8ad224d48f7bb483","phase10.ImportedAudit.lean.txt":"3026e76a78c2516ed18f4e3713a74b4237409049","phase10_independent_134_17.json":"62cc6021f87cbea6957ed3049010746d8645592b","phase10_independent_REPRODUCTION.json":"766455d82d0e109011189496af8d7d6f2fd30111"};
for(const [name,id]of Object.entries(fixed))eq("whole supplier input "+name,H.textPin(F[name]).git_blob,id);
eq("whole exact source",H.textPin(s).git_blob,"dd45bc18c54093ed11d2e5f0da5ba1d8139ab1c6");
eq("whole exact audit",H.textPin(a).git_blob,"9c7df6510ef697fee051ba263ceca69444f72084");
eq("accepted Foundation source",H.textPin(input.foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
for(const [name,r,count]of[["parent",pr,582],["phase",gr,134]]){eq(name+" prior check count",r.passed,count);check(name+" prior rows pass",r.checks.every(c=>(c.pass??c.passed)===true));}
const name="actual196_older_third_group3_matched_nine_phase",parentName="actual196_older_third_group3_current_seventh",genericName="physical_three_twelve_first_non_nine",genericModule="P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase";
const ss=U.signature(s,name),aa=U.signature(a,"","example"),ps=U.signature(PS,parentName),pa=U.signature(PA,"","example"),gs=U.signature(GS,genericName),ga=U.signature(GA,"","example");
eq("full24 arity",ss.names.length,24);eq("literal24 arity",aa.names.length,24);
eq("whole public caller bytes",ss.binderText,ps.binderText);eq("whole literal caller bytes",aa.binderText,pa.binderText);
eq("public literal caller equality",ss.binderText,aa.binderText);
eq("exact argument ordering",JSON.stringify(ss.names),JSON.stringify(ps.names));
eq("generic full10 arity",gs.names.length,10);
eq("parent review source binding",pr.source.git_blob,H.textPin(PS).git_blob);eq("parent review audit binding",pr.audit.git_blob,H.textPin(PA).git_blob);
eq("generic review source binding",gr.source.git_blob,H.textPin(GS).git_blob);eq("generic review audit binding",gr.audit.git_blob,H.textPin(GA).git_blob);

const src=T.split(ss.returnType,"∧"),lit=T.split(aa.returnType,"∧"),srcOld=T.split(ps.returnType,"∧"),litOld=T.split(pa.returnType,"∧");
for(const [n,x]of[["source",src],["literal",lit],["parent source",srcOld],["parent literal",litOld]])eq(n+" outer conjunction shape",x.length,2);
eq("whole public parent retained",T.strip(src[0]),ps.returnType);eq("whole literal parent retained",T.strip(lit[0]),pa.returnType);
const alpha={m:"(columnSum m N)",k:"(columnSum k K)",N:"N",j:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf",phaseBase:genericModule+".phaseBase"};
for(const v of["matchedStop","matchedColumn","matchedCount","matchedHalf"])check("fresh phase binder "+v,!new RegExp("\\b"+v+"\\b").test(ps.returnType));
const phase=U.replaceNames(gs.returnType,alpha);
eq("full generic literal substitution",phase,U.replaceNames(ga.returnType,alpha));
const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    columnSum f U 5 = 6 →\n                    ("+phase+"))";
const count=(s,t)=>s.split(t).length-1,anchor=old.added_current_leaf;
for(const [n,now,before]of[["public",src[1],srcOld[1]],["literal",lit[1],litOld[1]]]){
 eq(n+" one original anchor",count(before,anchor),1);eq(n+" one new phase leaf",count(now,extra),1);
 eq(n+" complete constructive tail",now,before.replace(anchor,anchor+extra));
 eq(n+" exact inverse to entire old tail",now.replace(extra,""),before);
 check(n+" entire old F15 leaf retained",now.includes(old.retained_fifteen_leaf));
}
const groupBody=T.split(T.strip(anchor.trim().replace(/^∧\s*/,"")),"→");
eq("existing group guard shape",groupBody.length,2);
const m6=T.strip(T.split(groupBody[1],"∧")[0]);
eq("M6 alternative supplied internally",compact(m6),compact("columnSum f U 5 = 6 → columnSum m N 6 = 3 ∨ columnSum m N 6 = 12"));
const body=s.slice(ss.end+2,s.indexOf("\n#print axioms",ss.end)).trim();
eq("entire proof template retained",body,input.base.proof_template.trim());
const stages=["refine ⟨hCurrent, ?_⟩","intro hr6 hD5 hThird","intro hM11","intro hGroup hF6","(hSeventh hGroup).1 hF6",
 "hUniform, hExistingFifteen, hSeventh, ?_⟩"];
for(const part of stages)check("retained witness proof stage "+part,body.includes(part));
const prefix="hA14, hE9, j, k, J, K, hRows, m, N, hM,\n    hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,\n    w, Q, hWRecord";
eq("same complete outer witness tuple consumed and returned",count(body,prefix),2);
eq("parent supplier used exactly once",count(body,"ActualElevenOlderThirdGroupThreeCurrentSeventh."+parentName),1);
eq("parent original24 application",count(body,ss.names.join(" ")),1);
const phaseCall="ResidualThirdMatchedNinePhase."+genericName+"\n    (columnSum m N) (columnSum k K) N hmAdm hkN hN13 hMGrow hMKAt hK5 hM6";
eq("whole exact10 application",count(body,phaseCall),1);
eq("generic supplier used exactly once",count(body,"ResidualThirdMatchedNinePhase."+genericName),1);

const records=pr.same_records,ports=[
 ["K canonical",records.JK[1],"Canonical (orbit 196 (t-7)) k K"],
 ["K5",records.JK[8],"columnSum k K 5 = 12"],
 ["M canonical",records.M[0],"Canonical (orbit 196 (t-8)) m N"],
 ["K width",records.M[1],"K = N+1"],
 ["room",records.M[3],"13 ≤ N"],
 ["growth",records.M[6],"carry (columnSum m N) N = 1"],
 ["whole actual map",records.M[7],"∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i"]
];
for(const [n,v,w]of ports){eq("reviewed same-record "+n,compact(v),compact(w));check("retained public record "+n,compact(ps.returnType).includes(compact(v)));}
const canon=U.signature(input.foundation,"canonical_admissible");
eq("canonical admissibility has four inputs",canon.names.length,4);
eq("canonical admissibility result",compact(canon.returnType),"Admissible L (columnSum d L)");
eq("canonical assumption",compact(canon.groups[3]),"(hc : Canonical n d L)");
const exactBlocks=[
 "have hmAdm := NormalizationBridge.canonical_admissible\n    (orbit 196 (t-8)) m N hm",
 "have hkAdm := NormalizationBridge.canonical_admissible\n    (orbit 196 (t-7)) k K hk",
 "have hkN : Admissible (N+1) (columnSum k K) := by\n    simpa only [hKN] using hkAdm",
 "have hMKAt (i : Nat) (hi : i < N+1) :\n      nextColumns (columnSum m N) N i = columnSum k K i :=\n    hMK i (by omega)",
 "obtain ⟨hm, hKN, _hLN, hN13, _hL17, _hOldMPrefix, hMGrow,\n    hMK, _hMMatch, _hMFive, _hMLowMatch, _hMCases⟩ := hM"
];
for(let n=0;n<exactBlocks.length;n++)eq("physical premise bridge "+n,count(body,exactBlocks[n]),1);
eq("only two required imports",JSON.stringify(s.match(/^import .*$/gm)),JSON.stringify(["import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh","import "+genericModule]));
eq("only one proof declaration",(s.match(/^(?:private )?(?:theorem|def|axiom|opaque|structure|class)\b/gm)||[]).length,1);
check("no proof escape",!/\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:private\s+)?axiom\s/m.test(s));
eq("one full literal audit",(a.match(/^example\b/gm)||[]).length,1);
check("audit fully prints endpoint",a.includes("#print P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNinePhase."+name));
check("audit prints endpoint axioms",a.includes("#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNinePhase."+name));
check("audit prints recursive phase function",a.includes("#print "+genericModule+".phaseBase"));
const phaseDefinition=U.decl(GS,"phaseBase");
eq("exact public recursive definition",H.textPin(phaseDefinition).git_blob,"94d640871f8c49c70de11d9edfa2c16493c8ac39");
check("literal audit exact24 application",a.includes(name+"\n    "+ss.names.join(" ")+"\n"));
const findings=[
 "Entire original24 domain and complete current-seventh public and literal results are retained.",
 "Removing exactly one new conclusion leaf restores each entire parent tail without reselecting records.",
 "Both F5 alternatives, the existing actualM8 finite frontier and all E6/D6 carry correlations remain.",
 "The new guard is conclusion-side group3/F5=6; no premise was added to the public caller.",
 "The retained current-seventh result supplies M6=3 or12 internally.",
 "The SAME M/K canonical records supply the exact widths, N>=13, K5=12, growing carry and full actual map.",
 "Foundation canonical admissibility is applied to the retained witnesses; no new orbit existence assertion is needed.",
 "K=N+1 converts both the admissible width and full-map input bound.",
 "The unchanged phase10 theorem is applied once with all10 arguments and no new scalar or inductive proof.",
 "Fresh quantified names avoid capture by the older ancestry and finite-exit witnesses.",
 "Every first-exit bound, earlier nine, matched3/6 carry phase and inclusive even-center bound is the full generic conclusion.",
 "The public recursive phaseBase definition is preserved and printed in the imported audit.",
 "Existing independent582 and134 reviews are reused by exact source/audit binding; their arithmetic was not rerun.",
 "No first-exit value, whole-branch contradiction, global recurrence or actual Lean acceptance is added."
];
return {schema:"p196-actual-matched-nine-phase-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Root370",passed:checks.length,findings,checks,source:H.textPin(s),audit:H.textPin(a),full_endpoints:1,arguments:24,complete_public_header:ss.header,complete_literal_audit:aa.header,complete_new_phase:phase,complete_proof_body:body,phase_arguments:["(columnSum m N)","(columnSum k K)","N","hmAdm","hkN","hN13","hMGrow","hMKAt","hK5","hM6"],physical_record_ports:ports,phase_definition:phaseDefinition,reused_reviews:[{checks:582,git_blob:fixed["parent_independent_582_22.json"]},{checks:134,git_blob:fixed["phase10_independent_134_17.json"]}],qualification:"Independent source/API and exact statement review only. Native compilation, replay, and complete imported-type/axiom admission remain pending."};
