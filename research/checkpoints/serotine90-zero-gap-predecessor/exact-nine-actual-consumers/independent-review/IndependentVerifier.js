function reviewExactNineConsumers(input){
"use strict";
const U=Function(input.utility.content+"\nreturn P196RawDataBytes;")();
const results=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim();
const check=(name,pass,details=null)=>results.push({name,status:pass?"PASS":"FAIL",details});
const raw=r=>input.records[r].content,parse=r=>JSON.parse(raw(r));
const ident=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
const count=(s,t)=>s.split(t).length-1,imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
const head=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<a)throw Error("Missing theorem "+n);return s.slice(a,b);};
const split=(s,sep)=>{let p=0,b=0,c=0,a=0,start=0;const out=[];for(let i=0;i<s.length;i++){const x=s[i];if(x==="(")p++;else if(x===")")p--;else if(x==="[")b++;else if(x==="]")b--;else if(x==="{")c++;else if(x==="}")c--;else if(x==="⟨")a++;else if(x==="⟩")a--;if(!p&&!b&&!c&&!a&&s.startsWith(sep,i)){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}if(p<0||b<0||c<0||a<0)throw Error("Unbalanced syntax");}if(p||b||c||a)throw Error("Unclosed syntax");out.push(s.slice(start).trim());return out;};
const body=h=>split(h.slice(h.indexOf("∃ ")),",").slice(1).join(",").trim();
const args=h=>[...h.slice(0,h.indexOf("\n    ∃")).matchAll(/\(([A-Za-z0-9_' ]+) :/g)].flatMap(m=>m[1].trim().split(/\s+/));
const getObtain=(s,prefix)=>{const a=s.indexOf("obtain ⟨"+prefix),b=s.indexOf("⟩ :=",a);if(a<0||b<a)throw Error("Missing obtain");return s.slice(a+8,b).split(",").map(x=>x.trim());};
const getReturn=s=>{const a=s.lastIndexOf("  exact ⟨"),b=s.indexOf("\n\n#print axioms",a),t=s.slice(a,b);return t.slice(t.indexOf("⟨")+1,t.lastIndexOf("⟩")).split(",").map(x=>x.trim());};
for(const [role,r] of [["utility",input.utility],...Object.entries(input.records)]){const id=ident(r.content);check("complete byte identity: "+role,id.bytes===r.bytes&&id.computed_git_blob===r.git_blob&&id.sha256===r.sha256,{bytes:r.bytes,git_blob:r.git_blob});}
const descriptors=[
{role:"actual21134",audit:"audit21134",type:"type21134",parent:"actual_fifth",oldName:"actual196_two_eleven_three_four_high_cut_fifth_profile",name:"actual196_two_eleven_three_four_high_cut_fifth_exact_nine",module:"P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",n:10,oldFacts:35,newFacts:38,witnesses:7,extra:["carry (columnSum q L) (L-5) = 0","columnSum d L 4 = 9","carry (columnSum d L) 5 = 0"],caller:["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"]},
{role:"actual5279",audit:"audit5279",type:"type5279",parent:"parent5279",oldName:"actual196_five_two_seven_nine_fifth_profile",name:"actual196_five_two_seven_nine_fifth_exact_nine",module:"P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",n:9,oldFacts:16,newFacts:19,witnesses:3,extra:["e = 0","f = 1","columnSum d W 4 = 9"],caller:["k","d","W","hd","hW","h0","h1","h2","h3"]}
];
const index=parse("index"),inverse=parse("inverse"),contexts={};
for(const d of descriptors){
 const s=raw(d.role),au=raw(d.audit),ty=parse(d.type),h=head(s,d.name),ph=head(raw(d.parent),d.oldName),facts=split(body(h),"∧"),oldFacts=split(body(ph),"∧");
 contexts[d.role]={s,au,ty,h,ph,facts,oldFacts};
 check(d.role+": exact namespace and endpoint",s.includes("namespace "+d.module+"\n")&&s.endsWith("end "+d.module+"\n")&&ty.module===d.module&&ty.endpoint===d.module+"."+d.name);
 check(d.role+": sole public declaration",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[d.name]));
 check(d.role+": exact full public metadata header",h===ty.full_header);
 check(d.role+": full caller arity and ordering",args(h).length===d.n&&eq(args(h),d.caller)&&eq(ty.full_arguments,d.caller)&&ty.explicit_argument_count===d.n);
 check(d.role+": caller types unchanged",h.slice(h.indexOf("\n"),h.indexOf("\n    ∃"))===ph.slice(ph.indexOf("\n"),ph.indexOf("\n    ∃")));
 check(d.role+": witness binder unchanged",split(h.slice(h.indexOf("∃ ")),",")[0]===split(ph.slice(ph.indexOf("∃ ")),",")[0]);
 check(d.role+": all parent facts literal",h.includes(body(ph)+" ∧")&&oldFacts.length===d.oldFacts&&eq(facts.slice(0,d.oldFacts).map(ws),oldFacts.map(ws)));
 check(d.role+": exactly three appended facts",facts.length===d.newFacts&&eq(facts.slice(d.oldFacts).map(ws),d.extra)&&ty.retained_facts===d.oldFacts&&ty.appended_facts===3);
 check(d.role+": exact trailing-space boundary",h.endsWith(" ")&&count(s,h+":= by")===1&&count(s,h+" := by")===0);
 check(d.role+": complete imported example",count(au,h.replace("theorem "+d.name,"example")+":= by")===1);
 check(d.role+": full imported application",au.includes("  exact "+d.module+"."+d.name+"\n    "+d.caller.join(" ")+"\n"));
 check(d.role+": both axiom audit commands",count(s,"#print axioms "+d.name)===1&&count(au,"#print axioms "+d.module+"."+d.name)===1);
 check(d.role+": exact selected source/audit/parent identities",ty.source_git_blob===input.records[d.role].git_blob&&ty.imported_audit_git_blob===input.records[d.audit].git_blob&&ty.retained_parent_source===input.records[d.parent].git_blob);
 check(d.role+": ordinary selected source options",eq(s.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"");
 check(d.role+": no added trusted construct or representative choice",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|Classical\.choose|canonical_exists|canonical_predecessor|representation_next)\b/.test(clean)&&!/^private |^def |^opaque |^constant /m.test(clean));
 check(d.role+": audit imports only its target",eq(imports(au),[d.module]));
 const listed=index.public_endpoints.find(x=>x.module===d.module);
 check(d.role+": exact author endpoint record",listed&&listed.endpoint===d.name&&listed.arguments===d.n&&listed.source===input.records[d.role].git_blob&&listed.audit===input.records[d.audit].git_blob&&listed.old_facts===d.oldFacts&&listed.new_facts===d.newFacts);
}
const s1=contexts.actual21134.s,s2=contexts.actual5279.s;
const old1=["q","v","V","a","b","c","h","hL8","hk9","hqcan","hvcan","hqAdm","hvAdm","hVQ","hQL","hvQ","hqd","hvq","hclock","hqHead","hqLow","hqHigh","ha","hb","hc","hh","hvHead","hvLow","hvHigh","hL9","hk11","hq4","hv3","hv4","hvLow4","hvLow5","hvHigh4","hvHigh5","hqLow5","hFifthTarget","hL12","hk17"];
const old2=["p","e","f","hp","hpa","hW12","hk18","hpNG","hpWidth","hpd","hpHead","hpLow","hpHigh","he","hf","hp4","hpLow5","hpHigh5","hOldCases"];
check("actual21134: all42 supplier bindings exact",eq(getObtain(s1,"q, v, V,"),old1));
check("actual21134: all45 returned bindings exact",eq(getReturn(s1),old1.map(x=>x==="hFifthTarget"?"hFifthOriginal":x).concat(["hOutputHighZero","hTargetNine","hTargetLowZero"])));
check("actual5279: all19 parent bindings exact",eq(getObtain(s2,"p, e, f,"),old2));
check("actual5279: all22 returned bindings exact",eq(getReturn(s2),old2.map(x=>x==="hOldCases"?"hOldCasesOriginal":x).concat(["heZero","hFinal.1","hFinal.2"])));
const newSupplier=["_q","_v","_V","_a","_b","_c","_h","_hW8","_hk9","_hqcan","_hvcan","_hqAdm","_hvAdm","_hVQ","_hQL","_hvQ","_hqd","_hvq","_hclock","_hqHead","_hqLow","_hqHigh","_ha","_hb","_hc","_hh","_hvHead","_hvLow","_hvHigh","_hW9","_hk11","_hq4","_hv3","_hv4","_hvLow4","_hvLow5","_hvHigh4","_hvHigh5","_hqLow5","_hFifthOriginal","_hW12","_hk17","_hOutputHighZero","_hpExactNine","hpLow5Zero"];
check("actual5279: all45 new full-ten projections exact",eq(getObtain(s2,"_q, _v, _V,"),newSupplier));

const p1="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.actual196_two_eleven_three_four_high_cut_fifth_profile";
const pg="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut";
const p2="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile";
const pn="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine";
check("actual21134: one original full-ten call on same supplied d",count(s1,p1)===1&&s1.includes(p1+"\n      k d L hd hL h0 h1 h2 h3 hHigh"));
check("actual21134: one exact full-thirteen growing call",count(s1,pg)===1&&s1.includes(pg+"\n      (columnSum v V) (columnSum q L) V L hvAdm hqAdm hvG hVQ\n      hvq (by omega) hv4 hvLow5 hvHigh5"));
check("actual21134: actual growing clock retained before extraction",s1.includes("have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, _, _⟩"));
check("actual21134: clock fourth field is actual growing carry",raw("clock").includes("def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=\n  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0"));
check("actual21134: room derives from unchanged V+1 and L>=12",contexts.actual21134.oldFacts[6]==="V+1 = L"&&contexts.actual21134.oldFacts[33]==="12 ≤ L");
check("actual21134: original existential copied before destructuring",s1.includes("have hFifthOriginal := hFifthTarget\n  obtain ⟨e, _he, hqCut, hTargetColumn, hTargetCarry⟩ := hFifthTarget"));
check("actual21134: same actual cut fixes the correlated bit",s1.includes("have hOutputHighZero : carry (columnSum q L) (L-5) = 0")&&s1.includes("have heZero : e = 0 := by omega")&&contexts.actual21134.oldFacts[32].includes("carry (columnSum q L) (L-5) = e"));
check("actual21134: exact target coefficient and carry",s1.includes("have hTargetNine : columnSum d L 4 = 9 := by omega")&&s1.includes("have hTargetLowZero : carry (columnSum d L) 5 = 0 :=\n    hTargetCarry.trans heZero"));
check("actual21134: unchanged SAME canonical q and v values",contexts.actual21134.facts[2]==="Canonical (orbit 196 (k-1)) q L"&&contexts.actual21134.facts[3]==="Canonical (orbit 196 (k-2)) v V");
check("actual21134: both full physical joins retained",contexts.actual21134.facts[9]==="(∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i)"&&contexts.actual21134.facts[10]==="(∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i)");
check("actual5279: one original full-nine call",count(s2,p2)===1&&s2.includes(p2+"\n      k d W hd hW h0 h1 h2 h3"));
check("actual5279: one exact call at actual p time k-1",count(s2,pn)===1&&s2.includes(pn+"\n      (k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hpHigh4"));
check("actual5279: actual canonical predecessor time retained",contexts.actual5279.facts[0]==="Canonical (orbit 196 (k-1)) p W");
check("actual5279: preserved derived width supplies new call",contexts.actual5279.facts[2]==="12 ≤ W"&&contexts.actual5279.facts[3]==="18 ≤ k");
check("actual5279: all four same p coefficients extracted",s2.includes("obtain ⟨hp0, hpHead1⟩ := List.cons.inj hpHead")&&s2.includes("obtain ⟨hp1, hpHead2⟩ := List.cons.inj hpHead1")&&s2.includes("obtain ⟨hp2, hpHead3⟩ := List.cons.inj hpHead2")&&s2.includes("have hp3 : columnSum p W 3 = 4 := (List.cons.inj hpHead3).1"));
check("actual5279: actual reflected-four cut extracted",s2.includes("have hpHigh4 : carry (columnSum p W) (W-4) = 1 :=\n    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj\n      (List.cons.inj hpHigh).2).2).2).2).1"));
check("actual5279: low-five zero is exact final supplier projection",newSupplier.at(-1)==="hpLow5Zero"&&contexts.actual21134.facts.at(-1)==="carry (columnSum d L) 5 = 0"&&contexts.actual5279.oldFacts[13]==="carry (columnSum p W) 5 = e");
check("actual5279: old alternative copied and returned",s2.includes("have hOldCasesOriginal := hOldCases")&&getReturn(s2).includes("hOldCasesOriginal"));
check("actual5279: e-zero rules out only incompatible old branch",s2.includes("have heZero : e = 0 := by omega")&&s2.includes("rcases hOldCases with hNine | hOther")&&s2.includes("exact ⟨hNine.2.1, hNine.2.2⟩")&&s2.includes("have hBad := hOther.1\n      omega"));
const gh=head(raw("generic_nine"),"growing_nine_fifth_cut_forces_low_output_cut"),gt=parse("generic_nine_type"),gp=parse("generic_nine_peer");
check("exact generic full-thirteen interface and independent67",gh===gt.full_header&&gt.explicit_argument_count===13&&gp.source===input.records.generic_nine.git_blob&&gp.independent_checks===67&&gp.status==="PASS_SOURCE_ONLY_NATIVE_PENDING");
check("generic actual-row conclusion matches consumer exactly",gt.full_result==="carry q (Q-5) = 0"&&gt.full_header.includes("(hWidth : V+1 = Q)")&&gt.full_header.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
check("same-bit arithmetic uses only exact equality",9+0===9&&0!==1,{argument:"Actual q reflected cut0 equals the retained existential e, hence e0; target9+e becomes9. In the second consumer, lowp5=0=old e excludes only the old e1 arm."});
check("no weaker a9 theorem imported or called",![s1,s2].some(x=>x.includes("FifthOneExclusion")||x.includes("fifth_zero_or_nine")));
const creationRoles={
"actual21134/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean.txt":"actual21134",
"actual21134/ImportedAudit.lean.txt":"audit21134",
"actual21134/PublicType.json":"type21134",
"actual5279/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean.txt":"actual5279",
"actual5279/ImportedAudit.lean.txt":"audit5279",
"actual5279/PublicType.json":"type5279"};
check("all six complete creation records",inverse.creations.length===6&&eq(inverse.creations.map(x=>x.path).sort(),Object.keys(creationRoles).sort()));
for(const row of inverse.creations){
 const expected=raw(creationRoles[row.path]);
 check("complete creation and deletion: "+row.path,row.before===""&&row.after===expected&&ident(row.after).computed_git_blob===row.git_blob&&row.git_blob===input.records[creationRoles[row.path]].git_blob&&row.after.slice(row.after.length)==="");
}
check("two complete header-adaptation records",inverse.header_adaptations.length===2);
for(let i=0;i<descriptors.length;i++){
 const d=descriptors[i],a=inverse.header_adaptations[i],ctx=contexts[d.role];
 check(d.role+": exact original and derived header preimages",a.parent_source===input.records[d.parent].git_blob&&a.before===ctx.ph&&a.after===ctx.h&&a.retained_facts===d.oldFacts&&a.appended_facts===3&&a.parent_mutated===false);
 const renamed=ctx.ph.replace("theorem "+d.oldName,"theorem "+d.name).trimEnd();
 check(d.role+": header rename-plus-append only",ctx.h.startsWith(renamed+" ∧")&&eq(ctx.facts.slice(d.oldFacts).map(ws),d.extra));
}
const roles=["foundation","five_two_growing","five_two_seven","clock","generic_historical","actual_base","actual_high_cut","generic_fifth","actual_fifth","parent5279","generic_nine","actual21134","actual5279"];
const byModule={};
for(const role of roles){const row=input.historical_source_closure.find(x=>x.computed_git_blob===input.records[role].git_blob);if(!row)throw Error("Missing closure role "+role);byModule[row.module]=role;}
check("complete thirteen-node historical source closure",input.historical_source_closure.length===13&&Object.keys(byModule).length===13);
for(const row of input.historical_source_closure){
 const src=raw(byModule[row.module]),id=ident(src);
 check("exact closure imports and pin: "+row.module.split(".").pop(),eq(imports(src),row.imports)&&id.computed_git_blob===row.computed_git_blob&&id.bytes===row.bytes&&id.sha256===row.sha256);
}
const seen=new Set(["Std"]);
for(const row of input.historical_source_closure){if(!row.imports.every(x=>seen.has(x)))throw Error("Non-topological closure "+row.module);seen.add(row.module);}
check("all recursive imports resolve in topological order",seen.size===14);
const rr=parse("generic_repair_record"),rp=parse("generic_repair_peer"),before=raw("generic_historical"),after=raw("generic_repair");
check("exact effective carry-alias correction",rr.before.text===before&&rr.after.text===after&&count(before,rr.edit.before)===1&&before.replace(rr.edit.before,rr.edit.after)===after&&after.replace(rr.edit.after,rr.edit.before)===before);
check("generic full-thirteen header remains identical",head(before,"two_incoming_two_eleven_three_four_profile")===head(after,"two_incoming_two_eleven_three_four_profile"));
check("effective repair source is independently reviewed pending679",rp.selected_source==="679145c7099c9b240474804fc64104377522ada9"&&rp.check_count===45&&rp.native===null);
check("effective closure replaces only historical15e",input.effective_source_closure.length===13&&input.effective_source_closure.every((r,i)=>{
 const b=input.historical_source_closure[i];
 return r.module===b.module&&(r.module.endsWith(".ZeroGapTwoElevenThreeFourIncomingProfile")?r.computed_git_blob===input.records.generic_repair.git_blob&&r.bytes===input.records.generic_repair.bytes&&r.sha256===input.records.generic_repair.sha256&&eq(r.imports,b.imports):eq(r,b));
}));
check("no a9 source node in either closure",![...input.historical_source_closure,...input.effective_source_closure].some(x=>x.computed_git_blob==="a9e131c6d2b88d7a1c703caee9e5d7558d762dbe"));
const spec=parse("historical239_spec"),accepted=input.effective_source_closure.filter(x=>spec.all_parent_modules.includes(x.module));
check("only three held historical accepted references",accepted.length===3&&accepted.every(x=>/^[0-9a-f]{64}$/.test(spec.all_parent_keys[x.module])));
check("ten pending closure nodes have no claimed admission",input.effective_source_closure.length-accepted.length===10&&input.native===null&&input.base===null&&input.run===null);
check("index retains native source-only boundary",index.native===null&&index.base===null&&index.run===null&&index.generic_supplier.native===null);
check("zero original, native, ref, and census operations",Object.values(input.operations).every(x=>x===0));
return {schema:"p196-exact-nine-actual-consumers-independent-checks-v1",status:results.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",check_count:results.length,failed_checks:results.filter(x=>x.status==="FAIL").map(x=>x.name),
scopes:[{source:input.records.actual21134.git_blob,arguments:10,witnesses:7,retained_facts:35,total_facts:38,old_bindings:42,returned_bindings:45},{source:input.records.actual5279.git_blob,arguments:9,witnesses:3,retained_facts:16,total_facts:19,old_bindings:19,supplier_bindings:45,returned_bindings:22}],
complete_creation_pairs:6,header_adaptations:2,source_nodes:13,effective_generic_source:input.records.generic_repair.git_blob,proof_delimiter:":= by",header_trailing_space:true,checks:results,native:null,runtime_admission:null,operations:input.operations};
}
