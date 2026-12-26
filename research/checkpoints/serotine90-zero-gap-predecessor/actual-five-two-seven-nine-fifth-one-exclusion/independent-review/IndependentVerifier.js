function reviewActual5279FifthOne(input) {
"use strict";
const U=Function(input.utility.content+"\nreturn P196RawDataBytes;")();
const checks=[];
const ok=(name,p,detail=null)=>checks.push({name,status:p?"PASS":"FAIL",detail});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const raw=n=>input.records[n].content;
const json=n=>JSON.parse(raw(n));
const ws=s=>s.replace(/\s+/g," ").trim();
const count=(s,t)=>s.split(t).length-1;
const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1].trim());
const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
const head=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<a)throw Error("Missing theorem "+n);return s.slice(a,b);};
const split=(s,sep)=>{
let p=0,b=0,c=0,a=0,start=0;const out=[];
for(let i=0;i<s.length;i++){const x=s[i];if(x==="(")p++;else if(x===")")p--;else if(x==="[")b++;else if(x==="]")b--;else if(x==="{")c++;else if(x==="}")c--;else if(x==="⟨")a++;else if(x==="⟩")a--;
if(!p&&!b&&!c&&!a&&s.startsWith(sep,i)){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}if(p<0||b<0||c<0||a<0)throw Error("Unbalanced syntax");}
if(p||b||c||a)throw Error("Unclosed syntax");out.push(s.slice(start).trim());return out;};
const body=h=>split(h.slice(h.indexOf("∃ ")),",").slice(1).join(",").trim();
const args=h=>[...h.slice(0,h.indexOf("\n    ∃")).matchAll(/\(([A-Za-z0-9_' ]+) :/g)].flatMap(m=>m[1].trim().split(/\s+/));
const identityMatches=(r,s=r.content)=>{const x=id(s);return x.bytes===r.bytes&&x.computed_git_blob===(r.git_blob||r.computed_git_blob)&&x.sha256===r.sha256;};
ok("reviewed utility identity",identityMatches(input.utility));
for(const [n,r] of Object.entries(input.records))ok("complete raw identity: "+n,identityMatches(r),{bytes:r.bytes,git_blob:r.git_blob});
const s=raw("source"),au=raw("audit"),ty=json("types"),ix=json("index");
const name="actual196_five_two_seven_nine_fifth_zero_or_nine";
const mod="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthOneExclusion";
const h=head(s,name),facts=split(body(h),"∧");
const ph=head(raw("parent"),"actual196_five_two_seven_nine_fifth_profile"),parentFacts=split(body(ph),"∧");
const expectedArgs=["k","d","W","hd","hW","h0","h1","h2","h3"];
ok("exact module and namespace",ty.module===mod&&ix.module===mod&&s.includes("namespace "+mod+"\n")&&s.endsWith("end "+mod+"\n"));
ok("sole public endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[name]));
ok("literal full public header",h===ty.full_header);
ok("nine exact caller arguments",eq(args(h),expectedArgs)&&eq(ty.explicit_arguments,expectedArgs)&&ty.argument_count===9);
ok("all original caller types unchanged",h.slice(h.indexOf("\n"),h.indexOf("\n    ∃"))===ph.slice(ph.indexOf("\n"),ph.indexOf("\n    ∃")));
ok("exact trailing-space delimiter",h.endsWith(" ")&&count(s,h+":= by")===1&&count(s,h+" := by")===0,{delimiter:":= by",header_trailing_space:true});
ok("full imported example header",count(au,h.replace("theorem "+name,"example")+":= by")===1);
ok("full imported nine-argument application",au.includes("  exact "+mod+"."+name+"\n    k d W hd hW h0 h1 h2 h3\n"));
ok("both exact axiom-audit commands",count(au,"#print axioms "+mod+"."+name)===1&&count(s,"#print axioms "+name)===1);
ok("two immediate imports and target-only audit import",eq(imports(s),["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile","P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"])&&eq(imports(au),[mod]));
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
ok("exact parent options in source and audit",eq(s.match(/^set_option .*$/gm),options)&&eq(au.match(/^set_option .*$/gm),options)&&options.every(x=>raw("parent").includes(x)));
const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"");
ok("ordinary proof without new trusted constructs",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(clean)&&!/^private |^def |^opaque |^constant /m.test(clean));
ok("six exact result witnesses",h.includes("∃ (p q v : Nat → Nat) (V e f : Nat),")&&eq(ix.returned_witnesses,["p","q","v","V","e","f"]));
ok("thirty-seven complete facts",facts.length===37&&ix.total_result_facts===37);
ok("sixteen literal parent facts",parentFacts.length===16&&ty.retained_parent_result.trim()===body(ph)&&s.includes(ty.retained_parent_result+" ∧"));
ok("parent facts retain exact order",eq(facts.slice(0,16).map(ws),parentFacts.map(ws)));
const added=["Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) v V","Admissible W (columnSum q W)","Admissible V (columnSum v V)","V+1 = W","11 ≤ V","carry (columnSum q W) W = 0","carry (columnSum v V) V = 1","nextWidth (columnSum q W) W = W","nextWidth (columnSum v V) V = W","(∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i)","(∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i)","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock.TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W","columnSum v V 4 = 9","carry (columnSum v V) 5 = 0","carry (columnSum v V) (V-5) = 1","carry (columnSum q W) 5 = 1","carry (columnSum q W) (W-5) = e","columnSum q W 5 ≤ 9"];
ok("nineteen added row and carry facts",eq(facts.slice(16,35).map(ws),added.map(ws)));
const seven=["columnSum q W 5 = 9","carry (columnSum q W) (W-6) = 1","carry (columnSum q W) 6 = 1","columnSum p W 5 = 0","carry (columnSum p W) 6 = 0","carry (columnSum p W) (W-5) = 0","f = 0"];
const eOne=split(facts[35].slice(1,-1).replace(/^e = 1 →\s*/,""),"∧").map(ws);
ok("all seven correlated e-one facts",eq(eOne,seven)&&eq(ix.e_one_conclusion,seven)&&ty.correlated_e1_facts===7);
ok("exact supplied-target fifth conclusion",ws(facts[36])==="(columnSum d W 4 = 0 ∨ columnSum d W 4 = 9)");
const pc="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile";
const sc="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.actual196_two_eleven_three_four_high_cut_fifth_profile";
ok("one parent call on supplied target",count(s,pc)===1&&s.includes(pc+"\n      k d W hd hW h0 h1 h2 h3"));
ok("one full supplier call on retained p",count(s,sc)===1&&s.includes(sc+"\n      (k-1) p W hp (by omega) hp0 hp1 hp2 hp3 hpHigh4"));
const obtainList=prefix=>{const a=s.indexOf("obtain ⟨"+prefix),b=s.indexOf("⟩ :=",a);return s.slice(a+8,b).split(",").map(x=>x.trim());};
const oldBind=obtainList("p, e, f,");
const oldExpected=["p","e","f","hp","hpa","hW12","hk18","hpNG","hpWidth","hpd","hpHead","hpLow","hpHigh","he","hf","hp4","hpLow5","hpHigh5","hOldCases"];
ok("nineteen parent bindings",eq(oldBind,oldExpected));
const supplierBind=obtainList("q, v, V,");
const supplierExpected=["q","v","V","_a","_b","_c","_h","_hW8","_hk9","hqCan0","hvCan0","hqa","hva","hVW","hqWidth","hvWidth","hqp","hvq","hClock","_hqHead","_hqLow","_hqHigh","_ha","_hb","_hc","_hh","_hvHead","_hvLow","_hvHigh","_hW9","_hk11","_hq4","_hv3","hv4","_hvLow4","hvLow5","_hvHigh4","hvHigh5","hqLow5","hFifth","_hW12","_hk17"];
ok("all forty-two supplier bindings",eq(supplierBind,supplierExpected));
const sh=head(raw("actual_fifth"),"actual196_two_eleven_three_four_high_cut_fifth_profile"),sa=json("actual_fifth_api");
ok("exact full-ten supplier header and 35 facts",sh===sa.full_header&&sa.explicit_argument_count===10&&split(body(sh),"∧").length===35);
ok("supplier canonical values and complete joins",["Canonical (orbit 196 (k-1)) q L","Canonical (orbit 196 (k-2)) v V","(∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i)","(∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i)"].every(x=>sh.includes(x)));

const sourceObligations=[
["two actual time identities",["have hQTime : k-1-1 = k-2 := by omega","have hVTime : k-1-2 = k-3 := by omega","simpa only [hQTime] using hqCan0","simpa only [hVTime] using hvCan0"]],
["room derived from returned V+1=W and W>=12",["have hV11 : 11 ≤ V := by omega"]],
["same prefix and reflected-four extraction",["obtain ⟨hp0, hpHead1⟩ := List.cons.inj hpHead","have hpHigh4 : carry (columnSum p W) (W-4) = 1","(List.cons.inj hpHigh).2"]],
["clock proposition retained before destructuring",["have hClockFacts := hClock","rcases hClockFacts with ⟨_, _, _, hvG, hqNG, _⟩"]],
["actual bit equality through same p low-five",["obtain ⟨e', _he', hqHigh5', _hp4', hpLow5'⟩ := hFifth","have heSame : e' = e := hpLow5'.symm.trans hpLow5","hqHigh5'.trans heSame"]],
["delayed reflected index normalized",["have hVIndex : V-1-4 = V-5 := by omega","change extended (columnSum v V) V (V-5) =\n      (columnSum v V 4 + carry (columnSum v V) (V-1-4)) % 10 at h"]],
["actual delayed coefficient and reflected bit",["rw [hVIndex, hv4, hvHigh5] at h\n    exact h"]],
["growing emission uses full v-q join",["folded_emission_overflow (columnSum v V) V 5 (by omega) hvG","have hj := hvq 5 (by omega)","simpa only [hDelay, hvLow5, Nat.add_zero] using hj.symm.trans h"]],
["bound applies to emitted q fifth",["have hq5Emission : columnSum q W 5 = columnSum v V 5 % 10","Nat.mod_lt (columnSum v V 5) (by decide : 0 < 10)"]],
["W-minus-six index normalized",["have hWIndex : W-1-5 = W-6 := by omega","simpa only [hWIndex, hqHigh5, heOne] using h"]],
["actual q reflected-six carry bound",["have hqHigh6Bound := carry_bounded (columnSum q W) W hqa.2.2.1\n      (W-6) (Nat.sub_le W 6)"]],
["q upper quotient and forced nine/one",["(1 : Nat) = (columnSum q W 5 + carry (columnSum q W) (W-6)) / 10","have hq5Nine : columnSum q W 5 = 9 := by omega","have hqHigh6One : carry (columnSum q W) (W-6) = 1 := by omega"]],
["q lower recursion uses literal six",["change carry (columnSum q W) 6 =\n      (columnSum q W 5 + carry (columnSum q W) 5) / 10 at hqLower\n    rw [hq5Nine, hqLow5] at hqLower"]],
["nongrowing q emission uses full q-p join",["next_column_no_overflow (columnSum q W) W 5\n      (by omega) hqa.2.2.2.1 hqNG","have hOut := hqp 5 (by omega)"]],
["nongrowing balance explicitly normalizes low-six",["change nextColumns (columnSum q W) W 5 +\n        10 * (carry (columnSum q W) 6 + carry (columnSum q W) (W-5)) =\n      2 * columnSum q W 5 + carry (columnSum q W) 5 +\n        carry (columnSum q W) (W-1-5) at hqBalance"]],
["all correlated q balance substitutions",["rw [hOut, hWIndex, hqHigh5, heOne, hq5Nine, hqLow5,\n      hqLow6One, hqHigh6One] at hqBalance"]],
["p lower recursion uses same p and literal six",["change carry (columnSum p W) 6 =\n      (columnSum p W 5 + carry (columnSum p W) 5) / 10 at hpLower\n    rw [hp5Zero, hpLow5, heOne] at hpLower"]],
["p upper next bit bounded and index normalized",["have hpHigh6Bound := carry_bounded (columnSum p W) W hpa.2.2.1\n      (W-6) (Nat.sub_le W 6)","rw [hWIndex, hp5Zero] at hpUpper"]],
["all seven correlated conclusions returned",["exact ⟨hq5Nine, hqHigh6One, hqLow6One, hp5Zero,\n      hpLow6Zero, hpHigh5Zero, hfZero⟩"]],
["final disjunction uses retained f correlation",["exact Or.inr hNine.2.2","obtain ⟨_, _, _, _, _, _, hfZero⟩ := hOne hZero.1","exact Or.inl (hZero.2.trans hfZero)"]]
];
for(const [name,needles] of sourceObligations)ok(name,needles.every(x=>s.includes(x)));
const ret=s.slice(s.lastIndexOf("  exact ⟨p, q, v,"),s.indexOf("\n\n#print axioms"));
const returned=ret.slice(ret.indexOf("⟨")+1,ret.lastIndexOf("⟩")).split(",").map(x=>x.trim());
const expectedReturn=["p","q","v","V","e","f","hp","hpa","hW12","hk18","hpNG","hpWidth","hpd","hpHead","hpLow","hpHigh","he","hf","hp4","hpLow5","hpHigh5","hOldCases","hqCan","hvCan","hqa","hva","hVW","hV11","hqNG","hvG","hqWidth","hvWidth","hqp","hvq","hClock","hv4","hvLow5","hvHigh5","hqLow5","hqHigh5","hq5Bound","hOne","hFinal"];
ok("all forty-three exact returned bindings",returned.length===43&&eq(returned,expectedReturn));
ok("no new representative or unproved row choice",!/\b(canonical_exists|Classical\.choose|choose|canonical_predecessor|representation_next)\b/.test(clean));
const laws={
folded_delay_update:"theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10 ",
folded_emission_overflow:"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i) ",
folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 ",
next_column_no_overflow:"theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i) ",
carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 "
};
for(const [n,l] of Object.entries(laws))ok("accepted public Foundation signature: "+n,head(raw("foundation"),n)===l&&!raw("foundation").includes("private "+l));
const arithmetic=[
{name:"delayed remainder",actual:(9+1)%10,expected:0},
{name:"q low-six quotient",actual:Math.floor((9+1)/10),expected:1},
{name:"p fifth from complete balance",actual:2*9+1+1-10*(1+1),expected:0},
{name:"p low-six quotient",actual:Math.floor((0+1)/10),expected:0},
{name:"p reflected cut for next-bit zero",actual:Math.floor((0+0)/10),expected:0},
{name:"p reflected cut for next-bit one",actual:Math.floor((0+1)/10),expected:0}
];
ok("six fixed ground arithmetic evaluations",arithmetic.every(x=>x.actual===x.expected),arithmetic);
ok("q upper uniqueness threshold without enumeration",9+1===10&&8+1<10&&9+0<10,{argument:"q5<=9 and r<=1 bound their sum by10; quotient1 forces sum10, hence q5=9 and r=1."});

const inv=json("inverse"),roleByPath={"ZeroGapActualFiveTwoSevenNineFifthOneExclusion.lean.txt":"source","ImportedAudit.lean.txt":"audit","PublicType.json":"types"};
ok("three complete creation records",inv.files.length===3&&eq(inv.files.map(x=>x.path).sort(),Object.keys(roleByPath).sort()));
for(const file of inv.files){
 const role=roleByPath[file.path],after=raw(role);
 ok("complete creation bodies: "+role,file.before.source===""&&file.after.source===after&&identityMatches(file.after,after)&&identityMatches(file.before,""));
 let forward=file.before.source;
 for(const st of file.stages){if(forward.slice(st.position,st.position+st.before.length)!==st.before)throw Error("Forward preimage mismatch");forward=forward.slice(0,st.position)+st.after+forward.slice(st.position+st.before.length);}
 let reverse=file.after.source;
 for(const st of file.inverse){if(reverse.slice(st.position,st.position+st.before.length)!==st.before)throw Error("Reverse preimage mismatch");reverse=reverse.slice(0,st.position)+st.after+reverse.slice(st.position+st.before.length);}
 ok("whole forward and reverse: "+role,forward===after&&reverse===""&&file.stages.length===1&&file.inverse.length===1);
}
const observed={public_args:expectedArgs.length,parent_facts_retained:parentFacts.length,total_facts:facts.length,return_fields:returned.length,supplier_destruct_fields:supplierBind.length,exact_header_boundary:count(s,h+":= by")===1,exact_audit_boundary:count(au,h.replace("theorem "+name,"example")+":= by")===1,literal_parent_prefix:s.includes(ty.retained_parent_result+" ∧"),source_identity:id(s),no_sorry_axiom_unsafe:!/\b(sorry|admit|unsafe|axiom)\b/.test(clean),native:null};
const draft=json("draft_structure");
ok("all existing bounded draft checks reproduced",Object.keys(observed).every(k=>eq(observed[k],draft[k])));
const roleByModule={};
for(const role of ["foundation","five_two_growing","five_two_seven","clock","generic_historical","actual_base","actual_high_cut","generic_fifth","actual_fifth","parent","source"]){
 const row=input.historical_source_closure.find(x=>x.computed_git_blob===input.records[role].git_blob);
 if(!row)throw Error("Missing closure source "+role);roleByModule[row.module]=role;
}
ok("eleven complete historical source nodes",Object.keys(roleByModule).length===11&&input.historical_source_closure.length===11);
for(const row of input.historical_source_closure){
 const r=input.records[roleByModule[row.module]];
 ok("direct imports and source pin: "+row.module.split(".").pop(),eq(imports(r.content),row.imports)&&identityMatches(row,r.content));
}
const seen=new Set(["Std"]);
for(const row of input.historical_source_closure){if(!row.imports.every(x=>seen.has(x)))throw Error("Closure order violation "+row.module);seen.add(row.module);}
ok("complete topological source order",seen.size===12&&input.historical_source_closure[10].module===mod);
const rr=json("generic_repair_record"),old=raw("generic_historical"),fixed=raw("generic_repair");
ok("historical and repaired preimages exact",rr.before.text===old&&rr.after.text===fixed&&rr.before.source_git_blob===input.records.generic_historical.git_blob&&rr.after.source_git_blob===input.records.generic_repair.git_blob);
ok("one complete proof-only alias edit and inverse",count(old,rr.edit.before)===1&&old.replace(rr.edit.before,rr.edit.after)===fixed&&count(fixed,rr.edit.after)===1&&fixed.replace(rr.edit.after,rr.edit.before)===old);
ok("generic full-thirteen header and imports unchanged",head(old,"two_incoming_two_eleven_three_four_profile")===head(fixed,"two_incoming_two_eleven_three_four_profile")&&eq(imports(old),imports(fixed)));
const rp=json("generic_repair_peer");
ok("independent generic repair remains native-pending",rp.selected_source===input.records.generic_repair.git_blob&&rp.source_before===input.records.generic_historical.git_blob&&rp.check_count===45&&rp.status==="PASS_SOURCE_REPAIR_NATIVE_PENDING"&&rp.native===null);
ok("effective closure changes only the reviewed generic source",input.effective_source_closure.length===11&&input.effective_source_closure.every((r,i)=>{
 const before=input.historical_source_closure[i];
 return r.module===before.module&&(r.module.endsWith(".ZeroGapTwoElevenThreeFourIncomingProfile")?r.computed_git_blob===input.records.generic_repair.git_blob&&r.bytes===input.records.generic_repair.bytes&&r.sha256===input.records.generic_repair.sha256&&eq(r.imports,before.imports):eq(r,before));
}));
const spec=json("historical239_spec"),accepted=input.effective_source_closure.filter(x=>spec.all_parent_modules.includes(x.module));
const expectedAccepted=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"];
ok("three historical accepted-module references",eq(accepted.map(x=>x.module),expectedAccepted)&&accepted.every(x=>/^[0-9a-f]{64}$/.test(spec.all_parent_keys[x.module])));
ok("eight pending nodes without runtime admission",input.effective_source_closure.length-accepted.length===8&&input.native===null&&input.base===null&&input.run===null);
ok("draft preserves source-only dependency distinction",ix.dependency_qualification.includes("actual263")&&ix.dependency_qualification.includes("source-only")&&ix.native===null&&ix.base===null&&ix.run===null);
ok("source and audit identities unchanged",ty.source.computed_git_blob===input.records.source.git_blob&&ty.audit.computed_git_blob===input.records.audit.git_blob&&ix.files.find(x=>x.path==="ZeroGapActualFiveTwoSevenNineFifthOneExclusion.lean.txt").git_blob===input.records.source.git_blob);
ok("no native, provider, original, ref, or enumeration action",Object.values(input.operations).every(x=>x===0));
return {schema:"p196-actual5279-fifth-one-exclusion-independent-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",check_count:checks.length,failed_checks:checks.filter(x=>x.status==="FAIL").map(x=>x.name),
scope:{full_arguments:9,witnesses:6,retained_parent_facts:16,total_result_facts:37,correlated_e_one_facts:7,returned_bindings:43,supplier_bindings:42,complete_creation_pairs:3,source_nodes:11,historical_accepted_module_references:3,pending_closure_nodes:8},
historical_generic_source:input.records.generic_historical.git_blob,effective_generic_source:input.records.generic_repair.git_blob,exact_proof_delimiter:":= by",header_has_trailing_space:true,checks,native:null,runtime_admission:null,operations:input.operations};
}
