"use strict";
const H=new Function(X.hash_helper.body)(),groups={},failures=[];
function check(g,id,p){const r=groups[g]??={passed:0,failed:0};if(p)r.passed++;else{r.failed++;failures.push({group:g,id});}}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),read=s=>X.raw[s],json=s=>JSON.parse(read(s));
const source=read("ffac49f88132bfd461b73ff124bf39232781fd2c"),full=read("326fbe638aa45c7d32600f326c32d0fc628cc427"),imported=read("11c23fd54230c38ce915641d43a4e8370ac74570");
const P=json("e041355e289c8b9c25981d9555c5d9ecd28fcf5d"),G=json("d1e723a82b0795dd64a60c44528217d936536a66"),E=json("d311c4fbc8c691b9e33365b152255fbf28af6b8c"),O=json("f9229743564713383ccdf7c850797b24f745c086"),packet=json("b3b3fd36582b02a00f4bcf15940ea365ecf33073");
const target=P.targets[0],mod=target.module,cmod="P196.Direct196Overflow.BFifteenZeroNineGrowingCuts",cRow=json("728b9523fdde507da522982fa3768744b432d88d");
for(const r of X.locators)check("input_identity",r.role,eq(H.pin(read(r.git_blob)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
check("input_identity","hash-helper",eq(H.pin(X.hash_helper.body),X.hash_helper.pin));
for(const r of packet.files)check("author_packet",r.path,eq(H.pin(read(r.git_blob)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
check("author_packet","selected-literal",eq(target,packet.selected));
check("scope","source-only-null-object",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null&&packet.status==="SOURCE_ONLY_UNCOMPILED");
const names=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),headers=names.map(n=>source.slice(source.indexOf("theorem "+n)+n.length+8).split(":= by")[0]),examples=[...full.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(m=>m[1]);
check("contracts","two-full-public-endpoints",names.length===2&&eq(names,target.theorem_endpoints.map(n=>n.split(".").at(-1))));
check("contracts","full-three-examples",examples.length===3);
headers.forEach((h,i)=>check("contracts","literal-full-header-"+i,norm(h)===norm(examples[i])));
const pred=source.match(/def TwoOneElevenThreeSmallSixthAt[\s\S]*?: Prop :=([\s\S]*?)\n\ntheorem/)[1],expanded=full.match(/TwoOneElevenThreeSmallSixthAt t n u v d =\s*\(([\s\S]*?)\) := rfl/)[1];
check("contracts","full-expanded-body",norm(pred)===norm(expanded));
check("contracts","one-public-predicate",target.predicate_bodies===1&&eq(target.definition_endpoints,["Direct196Overflow.BTwoOneElevenThreeSmallSixthGap.TwoOneElevenThreeSmallSixthAt"]));
check("contracts","source-imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports));
for(const [label,body]of [["full",full],["imported",imported]]){
 check("contracts",label+"-single-target-import",eq([...body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[mod]));
 check("queries",label,eq([...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.theorem_endpoints));
}
check("queries","source-zero",!source.includes("#print axioms"));
for(const [label,body]of [["source",source],["full",full],["imported",imported]])check("integrity",label+"-no-unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(body.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
check("integrity","auto-implicit-false",source.includes("set_option autoImplicit false"));
check("integrity","async-false",source.includes("set_option Elab.async false"));
check("scope","exact-original-caller-guards",headers.every(h=>norm(h).includes("(room:6≤n)(small:u≤1)")&&norm(h).includes("(head:wordPrefix(columnSumdn)6=[2,1,11,3,u,v])")&&!/\((last|far|late|clock)\b/.test(h)));
const old=read("ef52f7ed69829726f042882fb1970d1f54c12495");
const oldPred=old.match(/def TwoOneElevenThreeSmallHistoryAt[\s\S]*?: Prop :=([\s\S]*?)\n\ntheorem/)[1];
const oldInner=oldPred.split("∃ K : Nat,")[1].trim();
const newInner=pred.split("∃ (e : Nat → Nat) (K : Nat),")[1].split("v=(columnSum e K 5+1)%10+9")[0].trim().replace(/∧\s*$/,"");
check("same_history","all13-inner-fields-literal",norm(oldInner)===norm(newInner));
check("same_history","old-fifth-equality-retained",norm(oldPred).startsWith("v=1∧")&&norm(pred).startsWith("u=1∧"));
check("same_history","same-existential-types",oldPred.includes("∃ e : Nat → Nat, ∃ K : Nat,")&&pred.includes("∃ (e : Nat → Nat) (K : Nat),"));
const calls=[
 "actual_two_one_eleven_three_small_history t n u d room small can first5",
 "let q := columnSum e K",
 "reuse2113GapTen[growing_emission] q K 5 ad (by decide) (by omega) one",
 "rw [out5,low5,q4,far5] at emitted",
 "have law : v=(q 5+1)%10+9 := emitted",
 "(reuse2113GapEarlier[reflected_five_zero_sixth] q K ad roomK far5).1",
 "actual_eleven_nine_one_eleven_nine_sixth_ne_two (t-1) K (q 5) e roomK canE sourceSix far5",
 "(t-1) K (q 5) e roomK smallSource canE sourceSix far5",
 "(v=9 ∧ q 5=9) ∨ (10≤v ∧ q 5=v-10 ∧ LowSixthSourceAt (t-1) K (q 5) e)",
 "t n u v d room small can head).2.2.2.1"];
calls.forEach((s,i)=>check("same_history","same-composition-"+i,norm(source).includes(norm(s))));
check("same_history","entire-constructor",norm(source).includes(norm("⟨uone,lower,upper,notTwelve,e,K,positive,roomK,width,canE,ad,next,maps,one,source,low4,low5,far4,far5,law,sourceBound,sourceNotTwo,selected⟩")));
check("same_history","only-one-history-call",(source.match(/actual_two_one_eleven_three_small_history t n u d/g)||[]).length===1);
const gap=read("532ba8ca2cf77397d06cd93574d854c5059ee4e0"),earlier=read("2fd7fb392d7a4ad3345fb49333d320c2083a48a1"),ten=read("2ef975fe4901cfb07027919377b52c6011d4bfca");
check("interfaces","old2113-public-type",norm(old).includes(norm("(t n v : Nat) (d : Nat → Nat) (room : 6≤n) (small : v≤1) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 5=[2,1,11,3,v]) : TwoOneElevenThreeSmallHistoryAt t n v d")));
check("interfaces","old-reflected-bound",norm(earlier).includes(norm("private theorem reflected_five_zero_sixth (q : Nat → Nat) (n : Nat) (ad : Admissible n q) (room : 6≤n) (far5 : carry q (n-5)=0) : q 5≤9 ∧ (q 5=9 → carry q (n-6)=0)")));
check("interfaces","accepted-growing-emission",norm(ten).includes(norm("private theorem growing_emission (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10")));
for(const [macro,module,space]of [["reuse2113GapTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],["reuse2113GapEarlier","P196.Direct196Overflow.BElevenNineOneElevenNineEarlier","Direct196Overflow.BElevenNineOneElevenNineEarlier"]]){
 check("interfaces",macro+"-private-binding",source.includes("let supplier := \u0060"+module)&&source.includes("let space := \u0060"+space));
}
check("interfaces","gap-explicit-last",gap.includes("(last : carry (columnSum d n) (n-5)=0)"));
check("interfaces","gap-complete-predicate",gap.includes("def LowSixthSourceAt")&&gap.includes("carry (columnSum e n) (n-5)=1 ∧ carry (columnSum e n) (n-6)=v"));
const parentPeer=json("461d77c701544761cae78a6ccd391ad759d3ad11");
check("parent_peer","ef52-exact",parentPeer.selected_source==="ef52f7ed69829726f042882fb1970d1f54c12495"&&parentPeer.selected_plan==="f9229743564713383ccdf7c850797b24f745c086"&&parentPeer.actual_checks.failed===0&&parentPeer.native_actions===0);
const gapPeer=json("975c170b133dfe8a02cdd1241533a6d95f97d921");
check("parent_peer","gap-exact",gapPeer.selected.source==="532ba8ca2cf77397d06cd93574d854c5059ee4e0"&&gapPeer.selected.plan==="d1e723a82b0795dd64a60c44528217d936536a66"&&gapPeer.checks.source_findings===0&&gapPeer.native_actions===0);
for(const [m,r]of Object.entries(G.providers))check("providers","literal-gap-"+m,eq(P.providers[m],r));
for(const [m,r]of Object.entries(E.providers))check("providers","literal-ef52-"+m,eq(P.providers[m],r));
check("providers","whole-actual-c72-row",eq(P.providers[cmod],cRow)&&cRow.status==="LOCAL_FOUR_GATE_VERIFIED");
check("providers","exact-c72-successor",cRow.source.git_blob==="825cab035cbdd7334df26f53b1114b67c90806dc"&&cRow.object.git_blob==="4fd1947114344fe1311fa02e7352a6b7037537f9");
check("providers","no-canonical-promotion",cRow.authority.canonical_pool_admission===false);
check("providers","four-original-stages",eq(cRow.authority.ordered_original_stages.map(s=>s.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&cRow.authority.ordered_original_stages.every(s=>s.status==="PASS"&&s.returncode===0));
for(const [m,r]of Object.entries(O.providers))check("rebound_history","literal124-"+m,eq(E.providers[m],r));
for(const k of ["targets","graph","topological_order","standard_roots","minimal_target_closures"])check("rebound_history","unchanged-"+k,eq(E[k],O[k]));
check("rebound_history","old-failed-pin-retained",O.pending_providers[cmod].source.git_blob==="c72dc4a1317d498e92f56ef2c9d38afb3dba59ae"&&E.authority_resolution.old_source.git_blob===O.pending_providers[cmod].source.git_blob);
check("rebound_history","one-explicit-replacement",Object.keys(O.providers).length===124&&Object.keys(E.providers).length===125&&!(cmod in E.pending_providers)&&E.authority_resolution.original_four_gate_row.git_blob==="728b9523fdde507da522982fa3768744b432d88d");
for(const [m,r]of Object.entries(E.pending_providers))check("rebound_history","other-pending-literal-"+m,eq(r,O.pending_providers[m]));
const pending={};for(const pp of [G,E])for(const [m,r]of [...Object.entries(pp.pending_providers),...pp.targets.map(t=>[t.module,t])]){pending[m]=r;check("pending","whole-row-"+m,eq(P.pending_providers[m],r));}
check("pending","exact12-union",Object.keys(pending).length===12&&eq(Object.keys(pending).sort(),Object.keys(P.pending_providers).sort()));
for(const [m,r]of Object.entries(P.pending_providers))check("pending","no-promotion-"+m,r.status==="SOURCE_ONLY_UNCOMPILED"&&(r.object===null||r.object===undefined));
const records={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))},std=new Set(P.standard_roots),pos=new Map(P.topological_order.map((m,i)=>[m,i]));
check("graph","exact167nodes",Object.keys(P.providers).length===154&&Object.keys(P.pending_providers).length===12&&P.targets.length===1&&Object.keys(records).length===167&&P.node_count===167);
check("graph","node-set",eq(Object.keys(records).sort(),Object.keys(P.graph).sort()));
check("graph","topological-permutation",pos.size===167&&eq([...pos.keys()].sort(),Object.keys(records).sort()));
let edges=0;for(const [m,r]of Object.entries(records)){
 check("graph","imports-"+m,eq(P.graph[m],r.imports));
 for(const d of r.imports)if(!std.has(d)){edges++;check("graph","edge-"+m+"->"+d,d in records&&pos.get(d)<pos.get(m));}
}
check("graph","edges256",edges===256&&P.project_import_edges===256);
const reached=new Set();function visit(m){if(std.has(m)||reached.has(m))return;reached.add(m);for(const d of P.graph[m])visit(d);}visit(mod);
check("graph","exact-reachable166",reached.size===166&&eq([...reached].sort(),[...P.minimal_target_closures[mod]].sort()));
const excluded=Object.keys(records).filter(m=>!reached.has(m));
check("graph","unchanged-inherited-surplus",eq(excluded,["P196.Actual196FiveFamilyFinalFReuse"]));
check("graph","reachable-qualified153",[...reached].filter(m=>m in P.providers).length===153);
for(const [m,b]of [[mod,source],["P196.Direct196Overflow.BTwoOneElevenThreeSmallFifth",old],["P196.Direct196Overflow.BElevenNineOneElevenNineSixthGap",gap]]){
 check("selected_sources",m,eq(H.pin(b),records[m].source));
 check("selected_sources",m+"-imports",eq([...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]),records[m].imports));
}
check("scope","zero-native",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&P.status==="SOURCE_ONLY_UNCOMPILED");
return {schema:"p196-2113-sixth-gap-distinct-source-check-v1",status:failures.length?"FINDINGS":"PASS_SOURCE_METADATA_ONLY",groups,passed:Object.values(groups).reduce((s,g)=>s+g.passed,0),failed:failures.length,failures,graph:{qualified:154,reachable_qualified:153,pending:12,target:1,nodes:167,project_edges:256,minimal_including_target:166,retained_unused:excluded},native_actions:0,accepted_provider_replays:0,old_certificate_executions:0,object_acquisitions:0,source_edits:0};
