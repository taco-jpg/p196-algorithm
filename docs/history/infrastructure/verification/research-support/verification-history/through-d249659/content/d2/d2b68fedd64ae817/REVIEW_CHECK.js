"use strict";
const H=new Function(X.hash_helper.body)(),groups={},failures=[];
function check(group,id,pass){const g=groups[group]??={passed:0,failed:0};if(pass)g.passed++;else{g.failed++;failures.push({group,id});}}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>s.replace(/\s+/g,"");
const read=id=>X.raw[id], json=id=>JSON.parse(read(id));
const sourceId="532ba8ca2cf77397d06cd93574d854c5059ee4e0",fullId="5d9d5545ced61e8d2413355849c12a35b57a23a9",importId="5e77d08242f45268b122217a184340e7d53c80d0";
const source=read(sourceId),full=read(fullId),imported=read(importId);
const P=json("d1e723a82b0795dd64a60c44528217d936536a66"),S=json("919e13cdb10564b4320723f50eaa9592d54edf27"),E=json("5c89a2367e45509e4a35f5306db225ac298c7a48"),U=json("44757c7d2c5a0902c23a8a43bc7287d9067175ee"),O=json("dd0bffb140c0a20e0e8d4e5eb6aef20cefd29707");
const packet=json("7ea7e86ed464f5abe1149bf61beed943705a1ef8"),target=P.targets[0],mod=target.module;
const fmod="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth",row=json("7fb8acf71309a8896c369c599b4617529e292a73");
check("input_identity","hash-helper-pin",eq(H.pin(X.hash_helper.body),X.hash_helper.pin));
for(const r of X.locators){check("input_identity",r.role,eq(H.pin(read(r.git_blob)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
for(const r of packet.files){check("author_packet",r.path,eq(H.pin(read(r.git_blob)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
check("author_packet","target-literal",eq(packet.selected,target));
check("author_packet","source-only",packet.status==="SOURCE_ONLY_UNCOMPILED"&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
check("author_packet","no-native",packet.native_actions===0&&packet.accepted_provider_replays===0&&packet.object_acquisitions===0);
check("contracts","exact-source-imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports));
check("contracts","full-import-only-target",eq([...full.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[mod]));
check("contracts","imported-import-only-target",eq([...imported.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[mod]));
const names=[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
check("contracts","two-public-theorems",names.length===2&&eq(names,target.theorem_endpoints.map(n=>n.split(".").at(-1))));
const headers=names.map(n=>source.slice(source.indexOf("theorem "+n)+("theorem "+n).length).split(":= by")[0]);
const examples=[...full.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(m=>m[1]);
check("contracts","full-three-examples",examples.length===3);
headers.forEach((h,i)=>check("contracts","full-type-"+i,norm(h)===norm(examples[i])));
const pred=source.match(/def LowSixthSourceAt[\s\S]*?: Prop :=([\s\S]*?)\n\ntheorem/)[1];
const expanded=full.match(/LowSixthSourceAt t n v d =\s*\(([\s\S]*?)\) := rfl/)[1];
check("contracts","complete-predicate-body",norm(pred)===norm(expanded));
check("contracts","predicate-declaration",target.predicate_bodies===1&&eq(target.definition_endpoints,["Direct196Overflow.BElevenNineOneElevenNineSixthGap.LowSixthSourceAt"]));
for(const [label,body] of [["source",source],["full",full],["imported",imported]]){
 const qs=[...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("queries",label,eq(qs,label==="source"?[]:target.theorem_endpoints));
 check("source_integrity",label+"-no-unsafe",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(body.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
}
check("source_integrity","auto-implicit-false",source.includes("set_option autoImplicit false"));
check("source_integrity","async-false",source.includes("set_option Elab.async false"));
check("source_integrity","private-macro-exact-module",source.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&source.includes("let space := \u0060Direct196Overflow.BTenEighteenZeroNineReturn"));
check("source_integrity","one-ng-cell-call",(source.match(/reuse119119GapTen\[ng_cell\]/g)||[]).length===1);
check("scope","explicit-port-in-both-public-types",headers.every(h=>norm(h).includes("(last:carry(columnSumdn)(n-5)=0)")));
check("scope","small-only-first-endpoint",norm(headers[0]).includes("(small:v≤2)")&&!norm(headers[1]).includes("(small:"));
check("scope","entire-low-sixth-conclusion",norm(headers[0]).endsWith(":LowSixthSourceAttnvd"));
check("scope","second-only-removes-two",norm(headers[1]).endsWith(":v≠2"));
const required=[
 "actual_eleven_nine_one_eleven_nine_earlier t n d room can first5",
 "obtain ⟨cross,bound,neutral,choices⟩ := port5 last",
 "let q := columnSum e n",
 "reuse119119GapTen[ng_cell] q n 5 b a v ad (by omega) zero low5 far5 out5",
 "(t-1) n (q 5) e (by omega) smallSource canE sixSource).1",
 "(t-1) n e (by omega) canE firstSource",
 "have smallSource : q 5≤8 := by omega",
 "have sourcePositive : 1≤q 5 :=",
 "have sourceUpper : q 5≤10 :=",
 "have sixthSource : q 5=10 := by omega",
 "have low6 : carry q 6=1 := by omega",
 "have far6 : carry q (n-6)=v := by omega",
 "have valueBound : v≤1 := by omega",
 "have upper : v≤1 := narrowed.2.2.1"];
required.forEach((s,i)=>check("new_composition","required-fragment-"+i,norm(source).includes(norm(s))));
const constructor="⟨positive,wide11,valueBound,at11,at12,e,canE,ad,next,maps,zero,sixSource,low1,low2q,low3,low4q,low5q,low6,far1,far2,far3q,far4,far5q,far6⟩";
check("new_composition","same-witness-complete-constructor",norm(source).includes(norm(constructor)));
const eSource=read("2fd7fb392d7a4ad3345fb49333d320c2083a48a1");
check("supplier_interfaces","earlier-full-port",norm(eSource).includes(norm("(carry (columnSum d n) (n-5)=0 → a+b=1 ∧ columnSum d n 5≤9 ∧ (columnSum d n 5=9 → carry (columnSum d n) (n-6)=0) ∧")));
check("supplier_interfaces","earlier-own-width-time",norm(eSource).includes(norm("10≤n ∧ 1≤t ∧ a<2 ∧ b<2 ∧ a+b≤1")));
const smallSource=read("dbda37c389a3d18e2b8ce5eec2f0fdb6b53ef136");
check("supplier_interfaces","small-api",norm(smallSource).includes(norm("(room : 6≤n) (small : v≤8) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,v]) : 1≤v ∧ 11≤n ∧")));
const upperSource=read("41e3348add1a9bfc76ee81b444dab6dc41980c83");
check("supplier_interfaces","upper-api",norm(upperSource).includes(norm("theorem actual_five_fourteen_ten_five_four_sixth_le_ten (t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 5=[5,14,10,5,4]) : columnSum d n 5≤10")));
const ten=read("2ef975fe4901cfb07027919377b52c6011d4bfca");
check("supplier_interfaces","ng-cell-equations",norm(ten).includes(norm("private def NgCell (x lo hi y a b : Nat) : Prop := x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b")));
check("supplier_interfaces","ng-cell-physical-indices",norm(ten).includes(norm("NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1)))")));
const prefix=read("bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647");
check("supplier_interfaces","prefix-fixed-list-definition",norm(prefix).includes(norm("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n"))&&norm(prefix).includes(norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")));
for(const m of Object.keys(S.providers))check("provider_rows","literal-small-"+m,eq(P.providers[m],S.providers[m]));
for(const [name,pp]of [["earlier",E],["upper",U]])for(const [m,r]of Object.entries(pp.providers))check("provider_rows",name+"-whole-"+m,eq(P.providers[m],r));
check("provider_rows","literal-f894-authority",eq(P.providers[fmod],row));
check("provider_rows","f894-not-failed-source",row.source.git_blob==="f894740007f227d4f45507d8b9ca9620a8dc8d90"&&row.object!=null);
for(const [m,r]of Object.entries(O.providers))check("history_rebinding","old124-literal-"+m,eq(E.providers[m],r));
for(const k of ["targets","graph","topological_order","standard_roots","minimal_target_closures"])check("history_rebinding","literal-"+k,eq(E[k],O[k]));
check("history_rebinding","neutral-row-literal",eq(E.pending_providers["P196.Direct196Overflow.BNeutralNineOneZero"],O.pending_providers["P196.Direct196Overflow.BNeutralNineOneZero"]));
check("history_rebinding","failed-d790-retained",O.pending_providers[fmod].source.git_blob==="d7906c60f590e3eb9247b76359cfa139627065ed"&&E.authority_resolution.old_status==="ORIGINAL_CONSUMED_FAILED");
check("history_rebinding","one-explicit-replacement",Object.keys(O.providers).length===124&&Object.keys(E.providers).length===125&&!(fmod in E.pending_providers)&&E.authority_resolution.authority.git_blob==="7fb8acf71309a8896c369c599b4617529e292a73");
const pendingUnion={};
for(const pp of [S,E,U])for(const [m,r]of [...Object.entries(pp.pending_providers),...pp.targets.map(t=>[t.module,t])]){pendingUnion[m]=r;check("pending_rows","literal-"+m,eq(P.pending_providers[m],r));}
check("pending_rows","exact-union",eq(Object.keys(pendingUnion).sort(),Object.keys(P.pending_providers).sort()));
for(const [m,r]of Object.entries(P.pending_providers)){check("pending_rows","source-only-"+m,r.status==="SOURCE_ONLY_UNCOMPILED"&&(r.object===null||r.object===undefined));}
const records={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))},standard=new Set(P.standard_roots);
check("graph","exact-node-set",eq(Object.keys(records).sort(),Object.keys(P.graph).sort()));
check("graph","counts",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===9&&P.targets.length===1&&Object.keys(records).length===163&&P.node_count===163);
let edges=0;const pos=new Map(P.topological_order.map((m,i)=>[m,i]));
check("graph","topological-permutation",pos.size===163&&eq([...pos.keys()].sort(),Object.keys(records).sort()));
for(const [m,r]of Object.entries(records)){
 check("graph","exact-import-row-"+m,eq(P.graph[m],r.imports));
 for(const dep of r.imports){if(standard.has(dep))continue;edges++;check("graph","closed-edge-"+m+"->"+dep,dep in records&&pos.get(dep)<pos.get(m));}
}
check("graph","project-edge-count",edges===250&&P.project_import_edges===250);
const reached=new Set();function visit(m){if(standard.has(m)||reached.has(m))return;reached.add(m);for(const d of P.graph[m])visit(d);}visit(mod);
check("graph","literal-minimal-closure",eq([...reached].sort(),[...P.minimal_target_closures[mod]].sort()));
check("graph","minimal162",reached.size===162);
const excluded=Object.keys(records).filter(m=>!reached.has(m));
check("graph","retained-surplus-explicit",eq(excluded,["P196.Actual196FiveFamilyFinalFReuse"]));
check("graph","reachable-qualified152",[...reached].filter(m=>m in P.providers).length===152);
for(const [m,body]of [[mod,source],["P196.Direct196Overflow.BElevenNineOneElevenNineEarlier",eSource],["P196.Direct196Overflow.BFiveNineTenFifteenNineSmallSixth",smallSource],["P196.Direct196Overflow.BFiveFourteenTenFiveFourSixth",upperSource]]){
 check("selected_source_rows",m,eq(H.pin(body),records[m].source));
 check("selected_source_rows",m+"-imports",eq([...body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),records[m].imports));
}
check("scope","no-native-plan-credit",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&P.status==="SOURCE_ONLY_UNCOMPILED");
return {schema:"p196-119119-gap-independent-actual-check-v1",status:failures.length?"FINDINGS":"PASS_SOURCE_METADATA_ONLY",groups,passed:Object.values(groups).reduce((s,g)=>s+g.passed,0),failed:failures.length,failures,observed_graph:{qualified:153,qualified_reachable:152,pending:9,target:1,nodes:163,project_edges:250,minimal_including_target:162,retained_unused:excluded},native_actions:0,accepted_provider_replays:0,object_reads:0,source_edits:0};
