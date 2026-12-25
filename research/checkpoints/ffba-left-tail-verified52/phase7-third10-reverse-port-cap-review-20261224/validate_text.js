function validate(P,H){
const f=P.files,s=f["RootEightPhaseSevenTenSixHeadsReversePort.lean"],p=f["support/RootEightPhaseSevenTenSixHeads.lean"],ca=f["support/RootEightPhaseTenTwoSevenLateHead.lean"],checks=[],ck=(name,passed)=>checks.push({name,passed:!!passed});
const m=JSON.parse(f["manifest.json"]),d=JSON.parse(f["dependency_bindings.json"]),heads=JSON.parse(f["all_headers.json"]),registry=JSON.parse(f["axiom_registry.json"]),ip=JSON.parse(f["interface_preservation.json"]);
ck("Exactly21 author files",Object.keys(f).length===21);
for(const x of P.readbacks)ck("Exact author readback "+x.path,H.sha256(f[x.path])===x.sha256&&H.utf8(f[x.path]).length===x.bytes);
for(const x of m.files)ck("Manifest file identity "+x.path,H.sha256(f[x.path])===x.sha256&&H.utf8(f[x.path]).length===x.bytes);
ck("Current exact source pin",H.sha256(s)===m.source_sha256&&H.utf8(s).length===m.source_utf8_bytes&&m.source_sha256==="7bc4848ce394b6feb30c3cdd2fae2f9e1b780e6dec196119263b5b9ad64e32dc");
const si=H.inspectLeanSource(s),pi=H.inspectLeanSource(p),ai=H.inspectLeanSource(f["support/RootEightPhaseTenTwoSevenNineHeadBounds.lean"]);
ck("Three total public/private headers",Object.keys(si.declarations).length===3&&Object.keys(heads).length===3);
for(const [n,x] of Object.entries(si.declarations))ck("Exact header "+n,heads[n.split(".").at(-1)]===x.header.replace(/ :=$/,""));
ck("Two exact audits",si.audits.length===2&&JSON.stringify(si.audits)===JSON.stringify(m.endpoints)&&JSON.stringify(registry.endpoints)===JSON.stringify(m.endpoints));
ck("Two direct imports",JSON.stringify(si.imports)===JSON.stringify(d.sources.slice(0,2).map(x=>x.module)));
ck("Exact accepted501 context",H.sha256(P.core_text)===d.core_sha256&&d.core_sha256==="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77"&&d.accepted_count===501);
const core=JSON.parse(P.core_text);
for(const x of d.sources){
 ck("Exact source support "+x.module,H.sha256(f[x.path])===x.source_sha256&&H.utf8(f[x.path]).length===x.bytes);
 ck("Exact imports "+x.module,JSON.stringify(H.inspectLeanSource(f[x.path]).imports)===JSON.stringify(x.imports));
 if(x.status==="ACCEPTED501"){const c=core.pairs.find(y=>y.module===x.module);ck("Accepted source/object/import tuple "+x.module,c&&c.source_sha256===x.source_sha256&&c.object_sha256===x.accepted_tuple.object_sha256&&JSON.stringify(c.imports)===JSON.stringify(x.accepted_tuple.imports));}
 else ck("Pending support remains pending "+x.module,x.status==="SOURCE_REVIEWED_NATIVE_PENDING"&&!core.pairs.some(y=>y.module===x.module));
}
for(const [path,sha,source] of [["reviews/six_heads_root_review.json","c309a74430712ca42c0674f5e54ea14528ff45f7e154fe8efaf81f11b82ce525","2002e735a7a5e87b2e3f38b99f70c757fa61311dd20ef6e89082f8b6b14a0404"],["reviews/late_head_cap_review.json","4f12d6086c185b4a933c4011950e4551bcf36b0f2f7870c2674eee3005ea8c8e","ca42c7cc6cfae58060895e9507d79709cdb638d27b1a32c7aa0b66c0fc3407c2"]]){
 const r=JSON.parse(f[path]);ck("Exact adopted review "+path,H.sha256(f[path])===sha);ck("Review binds current source "+path,(r.source_sha256||r.current_source?.sha256)===source&&r.status.startsWith("PASS"));
}
const oldName="UniformCapLeftTailDynamics.returning_phase10_two_seven_third10_six_heads",newName=oldName+"_reverse_port";
const oh=pi.declarations[oldName].header,nh=si.declarations[newName].header;
ck("Full old physical header prefix",nh.startsWith(oh.replace("returning_phase10_two_seven_third10_six_heads","returning_phase10_two_seven_third10_six_heads_reverse_port").replace(/ :=$/,"")+" ∧"));
ck("Interface file exact old/current headers",ip.old_header===oh.replace(/ :=$/,"")&&ip.current_header===nh.replace(/ :=$/,""));
ck("Whole old result is returned unchanged",s.includes("refine ⟨B,hbase,hsource,h9bounds,hfourth,hsix,?_⟩"));

function names(t){const end=t.indexOf("returning_phase10_two_seven_phase9_head_bounds Q"),pre=t.slice(0,end),start=pre.lastIndexOf("  obtain ⟨");return pre.slice(start+10,pre.indexOf("⟩ :=",start)).replace(/\s/g,"").split(",");}
const nn=names(s),pp=names(p);
ck("Fifty head-bound fields retained",nn.length===50&&pp.length===50);
for(const [i,name] of [[1,"b9"],[2,"D9"],[8,"s9"],[12,"hr9"],[24,"hr7"],[31,"huw9"],[44,"hthree9"]])ck("Exact used head-bound projection "+i,nn[i]===name);
ck("Head-bound API called on same A/T",s.includes("returning_phase10_two_seven_phase9_head_bounds Q h R A T z hz hrow10 hsrc"));
ck("Actual third10 fixed to s9",s.includes("[hr7,huw9,List.tail_cons,List.headD_cons] using hs10"));
ck("Three-front scalar projection matches exact order",f["support/RootEightPhaseSevenNextFronts.lean"].includes("(b=4 ∧ x=10 ∧ e=1 ∧ s=14 ∧ d=1)")&&f["support/RootEightPhaseSevenNextFronts.lean"].includes("(b=9 ∧ x=6 ∧ e=0 ∧ s=12 ∧ d=1)")&&s.includes("h14.2.2.2.1")&&s.includes("h12.2.2.2.1"));
ck("Actual b witnesses identified by whole Q9",s.includes("h9word.symm.trans hr9")&&s.includes("fun W : List Nat => W.tail.headD 0"));
ck("True low inlet normalized only after b4",s.includes("[hb4,Nat.reduceAdd,Nat.reduceDiv] using hAimage"));
ck("B identity uses same exact Q15 tail",s.includes("hB15.symm.trans hC15")&&s.includes("same_early_trace_B Q V B' B hbase' hbase"));
ck("Q15 projection matches reviewed ca42",ca.includes("rcases h16 with ⟨_,_,hrow15,_⟩")&&s.includes("rcases hB16 with ⟨_,_,hB15,_⟩"));
ck("Q15 projection matches accepted f774 consumer",f["support/RootEightPhaseFifteenHeadTenSecondPhysical.lean"].includes("rcases h16 with ⟨_,_,hrow15,_⟩"));
ck("A identity uses same complete R word",s.includes("hRword'.symm.trans hRword")&&s.includes("fun W : List Nat => W.tail.tail"));
ck("A nonempty and R prefix projections exact",f["support/RootEightPhaseTenTwoSevenPhysical.lean"].includes("bounded A ∧ A≠[] ∧ R=3::9::A")&&s.includes("hAne : A≠[] := hsrc.2.1")&&s.includes("hRword : R=3::9::A := hsrc.2.2.1"));
ck("Excluded A12 transported only after A identity",s.includes("simpa only [hAA] using hA12'"));
ck("Actual carry bound uses same reverse tail",s.includes("let c := exitCarry P.reverse 1")&&s.includes("List.mem_reverse.mp hx"));
ck("Complete aligned terminal pair retained",s.includes("(himage : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)"));
ck("Actual source reverse outlet supplies quotient0",s.includes("[List.reverse_cons,exit_append,exitCarry,c] using hDr"));
ck("Both empty raw cases have exact nonempty premises",s.includes("| nil => exact False.elim (hDne rfl)")&&s.includes("| nil => exact False.elim (hAne rfl)"));
ck("No free carry or numerical census",!/\b(sorry|admit|native_decide|run_tac)\b|\baxiom\s/.test(s));
ck("Local Accounting namespace",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
ck("All options unchanged",JSON.stringify(s.match(/^set_option.*$/gm))===JSON.stringify(p.match(/^set_option.*$/gm)));
ck("Outside frozen36",m.scope==="OUTSIDE_FIXED_COMPLETION36");
ck("Unavailable deeper defining text disclosed",d.projection_limit.includes("was not reconstructed"));
return{schema:"p196-b10-reverse-port-static-checks/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",passed:checks.filter(x=>x.passed).length,total:checks.length,execution_context:"CLOUD_V8_TEXT_HASH_AND_INTERFACE_ONLY",checks,compiler_calls:0,checker_calls:0,accepted_replays:0,numeric_queries:0};
}
