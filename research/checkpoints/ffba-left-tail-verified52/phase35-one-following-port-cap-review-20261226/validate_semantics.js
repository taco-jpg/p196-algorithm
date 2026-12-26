function validateJ1Following(H,s,o,p,contracts,d) {
const checks=[];function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name)}
ck("exact current source",H.sha256(s)==="730905cce5a425240f4d578bdc16e1fd3cbd46e62a25c2c067a992769f32a7bb"&&H.utf8(s).length===21129);
ck("exact unexecuted predecessor",H.sha256(o)==="63d4546a7252c5d8aaa982a4d7cc3f668ab6dcab1616a42b747a29efd9a212ff"&&H.utf8(o).length===21141);
for(const k of ["inverse_exact","headers_exact","imports_exact","audits_exact"])ck(k,d[k]);
const i=H.inspectLeanSource(s);ck("15 complete declarations",Object.keys(i.declarations).length===15);ck("three audits",i.audits.length===3&&i.audits.every(n=>i.declarations[n]));
ck("sole direct import",JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback"]));
ck("no admitted proof or execution",!/\b(sorry|admit|unsafe|native_decide|run_cmd)\b/.test(s)&&!s.includes("#eval"));
ck("fixed limits",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option Elab.async false")&&s.includes("set_option autoImplicit false"));
const ps=p["RootEightPhaseThirtyFiveOnePullback.lean"];ck("exact complete f363 supplier",H.sha256(ps)==="f363c78be670588b30c859483d93713cadf5b179b9a13c1e45c4321cd60ad301");
for(const c of contracts){ck(c.name+" source hash",H.sha256(p[c.path])===c.source_sha256);ck(c.name+" full defining text",p[c.path].includes(c.text)&&H.sha256(c.text)===c.sha256)}
const ph=H.inspectLeanSource(ps).declarations["UniformCapLeftTailDynamics.PhaseThirtyFiveOnePullback.returning_phase35_five_third_one_sources"].header;
const pr=ph.slice(ph.indexOf("Head12CompleteTrace Q"),ph.lastIndexOf(":=")).replace(/\s+/g,"");
const nh=i.declarations[i.audits[1]].header.replace(/\s+/g,"");
ck("whole f363 result exact first conjunct",nh.includes("("+pr+")∧"));
const q=s.match(/obtain ⟨([^⟩]*hQ36[^⟩]*)⟩ := h3138/);
ck("actual Q36 projection17of24",q&&q[1].split(",").length===24&&q[1].split(",")[16].trim()==="hQ36");
const tr=contracts.find(x=>x.name==="PhaseThirtyOneThirtyEightTrace").text;
ck("complete defining field17",tr.slice(tr.indexOf(": Prop :=")+9).split("∧")[16].trim()==="bounded (Q 36)");
ck("eleven coupled predicates",contracts.find(x=>x.name==="Head12CompleteTrace").text.split("∧").length===11);
for(const t of ["refine ⟨hprior,?_⟩","let U := aligned A (a/10) 1","have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2","simpa only [h39] using hraw","exact ⟨S,by simpa only [hv6],hSne,hS⟩","phase34AfterCell 1 M=N++[10]","phase36AfterFourteen (aligned (5::1::N) 0 1)=(6::S)++[4]","hSr : exitCarry S.reverse 0=0","hRword : R=aligned (6::S) 0 0","hPword : P=phase8Prefix R 8","hp6 : P.tail.headD 0≤6","hp3 : P.tail.headD 0≠3","f=1 ∧ n=1 ∧ r=0 ∧ p=2","have hRactual : R=12::9::b::U","have htailr : exitCarry (b::U).reverse 0=0","P.tail.tail.headD 0=(b+1)%10+9","14≤P.tail.tail.headD 0","P.tail.tail.headD 0≤17","exitCarry P.tail.tail.reverse 1=1","have hd : (2+f+1)/10=0","phase36OneTail I 3=H++[4]"])ck("reviewed actual-word obligation "+t,s.includes(t));
return{schema:"p196-independent-source-api-validation/v1",status:"PASS",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,archive_reads:0,numerical_census_calls:0};
}