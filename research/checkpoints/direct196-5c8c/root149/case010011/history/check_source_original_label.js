"use strict";
return function check010011(I,H) {
 const checks=[];
 const need=(b,n,detail)=>checks.push({name:n,pass:!!b,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=JSON.parse(I.plan), LP=JSON.parse(I.late_plan), SP=JSON.parse(I.selected_parent_plan);
 const prior=JSON.parse(I.prior_complete_inputs), union=JSON.parse(I.whole_union);
 const source=I.source, audit=I.audit, imported=I.imported;
 const target=P.targets[0].module;
 const priorBodies=Object.fromEntries(Object.entries(prior.actual_provider_sources).map(([m,v])=>[m,typeof v==='string'?v:v.body]));
 const bodies={...priorBodies,
   "P196.DigitCarry.SurvivingCylinderAncestry":I.surviving_source,
   ...prior.pending_sources,
   "P196.Direct196Overflow.BFourFourteenFourteenElevenLate":I.late_source,
   [target]:source};
 const parseImports=s=>Array.from(s.matchAll(/^import\s+([^\r\n]+)/gm)).flatMap(m=>m[1].trim().split(/\s+/));
 const rows={...P.providers,...P.pending_providers,[target]:P.targets[0]};
 const facts=[];
 for(const[m,r]of Object.entries(rows)) {
  const s=bodies[m];
  need(typeof s==="string","complete source "+m);
  if(typeof s!=="string")continue;
  const pin=H.pin(s);
  need(pin.git_blob===(r.source.git_blob||r.source.blob)&&pin.bytes===r.source.bytes&&pin.sha256===r.source.sha256,"literal source tuple "+m);
  need(same(parseImports(s),r.imports),"whole actual imports "+m);
  need(same(parseImports(s).filter(x=>x.startsWith("P196.")),P.graph[m]),"project import graph "+m);
  facts.push({module:m,source:pin,imports:parseImports(s)});
 }
 for(const[m,r]of Object.entries(LP.providers))need(same(r,P.providers[m]),"entire old136 row "+m);
 let extra=0,shared=0;
 for(const[m,r]of Object.entries(SP.providers)) {
  if(LP.providers[m]){shared++;need(same(r,P.providers[m]),"entire shared124 row "+m)}
  else {extra++;need(same(r,P.providers[m]),"entire historical21 row "+m)}
 }
 need(shared===124&&extra===21,"exact source unions");
 need(Object.keys(P.providers).length===158,"158 inherited source records");
 need(Object.keys(P.pending_providers).length===4,"four imported pending modules");
 need(Object.values(P.providers).filter(r=>r.object===null).length===22,"22 historical null object records");
 const historic=P.providers["P196.DigitCarry.SurvivingCylinderAncestry"];
 need(historic.object===null&&historic.authority.original_receipt.git_blob===H.pin(I.surviving_receipt).git_blob,"exact Surviving original receipt and unknown object");
 need(historic.authority.historical_qualification.includes("No fourth gate is inferred"),"historical three-stage qualification");
 const seen=new Set(),active=new Set(),order=[],cycle=[];
 function visit(m){if(seen.has(m))return;if(active.has(m)){cycle.push(m);return}active.add(m);for(const n of P.graph[m]||[])visit(n);active.delete(m);seen.add(m);order.push(m)}
 visit(target);
 need(cycle.length===0,"acyclic project imports");
 need(seen.size===Object.keys(rows).length&&seen.size===163,"minimal163 nodes");
 need(same(order,P.topological_order),"exact topological order");
 need(Object.values(P.graph).reduce((n,x)=>n+x.length,0)===243,"243 project edges");
 need(!Object.keys(rows).some(x=>/TerminalNineGrowingCylinders|TerminalGrowingSixthExclusion|BFiveTwelveTenTwelveNine|SurvivingGrowthReturn/.test(x)),"no optional Root S/T9/Sixth/32 chain");
 need(same(P.targets[0].audit,H.pin(audit))&&same(P.targets[0].imported_axiom_audit,H.pin(imported)),"complete audit tuples");
 const pub=source.match(/^theorem actual_late_four_fourteen_fourteen_eleven_impossible[\s\S]*?(?= := by)/m)?.[0];
 need(pub===I.public_header,"literal full public header");
 need(audit.includes(I.public_header.replace(/^theorem actual_late_four_fourteen_fourteen_eleven_impossible/,"example")),"audit reproduces complete public type");
 const endpoint="Direct196Overflow.BFourFourteenFourteenElevenLateExcluded.actual_late_four_fourteen_fourteen_eleven_impossible";
 need(imported.includes("#print axioms _root_."+endpoint)&&audit.includes("#print axioms _root_."+endpoint),"both separate endpoint prints");
 need((source.match(/^theorem /gm)||[]).length===1,"one new public theorem");
 need((source.match(/^#print axioms /gm)||[]).length===1,"one source endpoint");
 need(!/\b(sorry|admit|native_decide|by_contra|unsafe|partial)\b/.test(source),"no unsupported proof or bypass tokens");
 need(!/^axiom\s/m.test(source),"no custom axiom");
 need(source.includes("102≤t")&&source.includes("(room : 6≤L)")&&source.includes("(hh : h<2)"),"original entrance guards retained");
 const parsedLayers=[];
 for(const m of source.matchAll(/private def layer(\d+) : List \(List Nat\) :=\n\s*(\[[\s\S]*?\])\n\n/g))parsedLayers[Number(m[1])]=JSON.parse(m[2]);
 need(parsedLayers.length===31,"31 literal layer definitions");
 for(let i=0;i<31;i++){
  need(same(parsedLayers[i],union.layers[i]),"complete saved layer"+i);
  need(union.layers[i].length===union.counts[i]&&union.layers[i].every(p=>p.length===6),"six-column count layer"+i);
 }
 need(union.counts[0]===220&&union.counts[30]===0,"220 initial words and EMPTY30");
 need(union.counts.reduce((a,b)=>a+b,0)===4987,"4987 retained words");
 need(union.inverse_engine_reexecuted===false,"union assembly did not rerun inverse layers");
 for(let i=0;i<30;i++)need(source.includes("private theorem layer"+i+"_checked : closedStep layer"+i+" layer"+(i+1)+"=true := by\n  decide"),"new ordinary kernel cover"+i);
 need(source.includes("∀ h b c r k j : Fin 2, ∀ s : Fin 19"),"closed finite physical domain");
 const constraints=[
 "c.val+h.val≤1+r.val","k.val+h.val≤1+r.val",
 "(7+2*h.val+9*r.val+k.val)/10=r.val","(s.val+j.val)/10=k.val",
 "9≤(s.val+r.val)%10+(7+2*h.val+9*r.val+k.val)%10"];
 constraints.forEach(c=>need(source.includes(c),"initial constraint "+c));
 const physical=[
 "nextFarY : carry (columnSum y K) (K-6)≤1",
 "rw [show K-1-5=K-6 by omega,yr5] at reflectedY",
 "have ySixth : 9≤columnSum y K 5 := by omega",
 "acceptedLate010Ten[growing_emission]",
 "(mapsZ 5 (by omega)).symm.trans emitted",
 "(columnSum z R 5+carry (columnSum z R) (R-6))/10=k",
 "⟨carry (columnSum z R) (R-6),nextFarZ⟩",
 "jointC jointK terminalD terminalZ emissionBound",
 "rw [aZero,Nat.mul_zero,Nat.add_zero] at z1"];
 physical.forEach(c=>need(source.includes(c),"SAME-row physical application "+c));
 need(source.includes("actual_late_four_fourteen_fourteen_eleven_history"),"existing full history consumed");
 need(source.includes("allLayers.length+37≤t-2")&&source.includes("change 31+37≤t-2"),"31-node driver guard at own Z clock");
 need(source.includes("have lastEmpty : allLayers.getLastD []=[] := rfl"),"exact empty last layer conclusion");
 const helper=I.helper_fragment;
 need(source.includes(helper),"complete selected private helper body literal");
 need(helper.includes("actual_safeCut_false")&&helper.includes("closedChain_actual196"),"both private interfaces present");
 need(helper.includes("actual_prefix_inverse_closed"),"accepted generic actual inverse referenced");
 for(const name of ["cover5_checked","cover12_checked","cover16_checked"])need(helper.includes(name),"existing checked cut-tail API "+name);
 need(helper.includes("actual_six_four_ten_impossible"),"accepted6410 reused directly");
 need(!/by decide[\s\S]{0,70}coverChain/.test(helper),"no declared old coverage graph rerun");
 need(!helper.includes("actual196_no_cover0_if_two_clock_pal"),"no palindrome-dependent all-age wrapper");
 need(source.includes(I.header_fragment)&&source.includes(I.main_fragment)&&source.includes(I.cert_fragment)&&source.includes(I.array_fragment),"all preserved Env source fragments literal");
 const cp=JSON.parse(I.coupling_peer_map);
 need(cp.checks.passed===56&&cp.checks.failed===0&&cp.subject_source==="eb92cfafbfb2e99552d787626aea5707f809ad0d","bounded distinct physical coupling peer");
 for(const k of ["native_actions","accepted_provider_rebuilds","accepted_provider_replays","object_reads","provider_restorations","host_actions","ref_actions"])need(P[k]===0,"zero "+k);
 return {schema:"p196.010011.actual-author-source-checks.v1",
  status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FINDINGS_PRESERVED",
  checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
  source:H.pin(source),audit:H.pin(audit),imported:H.pin(imported),plan:H.pin(I.plan),
  graph:{providers:158,pending:4,target:1,nodes:163,edges:243},
  exact_source_facts:facts,
  qualification:"Executed exact source, metadata, public-type, literal-array and original-source-graph checks only. New by-decide cover proofs are written, not kernel-evaluated. No Lean/native/provider/object operation."};
};
