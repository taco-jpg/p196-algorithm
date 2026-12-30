function reviewEarlierTwo(S,A,refs,H,E){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
 const flat=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g," ").trim();
 const all=[...A.own,...A.called],texts=new Map(refs.map(r=>[r.pin.git_blob,r]));
 for(const r of A.source_identities){const s=texts.get(r.pin.git_blob);ck("whole.source.present."+r.module,!!s);ck("whole.source.pin."+r.module,eq(H.pin(s.text),flat(r.pin)));}
 ck("all75.whole.sources",texts.size===75&&A.source_identities.length===75);
 const own=E(S.text,S.module,S.path,ck);
 ck("seven.own.declarations",own.length===7&&A.own.length===7);
 ck("219.called",A.called.length===219);
 for(const r of all){
  const src=texts.get(r.source.git_blob),k=r.module+"."+r.name;
  ck(k+".source.descriptor",!!src&&eq(flat(src.pin),flat(r.source)));
  ck(k+".type.body.boundary",r.type+r.separator+r.body===r.full);
  for(const f of ["full","type","body"])ck(k+"."+f+".pin",eq(H.pin(r[f]),flat(r[f+"_pin"])));
  const a=H.utf8(src.text).slice(r.start_byte,r.end_byte),b=H.utf8(r.full);
  ck(k+".complete.byte.interval",a.length===b.length&&a.every((v,i)=>v===b[i]));
  ck(k+".complete.char.interval",src.text.slice(r.char_start,r.char_end)===r.full);
 }
 for(const d of own){
  const a=A.own.find(r=>r.name===d.name);ck("independent.own.present."+d.name,!!a);
  ck("independent.own.full."+d.name,d.full.trimEnd()===a.full);
  ck("independent.own.type."+d.name,d.type===a.type);
  ck("independent.own.body."+d.name,d.body.trimEnd()===a.body);
 }
 const expectedImports=Array.from({length:31},(_,i)=>"P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+(22+i)).concat(["P196.W20ScalarT240.ActualThreeForestSequence","P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport"]);
 const imports=[...S.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ck("exact33.direct.imports",eq(imports,expectedImports));
 for(const m of imports)ck("direct.import.bound."+m,A.source_identities.some(r=>r.module===m));
 const publicDecl=A.own.find(r=>r.name==="caps_earlier_two22_excluded");
 const expectedType="theorem caps_earlier_two22_excluded\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n    (hentry : (rows.getD (b+22) []).take 14∈forestMembers twoTree22) :\n    False ";
 ck("exact.public.statement.no.extra.premise",publicDecl.type===expectedType);
 ck("source.six.private.helpers",A.own.filter(r=>r.full.startsWith("private ")).length===6);
 ck("one.public.print",eq([...S.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),["caps_earlier_two22_excluded"]));
 for(const kind of ["one","two"]){
  const d=A.own.find(r=>r.name===kind+"Sequence");
  const names=[...d.body.matchAll(new RegExp(kind+"Tree(\\d+)","g"))].map(m=>Number(m[1]));
  ck(kind+".sequence.exact22through53",eq(names,Array.from({length:32},(_,i)=>22+i)));
  ck(kind+".getD.empty.default",d.body.endsWith("].getD j (.leaf .empty)"));
 }
 ck("exact.depth.definition",compact(A.own.find(r=>r.name==="fullDepth").body)==="15-(j+1)/4");
 ck("exact.guard.definition",compact(A.own.find(r=>r.name==="guardSequence").body)==="oneGuard (22+j) q");
 const phases=[];
 for(let s=22;s<=52;s++){
  const exact="change StepClaim "+s+" oneTree"+s+" twoTree"+s+" (.leaf .empty)\n        oneTree"+(s+1)+" twoTree"+(s+1)+" (.leaf .empty) (oneGuard "+(s+1)+")\n      refine ⟨oneStep"+s+",twoStep"+s+",?_⟩\n      intro c\n      rfl";
  ck("step."+s+".same.one.two.empty.third",S.text.includes(exact));
  for(const kind of ["one","two"]){
   const r=A.called.find(r=>r.name===kind+"Step"+s);
   const typ=kind==="one"?"theorem oneStep"+s+" : forestStepClaim "+s+" oneAt"+s+" oneTree"+(s+1)+" (oneGuard "+(s+1)+")":"theorem twoStep"+s+" : projectedForestStepClaim "+s+" twoAt"+s+" oneTree"+(s+1)+" twoTree"+(s+1)+" (oneGuard "+(s+1)+")";
   ck("step."+s+"."+kind+".complete.type",compact(r.type)===typ);
  }
  phases.push({source_phase:s,target_phase:s+1,one:"oneStep"+s,two:"twoStep"+s,third_source:".leaf .empty",third_target:".leaf .empty",guard:"oneGuard "+(s+1),proof:"Exact retained certificates; empty-third implication is rfl."});
 }
 ck("31.exact.step.branches",(S.text.match(/change StepClaim /g)||[]).length===31);
 ck("same.actual.guard.arguments",S.text.includes("have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36"));
 ck("depth.both.bounds",S.text.includes("j≤31 → 3≤fullDepth j ∧ fullDepth j≤width"));
 ck("depth.exact.advance",S.text.includes("fullDepth (j+1)=fullDepth j-advance (22+j)"));
 ck("depth.original.advance.definition",A.called.find(r=>r.name==="advance").body.includes("if t % 4 = 0 then 1 else 0"));
 ck("guard.subtraction.identity",S.text.includes("have hs : 22+(j+1)-21=(j+1)+1 := by omega"));
 ck("same.actual.guard.target",S.text.includes("have hg := guards (22+(j+1)) (by omega) (by omega)"));
 ck("only.two.actual.entry",S.text.includes("exact Or.inr (Or.inl hentry)"));
 ck("whole.sequence.same.row.call",S.text.includes("have hfinal := caps_sequence width rows hc b hb\n    22 31 (by decide) fullDepth oneSequence twoSequence\n    (fun _ => (.leaf .empty : Forest)) guardSequence\n    hdepth hnext hsteps hguards hstart"));
 ck("final.same.phase53",S.text.includes("(rows.getD (b+53) []).take 5∈oneAt53 ∨\n    (rows.getD (b+53) []).take 6∈twoAt53 ∨\n    (rows.getD (b+53) []).take 7∈([] : List (List Nat)) at hfinal"));
 ck("both.empty.old.endpoints",S.text.includes("private theorem empty_one53 : oneAt53=[] := by\n  rfl")&&S.text.includes("private theorem empty_two53 : twoAt53=[] := by\n  rfl"));
 ck("same31sequence.limit",A.called.find(r=>r.name==="caps_sequence").type.includes("(hend : start+steps≤53)"));
 ck("generic.actual.inlets.retained",A.called.find(r=>r.name==="caps_projected_forests_forward_mem").type.includes("(hkw : k≤width)")&&A.called.find(r=>r.name==="caps_guarded_triple_forests_forward_mem").type.includes("(hkw : k≤width)"));
 ck("no.escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom |^unsafe /gm.test(S.text));
 ck("no.finite.certificate.replay.script",!S.text.includes("decide +kernel"));
 return{schema:"p196-earlier-two22-independent-full-comparison-v1",status:"ALL_CHECKS_PASS_SOURCE_ONLY_NATIVE_PENDING",subject:S.pin,checks,counts:{checks:checks.length,passed:checks.length,whole_sources:75,own:7,called:219,exact_step_pairs:31,public_endpoints:1,prints:1},complete_declarations:{own:A.own,called:A.called},whole_source_map:A.source_identities,phase_bindings:phases,source_contract:{expected_type:expectedType,width:15,start:22,steps:31,last:53,entry_depth:14,terminal_depths:[5,6,7],third:"empty throughout",extra_case_code_or_provider_premises:0},execution:{source_invocations:0,finite_predicate_evaluations:0,recurrence_calls:0,old_object_or_attempt_reads:0},qualification:"Independent complete source/API check; the old finite statements and proof bodies are reused without execution. Native elaboration and acceptance remain pending."};
}
