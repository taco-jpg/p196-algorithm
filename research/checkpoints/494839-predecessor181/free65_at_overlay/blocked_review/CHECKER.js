function reviewFree65Consumer(input,H) {
  const checks=[];
  const check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
  const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const byPin=new Map(input.files.map(f=>[f.pin.git_blob,f]));
  const source=byPin.get(input.source.git_blob);
  const api=input.api;
  check("all-author-paths-unique",new Set(input.files.map(f=>f.path)).size===input.files.length,input.files.length);
  for(const f of input.files) {
    const p=H.pin(f.text);
    check("file/"+f.path,pinEq(p,f.pin),p);
  }
  for(const s of api.source_map) {
    const f=byPin.get(s.git_blob);
    check("whole-source/"+s.module,!!f&&pinEq(H.pin(f.text),s),s);
    if(f) check("module-namespace/"+s.module,/\nnamespace W20ScalarT240(?:[.\n])/.test(f.text),f.path);
  }
  for(const [group,records] of [["own",api.own],["called",api.called]]) {
    for(const d of records) {
      const f=byPin.get(d.source.git_blob);
      const at=f?f.text.indexOf(d.full):-1;
      check(group+"/"+d.qualified_name+"/full",at>=0&&f.text.indexOf(d.full,at+1)<0,d.full_pin);
      check(group+"/"+d.qualified_name+"/span",at>=0&&H.utf8(f.text.slice(0,at)).length===d.start_byte&&d.end_byte-d.start_byte===H.utf8(d.full).length,{start:d.start_byte,end:d.end_byte});
      check(group+"/"+d.qualified_name+"/reconstruction",d.type+d.separator+d.body===d.full,{type:d.type_pin,body:d.body_pin});
      check(group+"/"+d.qualified_name+"/full-pin",pinEq(H.pin(d.full),d.full_pin),d.full_pin);
      check(group+"/"+d.qualified_name+"/type-pin",pinEq(H.pin(d.type),d.type_pin),d.type_pin);
      check(group+"/"+d.qualified_name+"/body-pin",pinEq(H.pin(d.body),d.body_pin),d.body_pin);
      check(group+"/"+d.qualified_name+"/name",d.qualified_name===d.namespace+"."+d.name&&d.full.startsWith((d.private?"private ":"")+d.kind+" "+d.name),d.qualified_name);
      check(group+"/"+d.qualified_name+"/source-pin",!!f&&pinEq(f.pin,d.source),d.source);
    }
  }
  check("own-count",api.own.length===9,api.own.length);
  check("called-count",api.called.length===49,api.called.length);
  const decls=[...source.text.matchAll(/^(?:private )?(?:def|abbrev|theorem|structure|inductive)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  check("entire-own-declaration-inventory",JSON.stringify(decls)===JSON.stringify(api.own.map(d=>d.name)),decls);
  const prints=[...source.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("seven-prints-exact",JSON.stringify(prints)===JSON.stringify(api.own.filter(d=>d.kind==="theorem").map(d=>d.name)),prints);
  const imports=[...source.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  check("three-direct-imports",JSON.stringify(imports)===JSON.stringify(["P196.W20ScalarT240.Terminal22Selected16Free65Finite","P196.W20ScalarT240.Terminal22Selected16ShorterProvidersConsumer","P196.W20ScalarT240.Terminal53Stronger79ForestConsumer"]),imports);
  check("no-source-proof-bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source.text),null);
  const find=(name)=>api.called.find(d=>d.name===name);
  const own=(name)=>api.own.find(d=>d.name===name);
  check("provider-eleven-fields",JSON.stringify([...find("ProviderCertificate").body.matchAll(/^  ([A-Za-z0-9_]+) :/gm)].map(m=>m[1]))===JSON.stringify(["one","two","three","forcedOne","forcedTwo","forcedThree","unforced","forced22","forced23","forced24","empty53"]),find("ProviderCertificate").full_pin);
  check("provider-not-instantiated",!/^instance\b/m.test(source.text)&&!/\b(?:let|def)\s+\S+\s*:\s*ProviderCertificate\b/.test(source.text),null);
  check("same-stop-rows",["thirdDepth s-2","thirdDepth s-1","thirdDepth s"].every(x=>own("ShorterStopsExcluded").body.includes("(rows.getD (b+s) []).take ("+x+")")),own("ShorterStopsExcluded").full_pin);
  check("stop-subsets-three",["one","two","three"].every(x=>own("ShorterStopSubsets").body.includes("q∈forestMembers (C."+x+" s)")),own("ShorterStopSubsets").full_pin);
  check("provider-three-cover-branches",own("caps_shorter_stops_excluded_of_provider").body.includes("Or.inl (subsets.one")&&own("caps_shorter_stops_excluded_of_provider").body.includes("Or.inr (Or.inl (subsets.two")&&own("caps_shorter_stops_excluded_of_provider").body.includes("Or.inr (Or.inr (subsets.three"),null);
  const early=own("caps_free65_early_forward");
  check("early-range",early.type.includes("(hs25 : 25≤s)")&&early.type.includes("(hs52 : s≤52)"),early.type_pin);
  check("true-gate-with-actual-supplier",early.body.includes("(fun _ _ => true) (oneGuard (s+1)) hsrc rfl target_guard (steps s hs25 hs52)"),null);
  check("three-actual-target-exits",early.body.includes("stops.one (s+1)")&&early.body.includes("stops.two (s+1)")&&early.body.includes("stops.three (s+1)")&&early.body.includes("List.mem_append.mp hThree"),null);
  check("same-depth-rewrite",early.body.includes("rw [←depth_next] at target")&&early.body.includes("simpa only [depth_next] using actual_guard"),null);
  const schedule=[];
  for(let s=25;s<=53;s++) {
    const k=15-Math.floor((s-21)/4), advance=s%4===0?1:0;
    check("depth-bounds/"+s,7<=k&&k<=15,{s,k,one:k-2,two:k-1});
    if(s<=52)check("depth-successor/"+s,15-Math.floor((s+1-21)/4)===k-advance,{s,k,advance});
    schedule.push({phase:s,one:k-2,two:k-1,three:k});
  }
  check("endpoint-depth25",schedule[0].three===14,null);
  check("endpoint-depth53",schedule.at(-1).three===7,null);
  const late=find("caps_late_negative_forest_excluded");
  check("late-consumer-exact-call",own("caps_free65_late_excluded").body.includes("width rows hc b hb hw15 forests lateSteps empty65"),late.full_pin);
  const lateStages=[...late.body.matchAll(/caps_forest_forward_mem78 width rows hc b hb\s+(\d+) /g)].map(m=>+m[1]);
  check("twelve-late-actual-steps",JSON.stringify(lateStages)===JSON.stringify(Array.from({length:12},(_,i)=>53+i)),lateStages);
  check("live65-guard-explicit",find("terminalGuard").full.includes("if s=65 then decide (q ∈ Terminal65FourPrefixThrough79.live65) else true"),find("terminalGuard").full_pin);
  check("live65-actual-supplier",find("caps_terminal_guard").body.includes("caps_phase65_retained_four_prefix")&&find("caps_terminal_guard").type.includes("(hk65 : s=65 → k=4)"),find("caps_terminal_guard").full_pin);
  check("late-range-78",find("caps_forest_forward_mem78").type.includes("(hs : s≤78)")&&find("caps_window_partial_edge78").type.includes("78"),null);
  check("explicit-entry-only",own("caps_free65_reaches53").type.includes("(hsrc :")&&own("caps_free65_excluded").type.includes("(stops : ShorterStopsExcluded rows b)"),null);
  check("early-h27-h36-visible",api.own.filter(d=>d.kind==="theorem"&&d.name!=="caps_free65_late_excluded").every(d=>d.type.includes("(h27 :")&&d.type.includes("(h36 :")&&d.type.includes("(hw15 : 15≤width)")),null);
  const old=JSON.parse(JSON.stringify(input.priorApi));
  for(const op of input.inverse.operations) {let v=old; for(const k of op.path.slice(0,-1))v=v[k];check("metadata-before/"+op.path.join("."),JSON.stringify(v[op.path.at(-1)])===JSON.stringify(op.before),op.path);v[op.path.at(-1)]=op.after;}
  check("metadata-forward-whole",JSON.stringify(old)===JSON.stringify(api),input.currentApiPin);
  const back=JSON.parse(JSON.stringify(api));
  for(const op of input.inverse.operations.slice().reverse()){let v=back;for(const k of op.path.slice(0,-1))v=v[k];check("metadata-after/"+op.path.join("."),JSON.stringify(v[op.path.at(-1)])===JSON.stringify(op.after),op.path);v[op.path.at(-1)]=op.before;}
  check("metadata-backward-whole",JSON.stringify(back)===JSON.stringify(input.priorApi),input.priorApiPin);
  check("only-three-record-five-field-metadata-amendment",input.inverse.operations.length===15&&input.inverse.operations.every(op=>op.path[0]==="called"&&[32,33,34].includes(op.path[1])&&["type","separator","body","type_pin","body_pin"].includes(op.path[2])),null);
  const aggregate=byPin.get("17db0d2b0d1bb180ec98d8cfccf90936ff5e6dfe");
  const parser=input.parserEvidence;
  check("parser-exact-at-token",parser.initTactics.text.includes('syntax location := withPosition(ppGroup(" at" (locationWildcard <|> locationHyp)))'),parser.initTactics.pin);
  check("parser-decl-ident",parser.command.text.includes('def declId := leading_parser\n  ident >> optional'),parser.command.pin);
  check("parser-keyword-priority",parser.basic.text.includes("if isToken startPos stopPos tk then\n    mkTokenAndFixPos"),parser.basic.pin);
  check("parser-escaped-name-preserves-value",parser.basic.text.includes("let r := .str r (input.extract startPart stopPart)"),parser.basic.pin);
  const finding={id:"RESERVED_AT_IDENTIFIER",classification:"SOURCE_DERIVED_PARSE_BLOCKER_NOT_NATIVE_OBSERVED",aggregate_pin:aggregate.pin,actual_pin:source.pin,aggregate_occurrences:[...aggregate.text.matchAll(/\bat\b/g)].length,actual_term_occurrences:[...source.text.matchAll(/(?:[∈∉(])at(?=[\s(])/g)].length,tactic_locations_retained:["at target","at hThree"],proposed_repair:"Escape declaration and term identifier as «at»; keep kernel name and every other byte."};
  check("finding-exact-aggregate-three",finding.aggregate_occurrences===3,null);
  check("finding-exact-actual-eleven",finding.actual_term_occurrences===11,null);
  return {schema:"p196-free65-actual-independent-blocked-peer-comparison-v1",status:"BLOCKED_RESERVED_AT_SPELLING",source:input.source,api:input.currentApiPin,check_count:checks.length,failed_checks:checks.filter(c=>c.status!=="PASS"),checks,source_files:api.source_map.map(s=>({ ...s,whole_text_observed:true})),complete_own_declarations:api.own,complete_called_declarations:api.called,depth_schedule:schedule,metadata_correction:input.inverse,finding,scope:{native_invocations:0,query_invocations:0,finite_proof_evaluations:0,finite_instance_claimed:false,arbitrary_entry_claimed:false}};
}