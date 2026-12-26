function validate(input) {
 const files=input.files,checks=[];
 const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const pin=t=>({sha256:sha256(t),git_blob:gitBlobOfText(t,utf8),bytes:utf8(t).length});
 const norm=s=>s.replace(/\s+/g,"");
 const source=files["RootEightPhaseFortyThreeTwoLateZero.lean"];
 const dep=JSON.parse(files["dependency_bindings.json"]),info=inspectLeanSource(source);
 const registry=JSON.parse(files["registry.json"]),headers=JSON.parse(files["complete_headers.json"]);
 const definitions=JSON.parse(files["complete_definitions.json"]),apis=JSON.parse(files["api_contracts.json"]);
 const core=JSON.parse(files["authority/core605.json"]),cm=new Map(core.pairs.map(x=>[x.module,x]));
 const suppliers=new Map(dep.support_sources.map(x=>[x.module,x]));
 check("exact fixed source SHA",pin(source).sha256==="a0aa7e60699b8c0d720b932cc6e9b2401593e293d1742853afed00cc27a30bbc");
 check("exact fixed source Git",pin(source).git_blob==="7d4ec72e301a1d236a5fa66dfc47fa35402d8224");
 check("exact fixed source bytes",pin(source).bytes===14127);
 check("declared source identity",["sha256","git_blob","bytes"].every(k=>pin(source)[k]===dep.source[k]));
 check("only declared direct import",JSON.stringify(info.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoZeroFollowing"]));
 check("all five complete headers",Object.keys(info.declarations).length===5&&JSON.stringify(info.declarations)===JSON.stringify(headers));
 check("three actual audit endpoints",info.audits.length===3&&JSON.stringify(registry.endpoints.map(x=>x.name))===JSON.stringify(info.audits));
 for(const e of registry.endpoints)check("registry full header "+e.name,e.header===info.declarations[e.name].header);
 check("source no proof placeholder",!/^\s*(?:axiom|opaque|unsafe)\s/m.test(source)&&!(/\b(?:sorry|admit)\b/.test(source)));
 check("resource options retained",source.includes("set_option maxRecDepth 10000")&&source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option Elab.async false"));
 check("no simplifier procedure as rewrite theorem",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.(?:reduceMod|reduceDiv|reduceAdd)/s.test(source));
 check("three complete own definitions",definitions.length===3);
 for(const d of definitions){check("complete definition "+d.short_name,declaration(source,d.short_name,"definition")===d.text);check("definition hash "+d.short_name,sha256(d.text)===d.sha256);}
 check("24 full supplier sources",dep.support_sources.length===24);
 let accepted=0,pending=0;
 for(const s of dep.support_sources){
  const text=files[s.path];check("full source present "+s.module,typeof text==="string");if(typeof text!=="string")continue;
  const p=pin(text),si=inspectLeanSource(text);
  check("supplier full pin "+s.module,["sha256","git_blob","bytes"].every(k=>p[k]===s[k]));
  check("supplier import order "+s.module,JSON.stringify(si.imports)===JSON.stringify(s.imports));
  const t=cm.get(s.module);
  if(t){accepted++;check("accepted source/object/import tuple "+s.module,s.accepted605_tuple!==null&&t.source_sha256===p.sha256&&t.object_sha256===s.accepted605_tuple.object_sha256&&t.source_sha256===s.accepted605_tuple.source_sha256&&JSON.stringify(t.imports)===JSON.stringify(s.accepted605_tuple.imports)&&JSON.stringify(t.imports)===JSON.stringify(si.imports));}
  else{pending++;check("pending label "+s.module,s.accepted605_tuple===null&&s.status==="SOURCE_ONLY_NATIVE_PENDING");}
 }
 check("fifteen accepted tuples and nine pending",accepted===15&&pending===9);
 check("core exact count",core.accepted_count===605&&core.pairs.length===605);
 check("core full pins",["sha256","git_blob"].every(k=>pin(files["authority/core605.json"])[k]===dep.historical_tuple_authority[k]));
 check("current607 distinction explicit",dep.source_context.reported_accepted_count===607&&dep.source_context.reported_core_sha256==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&dep.source_context.authority.includes("no607 reconstruction"));
 check("36 full project APIs",apis.length===36);
 for(const a of apis){
  const s=suppliers.get(a.module),text=files[s.path];
  check("full API text "+a.module+"."+a.name,declaration(text,a.name,a.kind==="theorem"?"header":"definition")===a.text);
  check("API source and text hash "+a.module+"."+a.name,s.sha256===a.source_sha256&&s.git_blob===a.source_git_blob&&sha256(a.text)===a.text_sha256);
 }
 for(const row of dep.adopted_full_reviews){const p=pin(files[row.path]);check("complete adopted review pin "+row.path,["sha256","git_blob","bytes"].every(k=>p[k]===row[k]));}
 check("twelve complete adopted reviews",dep.adopted_full_reviews.length===12);
 const receipt=JSON.parse(files["accepted604/receipt.json"]),result=JSON.parse(files["accepted604/original_result.json"]),raw=suppliers.get("P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixLaterHeads");
 check("original604 source/object pair",receipt.source_sha256===raw.sha256&&receipt.olean_sha256===raw.accepted605_tuple.object_sha256&&result.source_sha256===raw.sha256&&result.object_sha256===receipt.olean_sha256);
 check("original604 successful complete receipt",receipt.passed===true&&receipt.source_unchanged===true&&receipt.axiom_audit_passed===true&&receipt.steps.length===2&&receipt.steps.every(x=>x.exit_code===0));
 check("original604 receipt authority",sha256(files["accepted604/receipt.json"])===result.receipt_sha256&&sha256(files["accepted604/receipt.json"])===dep.accepted_raw_604.receipt_sha256);
 check("original604 four allowed audits",Object.keys(receipt.axioms).length===4&&Object.values(receipt.axioms).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 check("no separate imported audit inference",result.separate_imported_audit_claimed===false&&result.p196_decided===false);
 function fields(text){const body=text.slice(text.indexOf(":=")+2);let depth=0,start=0,out=[];for(let i=0;i<body.length;i++){if("([{".includes(body[i]))depth++;else if(")]}".includes(body[i]))depth--;else if(body[i]==="∧"&&depth===0){out.push(body.slice(start,i).trim());start=i+1;}}out.push(body.slice(start).trim());return out;}
 const ownDefs=Object.fromEntries(definitions.map(x=>[x.short_name,x.text]));
 const traceFields=fields(ownDefs.TwoLateZeroTrace),rawFields=fields(ownDefs.SevenFiveSixPorts),physicalFields=fields(ownDefs.TwoLateZeroPorts);
 check("literal two-parent prefix retained",traceFields.length===3&&norm(traceFields[0])==="TwoUniformFilteredTraceQ"&&norm(traceFields[1])==="TwoZeroFollowingTraceQ"&&norm(traceFields[2])==="TwoLateZeroPortsQ");
 check("eight raw actual fields",rawFields.length===8);
 check("fourteen physical actual fields",physicalFields.length===14);
 check("Q48 second13 and actual tail reverse0 one",physicalFields.some(x=>norm(x)==="(Q48).tail.headD0=13")&&physicalFields.some(x=>norm(x)==="exitCarry(Q48).tail.reverse0=1"));
 check("Q49 second9 and actual double-tail reverse0 zero",physicalFields.some(x=>norm(x)==="(Q49).tail.headD0=9")&&physicalFields.some(x=>norm(x)==="exitCarry(Q49).tail.tail.reverse0=0"));
 check("early C9/N9/L0 fields retained",physicalFields.some(x=>norm(x)==="(Q43).tail.tail.headD0=0")&&physicalFields.some(x=>norm(x)==="(Q41).tail.tail.headD0=9")&&physicalFields.some(x=>norm(x)==="(Q42).tail.tail.headD0=9"));
 const rawHeader=info.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeTwoLateZero.phase46_phase48_seven_five_six_ports"].header;
 check("both complete raw records returned",norm(rawHeader).includes(":SixPhase46SourcesWVA10∧SixPhase48SourcesA.tailDE10∧SevenFiveSixPortsWADE:="));
 check("literal complete terminal4 equation",norm(source).includes("havehres:sixPhase48ResidualY5=H++[4]"));
 check("actual Y/H two-cell bounds",source.includes("have hYtwo : 2≤Y.length")&&source.includes("have hbad : 2≤(0:Nat) := hYtwo")&&source.includes("have hbad : 2≤(0:Nat) := hHtwo"));
 check("all five heads split from actual words",["∃ w P, W=w::P","∃ n O, N=n::O","∃ z R, Z=z::R","∃ y S, Y=y::S","∃ t T, H=t::T"].every(x=>source.includes(x)));
 for(const [name,expr]of[["q","exitCarry P.reverse 1"],["u","exitCarry O.reverse 1"],["r","exitCarry R.reverse 1"],["s","exitCarry S.reverse 0"],["v","exitCarry T.reverse 0"]])check("actual scalar binding "+name,source.includes("let "+name+" := "+expr));
 check("phase48 actual reverse inlet0",source.includes("have hYr : exitCarry (y::S).reverse 0=(y+s)/10")&&source.includes("have ht : t=y%10+5+(y+s)/10"));
 check("staged scalar rewrite order",source.includes("rw [hyq,hyexact] at hcell"));
 check("physical raw lemma consumes same Q",norm(source).includes("WV(Q47)(Q48)(Q49)hWhWnehWheadsh46h48hArhEr"));
 check("full parent witness saved",source.includes("have h46keep := h46")&&source.includes("have h48keep := h48")&&source.includes("exact ⟨hprior,hzero,"));
 check("terminal2 full producer retained",norm(source).includes("SecondNineContinuationTraceQ∧TwoLateZeroTraceQ")&&source.includes("exact ⟨ht,returning_phase43_two_late_zero"));
 check("no physical K6 branch theorem applied",!source.includes("returning_phase43_six_later_heads")&&!source.includes("returning_phase43_six_following_sources"));
 const reach=JSON.parse(files["reachability.json"]),seen=new Set(),stdlib=new Set(),missing=new Set(),map=new Map(core.pairs.map(x=>[x.module,{imports:x.imports,status:"accepted"}]));
 for(const s of dep.support_sources)if(!s.accepted605_tuple)map.set(s.module,{imports:s.imports,status:"pending"});
 function visit(m){if(seen.has(m))return;const e=map.get(m);if(!e){if(m.startsWith("P196."))missing.add(m);else stdlib.add(m);return;}seen.add(m);e.imports.forEach(visit);}
 visit(info.imports[0]);
 check("complete project reachability",missing.size===0&&reach.missing_project_imports.length===0);
 check("274 exact historical accepted reachable",reach.accepted.length===274&&reach.accepted.every(x=>seen.has(x)&&map.get(x).status==="accepted"));
 check("all nine pending reachable",reach.pending.length===9&&reach.pending.every(x=>seen.has(x)&&map.get(x).status==="pending"));
 check("runtime imports explicit",JSON.stringify([...stdlib].sort())===JSON.stringify(reach.runtime_imports));
 const control=JSON.parse(files["history/c10_local_control.json"]);
 check("local control remains separate",control.status==="INCOMPLETE_SOURCE_ONLY_NEVER_EXECUTED"&&control.limitation.includes("not a complete physical cycle")&&JSON.stringify(control.local_control.P)==="[0,15]"&&JSON.stringify(control.local_control.W)==="[6,6,12]");
 check("incomplete phase42 source preserved",control.source_part===files["history/c10_phase42_incomplete_source.txt"]);
 const coordination=JSON.parse(files["coordination.json"]);
 check("all execution prohibitions zero",["compiler_calls","checker_calls","object_reads","archive_reads","accepted_replays","scalar_enumeration_calls","acceptance_assessments","ref_mutations"].every(x=>coordination[x]===0));
 check("proper author execution context",input.execution.context==="CLOUD_V8_TEXT_HASH_DATA_ONLY"&&input.execution.proof_execution===false);
 check("pending status preserved",dep.own_native_status==="PENDING_ROOT_ONLY"&&dep.all_pending_sources_remain_pending===true);
 for(const row of input.file_bindings){const p=pin(files[row.path]);check("validation input exact "+row.path,["sha256","git_blob","bytes"].every(k=>p[k]===row[k]));}
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-source-author-text-data-validation/v1",status:failed.length?"FAIL":"PASS_TEXT_DATA_ONLY",checks:checks.length,passed:checks.length-failed.length,failed,results:checks,source:dep.source,execution:input.execution,proof_status:"NOT_EXECUTED",scalar_enumeration_calls:0};
}
