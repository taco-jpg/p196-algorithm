function reviewShorterConsumer(input,H){
 const checks=[];function check(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
 function pinOK(text,p){const q=H.pin(text);return ["git_blob","bytes","sha256"].every(k=>p[k]===undefined||p[k]===q[k]);}
 const files=new Map(input.files.map(d=>[d.path,d])),byPin=new Map([...input.files,...input.support].map(d=>[d.pin.git_blob,d]));
 const api=input.api.value,src=input.source.text,own=new Map(api.own.map(r=>[r.name,r]));
 function call(name){const xs=api.called.filter(r=>r.qualified_name===name);if(xs.length!==1)throw Error(name);return xs[0];}
 for(const r of input.index.value.files)check("whole author file "+r.path,files.has(r.path)&&pinOK(files.get(r.path).text,r));
 for(const r of api.source_map)check("source map "+r.path,files.has(r.path)&&pinOK(files.get(r.path).text,r));
 for(const role of ["own","called"])for(const r of api[role]){
  const d=byPin.get(r.source.git_blob),p=role+" "+r.qualified_name;check(p+" source",!!d&&pinOK(d.text,r.source));
  check(p+" path",files.get(r.source_file)?.pin.git_blob===r.source.git_blob);
  const at=d.text.indexOf(r.full);check(p+" complete",at>=0&&d.text.indexOf(r.full,at+1)<0);
  check(p+" interval",H.utf8(d.text.slice(0,at)).length===r.start_byte&&H.utf8(d.text.slice(0,at+r.full.length)).length===r.end_byte);
  check(p+" reconstruction",r.type+r.separator+r.body===r.full);
  check(p+" declaration pins",pinOK(r.full,r.full_pin)&&pinOK(r.type,r.type_pin)&&pinOK(r.body,r.body_pin));
  const ns=d.text.match(/^namespace (\S+)$/m)?.[1];check(p+" namespace",r.namespace===ns&&r.qualified_name===ns+"."+r.name);
  check(p+" module",r.module==="P196.W20ScalarT240."+r.source_file.split("/").at(-1).replace(/\.lean\.txt$/,""));
 }
 const decls=[...src.matchAll(/^(?:def|theorem|structure) (\w+)/gm)].map(m=>m[1]),prints=[...src.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 check("nine exact own declarations",decls.length===9&&JSON.stringify(decls)===JSON.stringify(api.own.map(r=>r.name)));
 check("sixteen called APIs",api.called.length===16);
 check("seven exact prints",prints.length===7&&JSON.stringify(prints)===JSON.stringify(api.own.filter(r=>r.kind==="theorem").map(r=>r.name)));
 check("no holes or source axioms",!/\b(?:sorry|admit|native_decide)\b|^axiom /m.test(src));
 check("explicit highCarry namespace",src.includes("open ExceptionalPrefix JointChargeSupport PrefixTreeForest ActualThreeForestSequence"));
 check("depth source",own.get("thirdDepth").body.trim()==="15-(s-21)/4");
 check("advance source",call("W20ScalarT240.advance").body.trim()==="if t % 4 = 0 then 1 else 0");
 const depth=s=>15-Math.floor((s-21)/4),phaseRows=[];
 for(let s=22;s<=53;s++){check("depth bound "+s,depth(s)>=7&&depth(s)<=15);if(s<53)check("depth recurrence "+s,depth(s+1)===depth(s)-(s%4===0?1:0));phaseRows.push({phase:s,one:depth(s)-2,two:depth(s)-1,three:depth(s)});}
 const cover=call("W20ScalarT240.ActualThreeForestSequence.Cover");
 for(const d of ["(k-2)","(k-1)","k"])check("same-row cover "+d,cover.body.includes("(rows.getD (b+s) []).take "+d));
 const cert=own.get("ProviderCertificate"),fields=[...cert.body.matchAll(/^  (\w+) : /gm)].map(m=>m[1]);
 check("eleven complete certificate fields",JSON.stringify(fields)===JSON.stringify(["one","two","three","forcedOne","forcedTwo","forcedThree","unforced","forced22","forced23","forced24","empty53"]));
 check("complete unforced range",cert.body.includes("unforced : ∀ s : Nat, 22≤s → s≤52 →"));
 check("complete unforced destinations",cert.body.includes("StepClaim s (one s) (two s) (three s)\n      (one (s+1)) (two (s+1)) (three (s+1)) (oneGuard (s+1))"));
 check("three full-code forced obligations",[...cert.body.matchAll(/forced(?:22|23|24) : ∀ code : Fin 8,/g)].length===3);
 for(const [s,bit]of [[22,"(code.val%2)"],[23,"((code.val/2)%2)"],[24,"((code.val/4)%2)"]])check("certificate required bit "+s,cert.body.includes("ForcedStepClaim "+s+" "+bit));
 check("forced suffix23",cert.body.includes("(forcedOne 23 (code.val/2)) (forcedTwo 23 (code.val/2))"));
 check("forced suffix24",cert.body.includes("(forcedOne 24 (code.val/4)) (forcedTwo 24 (code.val/4))"));
 check("forced24 joins unforced25",cert.body.includes("(one 25) (two 25) (three 25)"));
 check("all three empty53 hypotheses",cert.body.includes("empty53 : forestMembers (one 53)=[] ∧\n    forestMembers (two 53)=[] ∧ forestMembers (three 53)=[]"));
 check("no certificate instance",!/\b(?:def|instance)\b[^\n]*:\s*ProviderCertificate\s*:=/.test(src)&&!cert.body.includes(":="));

 check("shorter guard alias",call("W20ScalarT240.Terminal22Selected16ShorterProviders.oneGuard").body.trim()==="Terminal22Preimage171Earlier.oneGuard");
 check("earlier guard alias",call("W20ScalarT240.Terminal22Preimage171Earlier.oneGuard").body.trim()==="Terminal22TenOneEightEighteenNextColumn.extendedGuard s q");
 const guards=call("W20ScalarT240.PersistentColumnActualGuards.caps_persistent_one_column_guards");
 const guardRows=[...guards.type.matchAll(/extendedGuard (\d+) \(\(rows\.getD \(b\+(\d+)\) \[\]\)\.take (\d+)\)=true/g)].map(m=>({phase:+m[1],row_phase:+m[2],depth:+m[3]}));
 check("31 guard conclusions",guardRows.length===31);
 for(const r of guardRows){check("same guard row "+r.phase,r.phase===r.row_phase&&r.phase>=23&&r.phase<=53);check("correct shortest depth "+r.phase,r.depth===depth(r.phase)-2);check("exact guard slot "+r.phase,own.get("caps_shorter_guards").body.includes("  · exact g"+r.phase+"\n"));}
 const common=["(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)","(b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)"];
 for(const name of ["caps_unforced_provider_excluded","caps_forced24_provider_excluded","caps_forced23_provider_excluded","caps_forced22_provider_excluded"]){
  const r=own.get(name);check("certificate argument "+name,r.type.includes("(C : ProviderCertificate)"));
  common.forEach((p,i)=>check("exact actual premise "+name+"/"+i,r.type.includes(p)));
  check("same-row hstart "+name,r.type.includes("(hstart : Cover rows b"));
  check("conditional False "+name,/\sFalse\s*$/.test(r.type));
  check("no saved witness premise "+name,!/\b(?:memo|saved|witness|preimage)\b/.test(r.type));
 }
 const u=own.get("caps_unforced_provider_excluded");
 check("unforced phase bounds",u.type.includes("(s : Nat) (hlo : 22≤s) (hhi : s≤53)"));
 check("unforced depth",u.type.includes("(hstart : Cover rows b s (thirdDepth s)"));
 check("exact sequence horizon",u.body.includes("caps_sequence width rows hc b hb s (53-s)"));
 check("same row depth sequence",u.body.includes("(fun j => thirdDepth (s+j))"));
 for(const layer of ["one","two","three"])check("sequence forest "+layer,u.body.includes("(fun j => C."+layer+" (s+j))"));
 check("all finite steps supplied",u.body.includes("using C.unforced (s+j)"));
 check("all actual guards supplied",u.body.includes("exact guards (s+(j+1))"));
 check("explicit final phase",u.body.includes("have endpoint : s+(53-s)=53 := by omega"));
 check("all empty forests consumed",["C.empty53.1","C.empty53.2.1","C.empty53.2.2"].every(x=>u.body.includes("rw ["+x+"]"))&&["hOne","hTwo","hThree"].every(x=>u.body.includes("cases "+x)));
 const packed="(hcode : code.val=\n      highCarry (b+22) (rows.getD (b+22) []) 12+\n        2*highCarry (b+23) (rows.getD (b+23) []) 12+\n        4*highCarry (b+24) (rows.getD (b+24) []) 12)";
 check("same packed supplier",call("W20ScalarT240.Selected220CarryGateSchedule.caps_packed_future_gates").type.includes(packed));
 for(const [s,bit,proj,next]of [[22,"(code.val%2)","gates.1",23],[23,"((code.val/2)%2)","gates.2.1",24],[24,"((code.val/4)%2)","gates.2.2",25]]){
  const r=own.get("caps_forced"+s+"_provider_excluded");
  check("same packed equation "+s,r.type.includes(packed));
  check("Fin8 code "+s,r.type.includes("(code : Fin 8)"));
  check("depth15 hstart "+s,r.type.includes("(hstart : Cover rows b "+s+" 15"));
  check("exact actual step "+s,r.body.includes("caps_forced_step width rows hc b hb hw15 "+s+" (by decide)"));
  check("source bit "+s,r.body.includes(bit));
  check("same actual gate supplier "+s,r.body.includes("caps_packed_future_gates width rows hc b hb hw15 code hcode"));
  check("matching gate guard certificate "+s,r.body.includes("hstart "+proj+" guard"+next+" (C.forced"+s+" code)"));
  check("guard target "+s,r.body.includes("\n    "+next+" (by decide) (by decide)"));
 }
 const gates=call("W20ScalarT240.Selected220CarryGateSchedule.ActualGates");
 for(const [name,k]of [["gateOne",13],["gateTwo",14],["gateThree",15]])check("distinct actual inward bit "+k,gates.body.includes(name+" required (Q.take "+k+") (highCarry (b+s) Q "+k+")"));
 const sc=call("W20ScalarT240.ActualThreeForestSequence.StepClaim"),fc=call("W20ScalarT240.Terminal22Selected16ForcedTransport.ForcedStepClaim");
 for(const [name,snippet]of [["one","forestStepClaim s (forestMembers one) nextOne guardOne"],["two","projectedForestStepClaim s (forestMembers two) nextOne nextTwo guardOne"],["three","guardedTripleForestStepClaim s (forestMembers three)"]])check("full unforced "+name,sc.body.includes(snippet));
 check("full unforced targets and guard",sc.body.includes("nextOne nextTwo nextThree (fun _ _ => true) guardOne"));
 check("full forced one",fc.body.includes("forcedOneStepClaim s required (forestMembers one) nextOne"));
 check("full forced two",fc.body.includes("forcedTwoStepClaim s required (forestMembers two) nextOne nextTwo"));
 check("full forced three",fc.body.includes("guardedTripleForestStepClaim s (forestMembers three) nextOne nextTwo nextThree")&&fc.body.includes("(gateThree required) (oneGuard (s+1))"));

 const supplemental=[];
 function extra(sha,name){
  const d=byPin.get(sha);if(!d)throw Error("extra source "+name);
  const m=new RegExp("^def "+name+"\\s","m").exec(d.text);if(!m)throw Error("extra declaration "+name);
  const start=m.index,next=d.text.indexOf("\n\n",start),end=next<0?d.text.length:next+1,full=d.text.slice(start,end);
  const ns=d.text.match(/^namespace (\S+)$/m)?.[1];
  const r={name,qualified_name:ns+"."+name,source:d.pin,source_file:d.path,start_byte:H.utf8(d.text.slice(0,start)).length,end_byte:H.utf8(d.text.slice(0,end)).length,full,pin:H.pin(full)};supplemental.push(r);return r;
 }
 const predicates=[extra("2ec31051e51a7ab287a3d417fe5e7216b0aa1b38","forestStepClaim"),extra("f74b44efb872e3c229d945c9edf6af456bc7d5b4","projectedForestStepClaim"),extra("fd61c382a81f78e343d72d8904cb375bd44f09b1","guardedTripleForestStepClaim"),extra("6e080a03c6cb910f8e94a9e4838f5d491da7e4f2","forcedOneStepClaim"),extra("6e080a03c6cb910f8e94a9e4838f5d491da7e4f2","forcedTwoStepClaim")];
 for(const r of predicates){
  check("both inlet bits "+r.name,/∀ (?:c|eta) : Fin 2,/.test(r.full));
  check("all source rows "+r.name,r.full.includes("srcs.all"));
  check("full edge premise "+r.name,r.full.includes("partialEdgeB s q ((partialRaw s q"));
  check("destination guard "+r.name,/\b(?:guard|guardOne|oneGuard)\b/.test(r.full));
  check("explicit destination membership "+r.name,r.full.includes("forestContains"));
 }
 extra("6e080a03c6cb910f8e94a9e4838f5d491da7e4f2","gateOne");extra("6e080a03c6cb910f8e94a9e4838f5d491da7e4f2","gateTwo");extra("2fb48970a4124e22de1335f00f9163d611a424bb","gateThree");
 const old=files.get("history/INITIAL_PREPARATION.lean.txt").text;let repaired=old;const edits=[];
 for(const name of ["hOne","hTwo","hThree"]){const before="exact List.not_mem_nil "+name,after="cases "+name;check("unique preparation edit "+name,repaired.split(before).length===2);repaired=repaired.replace(before,after);edits.push({before,after});}
 check("whole author preparation inverse",repaired===src);
 for(const r of api.own)check("public type preserved "+r.name,old.includes(r.type+r.separator));
 check("no instance or native claim",input.handoff.value.finite_instance_asserted===false&&input.handoff.value.native_invocations===0);
 return {schema:"p196-shorter-provider-consumer-independent-comparison-v1",status:"PASS_SOURCE_MATH_API_CONDITIONAL_CERTIFICATE_INSTANCE_PENDING",source:input.source.pin,author_api:input.api.pin,author_index:input.index.pin,checks,check_count:checks.length,failed_checks:checks.filter(x=>!x.pass).length,complete_own:api.own,complete_called:api.called,full_transitive_predicate_supplement:supplemental,phase_depths:phaseRows,actual_guard_depths:guardRows,certificate_fields:fields,whole_author_proof_preparation_edits:edits,mathematical_scope:{complete_certificate_required:true,actual_caps_required:true,width_at_least15:true,actual_phase27_prefix_required:true,actual_phase36_fifth13_required:true,same_packed_actual_code_required_for_forced:true,same_row_cover_required:true,concrete_instance_constructed:false,request_membership_bindings_supplied:false,original4238_extraction_reviewed:false},qualifications:{native_or_Lean_calls:0,finite_kernel_evaluations:0,transition_or_classifier_evaluations:0,graph_or_extraction_replays:0,host_probes:0,subject_source_changes:0}};
}
