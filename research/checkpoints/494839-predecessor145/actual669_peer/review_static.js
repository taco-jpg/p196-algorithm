function reviewOneRootActual(input,H){
"use strict";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),checks=[];
function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("Actual source check failed: "+id);}
const text=input.source.text,api=input.api.value,graph=input.graph.value,assembly=input.assembly.value,identity=input.identity.value,finite=input.finiteIndex.value;
ck("exact-current-source",eq(H.pin(text),input.source.pin));
ck("all-three-identity-records",identity.records.length===3&&eq(identity.source,input.source.pin));
const marks=[...text.matchAll(/^(private )?theorem (\w+)\b/gm)],subject=[];
for(let i=0;i<marks.length;i++){
 const m=marks[i],full=text.slice(m.index,marks[i+1]?.index??text.length).split(/\n#print axioms |\nend /)[0].trimEnd(),cut=full.indexOf(":= by"),type=full.slice(0,cut).trimEnd(),body=full.slice(cut+2).trim();
 ck("subject-proof-boundary:"+m[2],cut>=0);
 const expected=identity.records.find(r=>r.name===m[2]);
 ck("full-subject-identity:"+m[2],!!expected&&full===expected.full&&type===expected.type&&body===expected.body&&eq(H.pin(full),expected.full_pin)&&eq(H.pin(type),expected.type_pin)&&eq(H.pin(body),expected.body_pin));
 subject.push({...expected,private:!!m[1]});
}
ck("exact-declaration-count",subject.length===3&&subject.filter(d=>!d.private).length===2);
ck("explicit-joint-namespace",text.includes("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport\n"));
ck("no-invalid-tail-open",!/^open .*Tail\b/m.test(text));
ck("no-axioms-or-admissions",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(text.replace(/#print axioms[^\n]*/g,"")));
ck("no-historical-by_contra-spelling",!/\bby_contra\b/.test(text));
const prints=[...text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
ck("two-exact-prints",eq(prints,subject.filter(d=>!d.private).map(d=>d.name)));
ck("assembly-whole",assembly.sections.map(s=>s.text).join("")===text&&eq(assembly.source,input.source.pin));
for(const s of assembly.sections)ck("assembly-section:"+s.name,eq(H.pin(s.text),s.pin));
const old=input.prior.text;
function declarations(t){
 const ms=[...t.matchAll(/^(private )?theorem (\w+)\b/gm)];
 return ms.map((m,i)=>{const full=t.slice(m.index,ms[i+1]?.index??t.length).split(/\n#print axioms |\nend /)[0].trimEnd();return{name:m[2],full,type:full.slice(0,full.indexOf(":= by")).trimEnd()};});
}
function binderPrefix(type){
 const start=type.indexOf("\n");let depth=0,end=-1;
 for(let i=start;i<type.length;i++){const c=type[i];if(c==="(")depth++;else if(c===")")depth--;else if(c===":"&&depth===0){end=i;break;}}
 if(end<0)throw Error("binder boundary absent");return type.slice(start,end).trim();
}
const generic=subject.find(x=>x.name==="caps_phase22_ten_one_two_seven_bad_seed_impossible"),original=subject.find(x=>x.name==="caps_phase20_low_twelve_thirteen_ten_one_two_seven_excluded"),priorOriginal=declarations(old).find(x=>x.name==="caps_phase20_low_twelve_thirteen_five_quadruples_excluded");
const originalBinders=binderPrefix(original.type),priorBinders=binderPrefix(priorOriginal.type);
ck("all-original-fifteen-binders",originalBinders===priorBinders);
ck("explicit-width12-and-fifth13",originalBinders.includes("(hw12 : 12≤width)")&&originalBinders.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"));
ck("no-public27-extra-premise",!originalBinders.includes("(h27")&&!originalBinders.includes("take 7"));
ck("same-actual-quadruple-conclusion",original.type.includes("((rows.getD (b+21) []).getD 9 0,\n      highCarry (b+21) (rows.getD (b+21) []) 10,\n      (rows.getD (b+22) []).getD 10 0,\n      (rows.getD (b+22) []).getD 11 0)∉badParameters"));
ck("generic-exact-cap-inputs",generic.type.includes("(h22 : (rows.getD (b+22) []).take 12∈badSeeds)")&&generic.type.includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])")&&generic.type.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13) : False"));
ck("base-period-no-row-periodicity",subject[0].body==="by\n  rcases hb with rfl | rfl | rfl <;> omega"&&!text.includes("rows_period"));
ck("actual-row-abbreviation",generic.body.includes("let Q (s : Nat) := rows.getD (b+s) []"));
ck("length-crop-full-bound",generic.body.includes('(caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length')&&generic.body.includes('(retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj'));
ck("unconditional-terminal-profile",generic.body.includes("have terminal := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb"));
const depths={22:12,23:12,24:12,25:11,26:11,27:11,28:11,29:10,30:10,31:10,32:10,33:9,34:9,35:9,36:9,37:8,38:8,39:8,40:8,41:7,42:7,43:7,44:7,45:6,46:6,47:6,48:6,49:5,50:5,51:5,52:5,53:4};
ck("all-depths-exact",eq(assembly.depths,depths));
const guards=[];
for(let s=23;s<=53;s++){
 const k=depths[s],start=text.indexOf("  have head"+s+" :"),end=text.indexOf(s===53?"  have reach22 :":"  have head"+(s+1)+" :",start),block=text.slice(start,end);
 ck("guard-block-exists:"+s,start>=0&&end>start);
 ck("actual-head-row-depth:"+s,block.includes("headDigit ((Q "+s+").take "+k+")∈headDomain "+s)&&block.includes("actualHead "+s+" "+k+" (by decide) (by decide) hw"+k));
 ck("offset-only-domain-equality:"+s,block.includes("(by rcases hb with rfl | rfl | rfl <;> decide)"));
 const guardAt=block.indexOf("  have guard"+s+" :"),oldEnd=s>=45?block.indexOf("  have terminal"+s+" :"):guardAt,oldPart=block.slice(0,oldEnd);
 if(s<=45){
  const oi=old.indexOf("  have head"+s+" :"),oe=old.indexOf(s===45?"  have reach22 :":"  have head"+(s+1)+" :",oi);
  const retained=old.slice(oi,oe).replaceAll("targetGuard","Terminal22N12OneCoefficientRestriction.restrictionGuard").replaceAll("guard"+s,"oldGuard"+s);
  ck("whole-retained-old-guard:"+s,oldPart===retained);
 }else{
  const expected="have oldGuard"+s+" : Terminal22N12OneCoefficientRestriction.restrictionGuard "+s+" ((Q "+s+").take "+k+")=true := by change (((decide (headDigit ((Q "+s+").take "+k+")∈headDomain "+s+") && true) && true) && true)=true simpa only [Bool.and_true,decide_eq_true_eq] using head"+s;
  ck("late-head-only-old-guard:"+s,norm(oldPart).endsWith(norm(expected)));
 }
 let expected;
 const q="((Q "+s+").take "+k+")",base="Terminal22N12OneCoefficientRestriction.restrictionGuard "+s+" "+q;
 if(s<45)expected="have guard"+s+" : targetGuard "+s+" "+q+"=true := by change (("+base+" && true) && true)=true simpa only [Bool.and_true] using oldGuard"+s;
 else if(s<53)expected="have guard"+s+" : targetGuard "+s+" "+q+"=true := by change (("+base+" && decide ("+q+".take (profileWidth "+s+")∈Terminal53.terminalDomain "+s+")) && true)=true simpa only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] using And.intro oldGuard"+s+" terminal"+s;
 else expected="have guard53 : targetGuard 53 "+q+"=true := by change (("+base+" && decide ("+q+".take (profileWidth 53)∈Terminal53.terminalDomain 53)) && decide (("+q+".getD 1 0,"+q+".getD 2 0)∈Terminal53CarryDomain.pairDomain))=true simpa only [Bool.and_eq_true,decide_eq_true_eq] using And.intro (And.intro oldGuard53 terminal53) pair53";
 ck("complete-new-guard-proof:"+s,norm(block.slice(guardAt))===norm(expected));
 if(s>=45)ck("unconditional-profile-crop:"+s,block.includes("have terminal"+s+" : "+q+".take (profileWidth "+s+")∈Terminal53.terminalDomain "+s+" := by\n    simpa only [List.take_take] using terminal "+s+" (by decide) (by decide)"));
 guards.push({phase:s,depth:k,full:block,pin:H.pin(block)});
}
ck("phase27-crop-same-row",text.includes("have fixed : ((Q 27).take 11).take 7=[14,13,6,4,6,5,2]")&&text.includes("simpa only [List.take_take] using h27"));
ck("phase36-crop-same-row",text.includes("(crop 36 9 4 (by decide) hw9 (by decide)).trans h36"));
ck("phase45-global-exclusion-derived",text.includes("Terminal45GlobalDomain.caps_phase45_global_domain width rows hc b hb")&&text.includes("(Terminal45GlobalDomain.mem_globalDomain45_iff _).mp global"));
ck("phase53-original-pair",text.includes("crop 53 4 1 (by decide) hw4 (by decide)")&&text.includes("crop 53 4 2 (by decide) hw4 (by decide)")&&text.includes("exact Terminal53CarryDomain.caps_phase53_pair_domain width rows hc b hb"));
ck("no-A-only-premise",!/\(h(?:49|53)\s*:/.test(originalBinders)&&!text.includes("Terminal45TwelveFourteenCut")&&!text.includes("phase53_third_ne_six"));
const steps=[22,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51],transports=[];
ck("sixteen-step-schedule",eq(assembly.steps,steps));
const initStart=text.indexOf("  have reach22 :"),initEnd=text.indexOf("  have reach23 :",initStart),initial=text.slice(initStart,initEnd);
ck("both-initial-carry-classes",norm(initial)===norm("have reach22 : (Q 22).take 12∈selectRows (highCarry (b+22) (Q 22) 12) pAt22_0 pAt22_1 := by simpa only [selectRows,pAt22_0,pAt22_1,ite_self] using h22"));
for(let i=0;i<steps.length;i++){
 const s=steps[i],t=s===22?23:s+2,k=depths[s],j=depths[t],start=text.indexOf("  have reach"+t+" :"),next=i+1<steps.length?(steps[i+1]===22?23:steps[i+1]+2):null,end=next===null?text.indexOf("  simpa only [selectRows,pAt53_0",start):text.indexOf("  have reach"+next+" :",start),block=text.slice(start,end);
 let expected="have reach"+t+" : (Q "+t+").take "+j+"∈selectRows (highCarry (b+"+t+") (Q "+t+") "+j+") pAt"+t+"_0 pAt"+t+"_1 := by ";
 if(s===22)expected+="have moved := caps_tagged_tree_forward_mem width rows hc b hb 22 (by decide) 12 (by decide) hw12 pAt22_0 pAt22_1 pTree23_0 pTree23_1 (targetGuard 23) reach22 guard23 step22 ";
 else expected+="have moved := caps_two_step_tagged_tree_forward_mem width rows hc b hb "+s+" (by decide) (by decide) "+k+" (by decide) hw"+k+" pAt"+s+"_0 pAt"+s+"_1 pTree"+t+"_0 pTree"+t+"_1 (targetGuard "+(s+1)+") (targetGuard "+t+") reach"+s+" guard"+(s+1)+" guard"+t+" step"+s+" ";
 expected+="rw [members_selectTree] at moved exact moved";
 ck("whole-actual-transport:"+s,norm(block)===norm(expected));
 ck("transport-scope:"+s,s===22||(s<=51&&s%2===1));
 const pub=input.closedFiniteDeclarations.find(d=>d.name==="step"+s);
 ck("finite-interface-binding:"+s,!!pub&&pub.type.includes("pAt"+s+"_0 pAt"+s+"_1 pTree"+t+"_0 pTree"+t+"_1")&&pub.type.includes("(targetGuard "+t+")"));
 transports.push({source_phase:s,target_phase:t,source_depth:k,target_depth:j,full:block,pin:H.pin(block),closed_finite_type:pub.type,closed_finite_type_pin:pub.type_pin});
}
ck("actual-empty-contradiction",text.includes("simpa only [selectRows,pAt53_0,pAt53_1,pTree53_0,pTree53_1,\n    members,ite_self,List.not_mem_nil] using reach53"));
ck("original-width-scaffold",original.body.includes("have hw11 : 11≤width := by omega")&&original.body.includes("caps_original22_eleven\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21"));
ck("actual-twelfth-extension",original.body.includes("caps_extend_actual_prefix\n    width rows hc b hb 22 (by decide) 11 hw12")&&original.body.includes("using ext12.2.2"));
ck("same-quad-seed-member",original.body.includes("have member : (Q 22).take 12∈badSeeds := by\n    rw [prefix12]\n    exact seed_mem V K x y bad"));
ck("derived-not-assumed-phase27",original.body.includes("(Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21).1"));
ck("exact-final-call",original.body.endsWith("exact caps_phase22_ten_one_two_seven_bad_seed_impossible\n    width rows hc b hb hw12 member prefix27 h36"));
const apiRecords=[];
for(const r of api.records){
 const local=input.sources[r.source.git_blob],closed=input.closedFiniteDeclarations.find(d=>d.module===r.module&&d.name===r.name);
 ck("API-origin:"+r.module+"."+r.name,!!local||!!closed);
 if(local){ck("API-source-hash:"+r.name,eq(H.pin(local.text),r.source));ck("API-full-substring:"+r.name,local.text.includes(r.full));}
 else ck("API-closed-finite-whole:"+r.name,closed.full===r.full&&eq(closed.full_pin,r.full_pin));
 ck("API-three-pins:"+r.name,eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&(r.body===null?(r.kind==="structure"&&r.body_pin===null&&r.full===r.type):eq(H.pin(r.body),r.body_pin)));
 let at=r.kind==="theorem"?r.full.indexOf(":= by"):r.full.indexOf(":=");
 if(r.body===null)ck("API-structure-complete:"+r.name,r.kind==="structure"&&r.full===r.type);
 else if(at>=0)ck("API-exact-signature-body:"+r.name,r.full.slice(0,at).trimEnd()===r.type&&r.full.slice(at+2).trim()===r.body.trim());
 else{const m=r.full.indexOf("\n  |");ck("API-equation-signature-body:"+r.name,m>=0&&r.full.slice(0,m).trimEnd()===r.type&&r.full.slice(m).trim()===r.body.trim());}
 apiRecords.push(r);
}
ck("57-complete-APIs",apiRecords.length===57);
const delta=input.labelDelta.value,oldAPI=input.oldAPI.text,newAPI=input.api.text;
ck("one-attribution-edit",oldAPI.split(delta.operation.exact_before).length===2&&oldAPI.replace(delta.operation.exact_before,delta.operation.exact_after)===newAPI&&newAPI.replace(delta.operation.exact_after,delta.operation.exact_before)===oldAPI);
ck("all-other-API-records-exact",eq(input.oldAPI.value.records.filter((_,i)=>i!==36),api.records.filter((_,i)=>i!==36)));
ck("canonical-profile-module",api.records[36].name==="profileWidth"&&api.records[36].module==="P196.W20ScalarT240.PrefixWindowCaps");
const macro=api.retained_macro,macroSource=input.sources[macro.source.git_blob],privateSource=input.sources[macro.exact_private_target_source.git_blob];
ck("macro-full-hash",!!macroSource&&eq(H.pin(macroSource.text),macro.source)&&macroSource.text.includes(macro.full)&&eq(H.pin(macro.full),macro.pin));
ck("macro-confined-private-zero",macro.full.includes("Lean.Name.num \`_private.P196.W20ScalarT240.Terminal20LowTenthUpper 0")&&macro.full.includes("unless (← Lean.getEnv).contains name do")&&macro.full.includes("return Lean.mkConst name"));
ck("private-crop-target-exact",!!privateSource&&eq(H.pin(privateSource.text),macro.exact_private_target_source)&&privateSource.text.includes("private theorem getD_take_before"));
const pool=new Map([...input.basis.value.foundation_bundle.selected,...input.basis.value.original_objects].map(r=>[r.module,r])),originalComparisons=[];
for(const r of graph.original_records){
 ck("unchanged-original-record:"+r.module,eq(pool.get(r.module),r.record));
 ck("unchanged-original-imports:"+r.module,eq(input.basis.value.imports[r.module],r.imports));
 originalComparisons.push({module:r.module,record:r.record,imports:r.imports});
}
const gm=new Map([...graph.original_records,...graph.source_records].map(r=>[r.module,r])),active=new Set(),done=new Set(),order=[];
function walk(m){if(graph.toolchain_imports.includes(m))return;ck("closure-node:"+m,gm.has(m));if(done.has(m))return;ck("acyclic:"+m,!active.has(m));active.add(m);for(const n of gm.get(m).imports)walk(n);active.delete(m);done.add(m);order.push(m);}
walk("P196.W20ScalarT240.Terminal22TenOneTwoSevenCut");
ck("complete188-closure",done.size===188&&gm.size===188);
const finiteRows=new Map(finite.files.map(r=>[r.module,r]));
for(const r of graph.source_records){
 const s=input.sources[r.source.git_blob],f=finiteRows.get(r.module);
 if(s)ck("full-source-imports:"+r.module,eq([...s.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),r.imports)&&eq(H.pin(s.text),r.source));
 else if(f)ck("closed-finite-source-imports:"+r.module,eq(f.imports,r.imports)&&f.git_blob===r.source.git_blob&&f.bytes===r.source.bytes&&f.sha256===r.source.sha256);
 else ck("retained-generic-source-reference:"+r.module,input.genericGraphSources.some(n=>n.module===r.module&&eq(n.source,r.source)&&eq(n.imports,r.imports)));
}
ck("143-original-records",originalComparisons.length===143);
ck("phase27-original-source-binding",["git_blob","bytes","sha256"].every(k=>input.phase27.value.source[k]===gm.get("P196.W20ScalarT240.Terminal20TwelvePhase27Guard").source[k])&&input.phase27.value.status==="PASS_EXACT_ORIGINAL_RAW_BYTES_AND_COMMITTED_CUSTODY");
ck("no-canonical-acceptance-adoption",input.phase27.value.canonical_acceptance===false);
for(const r of input.packetFiles)ck("complete-packet-pin:"+r.path,eq(H.pin(r.record.text),{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256}));
ck("22-packet-files",input.packetFiles.length===22);
ck("status-not-invoked",input.status.value.status==="NOT_INVOKED"&&input.status.value.subject_invocations===0&&input.status.value.object===null);
return{schema:"p196-one-root-actual669-independent-source-api-comparison-v1",status:"PASS_SOURCE_ONLY_NOT_INVOKED",counts:{checks:checks.length,full_subject_declarations:subject.length,public_endpoints:2,prints:2,actual_guards:guards.length,actual_transports:transports.length,full_called_APIs:apiRecords.length,original_records:143,graph_nodes:188,packet_files:22},checks,source:input.source.pin,complete_subject_declarations:subject,original_interface_comparison:{current:originalBinders,prior:priorBinders,prior_source:input.prior.pin,all_fifteen_exact:true},complete_guard_blocks:guards,complete_transport_blocks:transports,complete_called_APIs:apiRecords,retained_macro:macro,complete_original_record_comparisons:originalComparisons,topological_order:order,source_statuses:graph.source_records.map(r=>({module:r.module,source:r.source,status:r.status,kind:r.kind})),assembly:input.assembly.pin,finite_peer:input.finitePeer.pin,generic_peer:input.genericPeer.pin,API_metadata_delta:input.labelDelta.pin,qualification:"Complete source/API/metadata comparison only. No Lean, model, selector, fixture, original log/artifact acquisition, object decode, installation, ref mutation, or activation."};
}
