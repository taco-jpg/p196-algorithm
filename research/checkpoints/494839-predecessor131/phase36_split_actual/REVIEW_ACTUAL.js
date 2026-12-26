function inspectSplitActual(source,build,decls,apis,oldSource,originalGuardType){
 const checks=[],check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const normalize=s=>s.replace(/\s+/g," ").trim();
 const binderBlock=r=>{const s=r.full_type;let p=0,b=0,c=0;for(let i=s.indexOf(r.name)+r.name.length;i<s.length;i++){const x=s[i];if(x==="(")p++;if(x===")")p--;if(x==="[")b++;if(x==="]")b--;if(x==="{")c++;if(x==="}")c--;if(x===":"&&p===0&&b===0&&c===0)return normalize(s.slice(s.indexOf(r.name)+r.name.length,i));}throw Error("Type boundary "+r.name);};
 check("exact-comment-only-history",source===oldSource.replace("The complete accepted phase31 eight-prefix list","The complete retained phase31 eight-prefix list"));
 check("declaration-count",decls.length===4&&decls.filter(d=>d.visibility==="public").length===3);
 check("three-axiom-prints",(source.match(/^#print axioms /gm)||[]).length===3);
 check("no-holes-or-custom-axioms",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|opaque|variable)\b/m.test(source));
 const original=decls.find(r=>r.name==="caps_phase20_low_twelve_phase36_split");
 check("exact-original-fourteen-binders",binderBlock(original)===binderBlock(originalGuardType));
 check("no-final-h27-h36-premise",!/\(h27\s*:|\(h36\s*:/.test(original.full_type));
 check("actual-new-h27-supplier",original.full_body.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21"));
 check("original-phase31-supplier",original.full_body.includes("Terminal20TwelvePhase31Profile.caps_phase20_low_twelve_phase31_profile\n    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27"));
 check("correct-sixfold-projection",original.full_body.includes("profile31.2.2.2.1"));
 check("actual-terminal-profile",source.includes("Terminal53Caps.caps_offset_terminal_profile width rows hc b hb")&&source.includes("exact terminal 45 (by decide) (by decide)"));
 check("phase45-prefix-crop",source.includes("have terminalPrefix : ((Q 45).take 4).take 4∈Terminal53.terminalDomain 45")&&source.includes("rw [List.take_take]"));
 check("bad-filter-actual-getter",source.includes("crop 36 7 4 (by decide) (by omega) (by decide)")&&source.includes("apply List.mem_filter.mpr")&&source.includes("⟨reach36, ?_⟩"));
 check("no-computational-survivor-assumption",!source.includes("phase36_retained23")&&!source.includes("phase31_retained9"));
 const calls=[...source.matchAll(/exact caps_tree_forward_mem width rows hc b hb (\d+) \(by decide\)\s+(\d+) \(by decide\) \(by omega\) ([A-Za-z0-9_.]+) ([A-Za-z0-9_]+) \(splitGuard (\d+)\)\s+([A-Za-z0-9_]+) guard(\d+) ([A-Za-z0-9_]+)/g)];
 check("all-fourteen-actual-transports",calls.length===14);
 const binding=[];
 for(const r of build.stageRecords){
  const m=calls.find(m=>Number(m[1])===r.phase);check("unique-step-"+r.phase,!!m&&calls.filter(x=>x[1]===String(r.phase)).length===1);
  const n=r.phase+1,k=r.target_width;
  check("actual-arguments-"+r.phase,Number(m[2])===r.source_width&&m[3]===r.source&&m[4]===r.target&&Number(m[5])===n&&Number(m[7])===n&&m[8]===r.theorem);
  check("actual-predecessor-"+r.phase,m[6]===(r.phase===31?"h31":r.phase===36?"hcover":"reach"+r.phase));
  check("correct-moving-width-"+r.phase,k===r.source_width-(r.phase%4===0?1:0));
  const head=`have head${n} : headDigit ((Q ${n}).take ${k})∈headDomain ${n} :=\n    actualHead ${n} ${k} (by decide) (by decide) (by omega)\n      (by rcases hb with rfl | rfl | rfl <;> decide)`;
  check("actual-head-and-three-ports-"+n,source.includes(head));
  check("target-membership-"+n,source.includes(`have reach${n} : (Q ${n}).take ${k}∈${r.kind}At${n} := by`));
  if(n!==45)check("whole-head-guard-"+n,source.includes(`change (decide (headDigit ((Q ${n}).take ${k})∈headDomain ${n}) && true)=true`));
  binding.push({...r,call:m[0],same_rows_same_base:true,actual_omitted_carry:"Provided by exact retained caps_tree_forward_mem"});
 }
 check("terminal-full-conjunction",source.includes("change (decide (headDigit ((Q 45).take 4)∈headDomain 45) &&\n      decide (((Q 45).take 4).take 4∈Terminal53.terminalDomain 45))=true"));
 check("empty45-conclusion",source.includes("simpa only [lateAt45, lateTree45, members, List.not_mem_nil] using reach45"));
 check("two-length-crop-head-helpers",(source.match(/have hlen \(s : Nat\)/g)||[]).length===2&&(source.match(/retainedLowTenth% getD_take_before/g)||[]).length===2);
 return{schema:"p196-phase36-split-actual-independent-comparison-v1",status:"PASS_SOURCE_MATH_API_ONLY_NOT_INVOKED",checks,declarations:decls,called_apis:apis,actual_transports:binding,counts:{checks:checks.length,declarations:decls.length,public_endpoints:3,prior_apis:apis.length,actual_transports:binding.length},Lean_invocations:0,model_evaluations:0};
}
