
function buildRemainingTenNineThree(I){
 const moduleName="P196.DigitCarry.TerminalRemainingTenNineThree";
 const ns="DecimalTerminalRemainingTenNineThree";
 const openLines="open DecimalDigits Lychrel196 FoldedDecimal PaperSaturatedReturn\nopen DecimalTwoClockParity DecimalThirdClockAncestry DecimalGrowthAncestry\nopen DecimalGrowth11Fibers DecimalFifthClockFibers DecimalEntireGrowth11Ancestry\nopen DecimalRemainingGrowth11Edge DecimalExampleFamilyExclusion\nopen DecimalPrefixCylinderAncestry DecimalTerminalPrefixCylinderAncestry\nopen DecimalTerminalNineGrowingCylinders DecimalTerminalSurvivingGrowthReturn\n";
 const bad=[[10,9,3,4,0],[10,9,3,13,0]],three=[...bad,[10,9,3,13,9]];
 let source="import P196.DigitCarry.TerminalSurvivingGrowthReturn\n\nnamespace "+ns+"\n"+openLines+"\n";
 source+="/-- These two necessary local alternatives are excluded only at the stated own clock. -/\n";
 source+="def rejectedRemainingPrefixes : List (List Nat) := "+JSON.stringify(bad)+"\n";
 source+="def remainingThree : List (List Nat) := "+JSON.stringify(three)+"\n\n";
 for(let i=1;i<=32;i++){
  source+="def remainingLayer"+i+" : List (List Nat) := "+JSON.stringify(I.closed_layers[i])+"\n";
  source+="set_option maxRecDepth 10000 in\nset_option maxHeartbeats 0 in\n";
  source+="private theorem remainingLayer"+i+"_checked : inverseLayerClosed "+(i===1?"rejectedRemainingPrefixes":"remainingLayer"+(i-1))+"=remainingLayer"+i+" := by decide\n\n";
 }
 source+="set_option maxRecDepth 10000 in\nset_option maxHeartbeats 0 in\n";
 source+="private theorem thirty_two_layer_certificate :\n    inverseLayersClosed rejectedRemainingPrefixes 32=[] := by\n  simp only [inverseLayersClosed,"+Array.from({length:32},(_,i)=>"remainingLayer"+(i+1)+"_checked").join(",")+",remainingLayer32]\n\n";
 source+="set_option maxRecDepth 10000 in\nset_option maxHeartbeats 0 in\n";
 source+="private theorem five_layer_return_checked :\n    inverseLayersClosed [[16,10,14,4,0]] 5=remainingThree := by decide\n\n";
 source+="/-- At own clock at least42 the two rejected local prefixes cannot occur. -/\n";
 source+="theorem actual196_no_rejected_remaining_prefix_late (t J : Nat) (e : Nat → Nat)\n    (ht : 42≤t) (he : Canonical (orbit 196 t) e J) :\n    cols (columnSum e J) 0 5 ∉ rejectedRemainingPrefixes := by\n  intro hp\n  obtain ⟨_,_,_,hm⟩ := actual196_prefix_ancestry_closed t 32 J e\n    (by omega) he rejectedRemainingPrefixes hp\n  rw [thirty_two_layer_certificate] at hm\n  exact List.not_mem_nil hm\n\n";
 source+="/-- The SAME current row is selected; membership remains an explicit premise. -/\n";
 source+="theorem actual196_remaining_three_unique (t J : Nat) (e : Nat → Nat)\n    (ht : 42≤t) (he : Canonical (orbit 196 t) e J)\n    (hp : cols (columnSum e J) 0 5 ∈ remainingThree) :\n    cols (columnSum e J) 0 5=[10,9,3,13,9] := by\n  have hn := actual196_no_rejected_remaining_prefix_late t J e ht he\n  change cols (columnSum e J) 0 5 ∈ rejectedRemainingPrefixes ++ [[10,9,3,13,9]] at hp\n  rcases List.mem_append.mp hp with hbad|hlast\n  · exact False.elim (hn hbad)\n  · simpa only [List.mem_singleton] using hlast\n\n";
 source+="/-- The complete five-step inverse list retains all small alternatives until their exclusion. -/\n";
 source+="theorem actual196_sixteen_ten_fourteen_five_earlier (t J : Nat) (e : Nat → Nat)\n    (ht : 47≤t) (he : Canonical (orbit 196 t) e J)\n    (hp : cols (columnSum e J) 0 5=[16,10,14,4,0]) :\n    ∃ d K, Canonical (orbit 196 (t-5)) d K ∧\n      cols (columnSum d K) 0 5=[10,9,3,13,9] := by\n  have hm : cols (columnSum e J) 0 5 ∈ [[16,10,14,4,0]] := by\n    simpa only [List.mem_singleton] using hp\n  obtain ⟨d,K,hd,hm'⟩ := actual196_prefix_ancestry_closed t 5 J e\n    (by omega) he [[16,10,14,4,0]] hm\n  rw [five_layer_return_checked] at hm'\n  exact ⟨d,K,hd,actual196_remaining_three_unique (t-5) K d (by omega) hd hm'⟩\n\n";
 source+="/-- Compose the selected pending parent on the same canonical intermediate row. -/\n";
 source+="theorem actual196_surviving_growth_seven_earlier (t J : Nat) (e : Nat → Nat)\n    (ht : 49≤t) (he : Canonical (orbit 196 t) e J)\n    (hp : cols (columnSum e J) 0 5=[14,16,12,18,9]) :\n    ∃ f W, Canonical (orbit 196 (t-7)) f W ∧\n      cols (columnSum f W) 0 5=[10,9,3,13,9] := by\n  obtain ⟨d,K,hd,hp'⟩ :=\n    DecimalTerminalSurvivingGrowthReturn.actual196_surviving_growth_two_earlier t J e (by omega) he hp\n  obtain ⟨f,W,hf,hp''⟩ :=\n    actual196_sixteen_ten_fourteen_five_earlier (t-2) K d (by omega) hd hp'\n  have htime : (t-2)-5=t-7 := by omega\n  rw [htime] at hf\n  exact ⟨f,W,hf,hp''⟩\n\n";
 const names=["actual196_no_rejected_remaining_prefix_late","actual196_remaining_three_unique","actual196_sixteen_ten_fourteen_five_earlier","actual196_surviving_growth_seven_earlier"];
 source+=names.map(n=>"#print axioms "+n).join("\n")+"\n\nend "+ns+"\n";
 let full="import "+moduleName+"\n\n"+openLines+"open "+ns+"\n\n";
 full+="example (t J : Nat) (e : Nat → Nat)\n    (ht : 42≤t) (he : Canonical (orbit 196 t) e J) :\n    cols (columnSum e J) 0 5 ∉ "+JSON.stringify(bad)+" := by\n  simpa only [rejectedRemainingPrefixes] using\n    ("+ns+"."+names[0]+" t J e ht he)\n\n";
 full+="example (t J : Nat) (e : Nat → Nat)\n    (ht : 42≤t) (he : Canonical (orbit 196 t) e J)\n    (hp : cols (columnSum e J) 0 5 ∈ "+JSON.stringify(three)+") :\n    cols (columnSum e J) 0 5=[10,9,3,13,9] := by\n  exact "+ns+"."+names[1]+" t J e ht he hp\n\n";
 full+="example (t J : Nat) (e : Nat → Nat)\n    (ht : 47≤t) (he : Canonical (orbit 196 t) e J)\n    (hp : cols (columnSum e J) 0 5=[16,10,14,4,0]) :\n    ∃ d K, Canonical (orbit 196 (t-5)) d K ∧\n      cols (columnSum d K) 0 5=[10,9,3,13,9] := by\n  exact "+ns+"."+names[2]+" t J e ht he hp\n\n";
 full+="example (t J : Nat) (e : Nat → Nat)\n    (ht : 49≤t) (he : Canonical (orbit 196 t) e J)\n    (hp : cols (columnSum e J) 0 5=[14,16,12,18,9]) :\n    ∃ f W, Canonical (orbit 196 (t-7)) f W ∧\n      cols (columnSum f W) 0 5=[10,9,3,13,9] := by\n  exact "+ns+"."+names[3]+" t J e ht he hp\n\n";
 const prints=names.map(n=>"#print axioms "+ns+"."+n).join("\n")+"\n";
 full+=prints;
 const imported="import "+moduleName+"\n\n"+prints;
 return {source,full_audit:full,imported_audit:imported,public_names:names};
}


function residualInverseToolkit(){
 const d=x=>x%10,c=x=>Math.floor(x/10),fm=new Map(),gm=new Map(),rm=new Map();
 function flat(a,b,rs){const key=JSON.stringify([a,b,rs]);if(fm.has(key))return fm.get(key);if(!rs.length)return[[]];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(q+bp)===b&&d(q+a)+d(q+bp)===r)
   for(const suffix of flat(ap,bp,tail))out.push([q,...suffix]);
  fm.set(key,out);return out;
 }
 function grow(p,a,b,rs){const key=JSON.stringify([p,a,b,rs]);if(gm.has(key))return gm.get(key);if(!rs.length)return[0,1].some(z=>c(p+z)===b)?[[]]:[];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(p+bp)===b&&d(q+a)+d(p+bp)===r)
   for(const suffix of grow(q,ap,bp,tail))out.push([q,...suffix]);
  gm.set(key,out);return out;
 }
 function roots(p){const key=JSON.stringify(p);if(rm.has(key))return rm.get(key);if(!p.length)return[[]];const out=flat(0,0,p).map(q=>q.slice());
  for(let q=0;q<=18;q++)if(d(q)+1===p[0])for(const suffix of grow(q,c(q),1,p.slice(1)))out.push([q,...suffix]);
  const positive=out.filter(q=>q[0]>0);rm.set(key,positive);return positive;
 }
 function layer(ps,cap){const out=[],seen=new Set();for(let i=ps.length-1;i>=0;i--){const r=roots(ps[i]);for(let j=r.length-1;j>=0;j--){const k=JSON.stringify(r[j]);if(!seen.has(k)){seen.add(k);out.push(r[j]);if(out.length>cap)return{status:"STATE_CAP",cap,partial_count:out.length};}}}return{status:"COMPLETE",values:out.reverse()};}
 return {roots,flat,grow,layer};
}
function investigateResiduals(targets,depth,cap){
 const kit=residualInverseToolkit(),results=[];
 for(const target of targets){let ps=[target],layers=[ps],counts=[1],status="DEPTH_LIMIT",seen=new Map(),repeat=null;
  for(let n=1;n<=depth;n++){const next=kit.layer(ps,cap);if(next.status!=="COMPLETE"){status="STATE_CAP";break;}ps=next.values;layers.push(ps);counts.push(ps.length);if(!ps.length){status="EMPTY";break;}const key=JSON.stringify(ps);if(seen.has(key)){repeat={first:seen.get(key),current:n};status="REPEATED_ABSTRACT_LAYER";break;}seen.set(key,n);}
  results.push({target,status,completed_depth:layers.length-1,counts,layers,repeat});
 }
 return {schema:"p196.terminal-two-prefix.bounded-exploration.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",depth_limit:depth,state_cap:cap,results,qualification:"New bounded terminal-aware original-equation calculation only. Surviving states are not actual occurrences. No accepted certificate or forward graph is evaluated."};
}


function checkRemainingCandidate(I,pin){
 const checks=[],ok=(id,passed,evidence=null)=>checks.push({id,passed:!!passed,evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=x=>x.replace(/\s+/g,"");
 const S=I.source,A=I.full_audit,Q=I.imported_audit;
 const names=[...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 ok("identity.source",same(pin(S),I.source_pin)&&pin(S).git_blob==="efe6a1312ae46359f60bfca4a172e3210153c217");
 ok("identity.full_audit",same(pin(A),I.full_audit_pin)&&pin(A).git_blob==="6ed6d262ddf92f59156c3bcff3f3404404a97ac4");
 ok("identity.imported_audit",same(pin(Q),I.imported_audit_pin)&&pin(Q).git_blob==="2f26c86ac3123293c599ebbfa2896630d4d9d5a6");
 const built=buildRemainingTenNineThree(I.builder_input);
 for(const k of ["source","full_audit","imported_audit"])ok("builder.exact."+k,built[k]===I[k]);
 ok("public.exact_four",same(names,I.public_names)&&names.length===4);
 function header(text,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(text);if(!m)throw Error("missing "+name);return text.slice(m.index+m[0].length,text.indexOf(":= by",m.index)).trim();}
 const examples=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":= by",m.index)).trim());
 ok("audit.four_full_examples",examples.length===4);
 const bad=[[10,9,3,4,0],[10,9,3,13,0]],three=[...bad,[10,9,3,13,9]];
 for(let i=0;i<4;i++){
  const h=header(S,names[i]);ok("contract."+names[i],norm(h)===norm(I.expected_contracts[i]),h);
  const expanded=h.replace(/\brejectedRemainingPrefixes\b/g,JSON.stringify(bad)).replace(/\bremainingThree\b/g,JSON.stringify(three));
  ok("audit.literal."+names[i],norm(examples[i])===norm(expanded));
 }
 const printNames=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ok("prints.source",same(printNames(S),names));
 const fully=names.map(n=>"DecimalTerminalRemainingTenNineThree."+n);
 ok("prints.full",same(printNames(A),fully));ok("prints.imported",same(printNames(Q),fully));
 ok("source.no_admissions",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(S.replace(/\/--[\s\S]*?-\//g,"")));
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
 ok("imports.sole_pending_parent",same(imports(S),["P196.DigitCarry.TerminalSurvivingGrowthReturn"]));
 ok("imports.audit_target",same(imports(A),["P196.DigitCarry.TerminalRemainingTenNineThree"])&&same(imports(Q),["P196.DigitCarry.TerminalRemainingTenNineThree"]));
 const plan=JSON.parse(I.source_dependency_scope_text);
 ok("scope.target_source",plan.target.source.git_blob===I.source_pin.git_blob);
 ok("scope.pending_parent_exact",pin(I.parent_source).git_blob==="4471a3e324e2dd600c4768c857a2ac9dce730d76");
 ok("scope.generic_ancestry_exact",pin(I.ancestry_source).git_blob==="092900c3fe86bd68ec4d91112a65ebcad634fae0");
 ok("scope.terminal_exact",pin(I.terminal_source).git_blob==="46e4b8b79620644f5e981787599049f26875683c");
 ok("scope.accepted_prefix_exact",pin(I.accepted_prefix_source).git_blob==="2023f030656d2bcfd9d59011297d9c9a6ed1f600");
 ok("scope.not_native_inventory",plan.status==="SOURCE_ONLY_UNCOMPILED_NOT_EXECUTION_INVENTORY");
 const layerLiteral=n=>{const m=new RegExp("^def remainingLayer"+n+" : List \\(List Nat\\) := (\\[[^\\n]*\\])$","m").exec(S);if(!m)throw Error("layer literal"+n);return JSON.parse(m[1]);};
 const kit=residualInverseToolkit();let ps=bad;const counts=[2],layerResults=[];
 for(let n=1;n<=32;n++){
  const result=kit.layer(ps,2000);if(result.status!=="COMPLETE")throw Error("new finite layer cap"+n);
  const literal=layerLiteral(n);ok("layer."+n+".whole",same(result.values,literal));
  ok("layer."+n+".record",same(literal,I.builder_input.closed_layers[n]));
  ok("layer."+n+".range",literal.every(p=>p.length===5&&p[0]>0&&p.every(v=>Number.isInteger(v)&&0<=v&&v<=18)));
  ok("layer."+n+".certificate",norm(header(S,"remainingLayer"+n+"_checked"))===norm(": inverseLayerClosed "+(n===1?"rejectedRemainingPrefixes":"remainingLayer"+(n-1))+"=remainingLayer"+n));
  layerResults.push({step:n,input_count:ps.length,output_count:literal.length,output_pin:pin(JSON.stringify(literal)+"\n")});ps=literal;counts.push(ps.length);
 }
 ok("layer.final_empty",ps.length===0);
 ok("layer.exact32_not_earlier",counts.slice(0,-1).every(n=>n>0)&&counts.length===33,counts);
 ok("layer.last_singleton",same(layerLiteral(31),[[1,16,1,18,9]]));
 ok("certificates.count32",[...S.matchAll(/^private theorem remainingLayer\d+_checked .* := by decide$/gm)].length===32);
 ok("certificates.final_chain",Array.from({length:32},(_,i)=>"remainingLayer"+(i+1)+"_checked").every(x=>S.slice(S.indexOf("private theorem thirty_two_layer_certificate")).includes(x)));
 let early=[[[16,10,14,4,0]]];
 for(let n=1;n<=5;n++)early.push(kit.layer(early.at(-1),2000).values);
 ok("early.five_complete_layers",same(early,I.own_five_layers),early);
 ok("early.final_three",same(early[5],three));
 ok("early.exact_216_154_branch",early[3].some(p=>same(p,[2,1,6,15,4]))&&early[4].some(p=>same(p,[1,0,13,7,2])));
 ok("early.small_alternative_empty",same(kit.roots([1,0,13,7,2]),[])&&same(kit.roots([10,9,3,13,0]),[]));
 ok("early.not_216_confusion",!early.flat().some(p=>p[0]===2&&p[1]===16));
 ok("mode.outer_ten_low_zero",kit.roots([10,9,3,4,0]).some(p=>p[0]===9)&&kit.roots([10,9,3,13,9]).some(p=>p[0]===9));
 ok("clock.32plus10",32+10===42);
 ok("clock.five_then42",47-5===42);
 ok("clock.two_then47",49-2===47);
 ok("clock.same_minus_seven",49-2-5===49-7);
 ok("api.parent_two_earlier_present",I.parent_source.includes("theorem actual196_surviving_growth_two_earlier")&&I.parent_source.includes("(ht : 22≤t)")&&I.parent_source.includes("Canonical (orbit 196 (t-2)) d K"));
 ok("api.ancestry_guard",I.ancestry_source.includes("(ht : k+10≤t)")&&I.ancestry_source.includes("theorem actual196_prefix_ancestry_closed"));
 ok("same_row.five_earlier_join",S.includes("actual196_remaining_three_unique (t-5) K d (by omega) hd hm'"));
 ok("same_row.seven_earlier_join",S.includes("actual196_sixteen_ten_fourteen_five_earlier (t-2) K d (by omega) hd hp'")&&S.includes("rw [htime] at hf"));
 ok("open_branch.not_excluded",I.second_branch_summary.termination==="STATE_CAP_NO_EXCLUSION"&&I.second_branch_summary.completed_depth===35&&I.second_branch_summary.count===4433&&I.second_branch_summary.partial_count===5001);
 ok("status.no_native",I.native_actions===0&&I.accepted_provider_executions===0&&I.objects_acquired===0);
 return {schema:"p196.terminal-remaining-ten-nine-three.author-result.v1",status:checks.every(x=>x.passed)?"PASS_AUTHOR_STATIC_SOURCE_ONLY":"AUTHOR_STATIC_FINDINGS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,counts,layer_results:layerResults,native_actions:0,accepted_provider_executions:0,qualification:"Author-only new-source and bounded arithmetic checks. No Lean certificate execution, native acceptance, or independent peer claim."};
}
