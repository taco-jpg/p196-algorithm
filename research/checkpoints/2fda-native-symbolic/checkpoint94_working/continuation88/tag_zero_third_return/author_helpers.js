{
  "schema": "p196.actual196-a0-tag0-gap3.author-helpers.v1",
  "purpose": "Pure V8 text/data builders and validators; no Lean, native, project helper, accepted object decoder or proof invocation.",
  "finite_builder": "function gapThreeFiniteData(tenSource,generic,oracle){\n const q=n=>Math.floor(n/10),mod=n=>n%10,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const fromRows=r=>[r[0][0],r[0][1],r[0][2],[[0,r[1][1],r[1][2],0,r[2][1],r[2][2],r[3][1],r[3][2]],[r[4][0],r[4][1],r[4][2],r[5][0],r[5][1],r[5][2],...r.slice(6).flatMap(x=>[x[1],x[2]])]]];\n const toRows=s=>{const u=s[3][0],b=s[3][1];return [[s[0],s[1],s[2]],[0,u[1],u[2]],[0,u[4],u[5]],[0,u[6],u[7]],[b[0],b[1],b[2]],[b[3],b[4],b[5]],[0,b[6],b[7]],[0,b[8],b[9]],[0,b[10],b[11]],[0,b[12],b[13]]];};\n function guard(s,a,br){return s[2]===q(s[0]+br)&&(br===q(a)||br===q(a+1))&&mod(a+s[1])+mod(s[0]+br)<=18;}\n function upper(i,s,x,a,b,c){\n  const y=mod(x+s[1])+mod(x+a),z=mod(y+s[4])+mod(y+b),w=mod(z+s[6])+mod(z+c);\n  const prefix=i===1?x===2&&y===4&&z===9:i===2?x===8&&y===17&&z===15:true;\n  if(s[2]!==q(x+a)||s[5]!==q(y+b)||s[7]!==q(z+c)||y>18||z>18||w>18||!prefix)return null;\n  return [w,[0,q(x+s[1]),a,0,q(y+s[4]),b,q(z+s[6]),c]];\n }\n function lower(s,x,bw,bu,z4,z3,z2,z1){\n  const u=mod(x+s[1])+mod(s[0]+bw),v4=mod(u+s[4])+mod(s[3]+bu),v3=mod(v4+s[6])+mod(v4+z4),v2=mod(v3+s[8])+mod(v3+z3),v1=mod(v2+s[10])+mod(v2+z2),p=mod(v1+s[12])+mod(v1+z1);\n  if(s[2]!==q(s[0]+bw)||(bw!==q(x)&&bw!==q(x+1))||s[5]!==q(s[3]+bu)||(bu!==q(u)&&bu!==q(u+1))||u>18||v4>18||s[7]!==q(v4+z4)||s[9]!==q(v3+z3)||s[11]!==q(v2+z2)||s[13]!==q(v1+z1))return null;\n  return [p,[x,q(x+s[1]),bw,u,q(u+s[4]),bu,q(v4+s[6]),z4,q(v3+s[8]),z3,q(v2+s[10]),z2,q(v1+s[12]),z1]];\n }\n function all(i,s,wanted){\n  const map=new Map(),stats={upper_inputs:0,guard_pass:0,upper_pass:0,lower_inputs:0,lower_pass:0};\n  for(let a=0;a<19;a++)for(let br=0;br<2;br++)for(let bx=0;bx<2;bx++)for(let by=0;by<2;by++)for(let bz=0;bz<2;bz++){\n   stats.upper_inputs++;if(!guard(s,a,br))continue;stats.guard_pass++;\n   const up=upper(i,s[3][0],mod(a+s[1])+mod(s[0]+br),bx,by,bz);if(!up)continue;stats.upper_pass++;\n   for(let bits=0;bits<64;bits++){const b=Array.from({length:6},(_,k)=>(bits>>k)&1);stats.lower_inputs++;\n    const lo=lower(s[3][1],up[0],...b);if(!lo)continue;stats.lower_pass++;if(wanted!==null&&lo[0]!==wanted)continue;\n    const v={output:lo[0],frame:[a,q(a+s[1]),br,[up[1],lo[1]]]};map.set(JSON.stringify(v),v);\n   }\n  }\n  return {states:[...map.values()],stats};\n }\n const spec={heads:[10,1,2,4,9,10,1,2,4,8],growth:[1,0,0,0,1,1,0,0,0,0]},checks=[];\n const check=(name,pass,detail)=>{checks.push({name,pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};\n function canon(a){return a.map(x=>JSON.stringify(x)).sort().join(\"\\n\");}\n const levelRaw=tenSource.slice(tenSource.indexOf(\"def level :\"),tenSource.indexOf(\"private theorem cert_\"));\n const level=[];\n for(let n=0;n<=6;n++){const start=levelRaw.indexOf(\"| \"+n+\" =>\")+(\"| \"+n+\" =>\").length,end=levelRaw.indexOf(\"\\n  | \",start);const r=levelRaw.slice(start,end).trim().replaceAll(\"⟨\",\"[\").replaceAll(\"⟩\",\"]\");level.push(JSON.parse(r));}\n check(\"source_level_counts\",eq(level.map(x=>x.length),[1,2,4,2,5,2,6]),level.map(x=>x.length));\n const initialRows=[[10,1,1],[0,0,0],[0,0,0],[0,0,1],[9,0,1],[10,1,1],[0,0,0],[0,0,0],[0,0,0],[0,0,0]];\n let genericStates=[{rows:initialRows,prefixes:[],history:[]}];\n check(\"initial_exact\",eq(fromRows(genericStates[0].rows),level[0][0]));\n for(let i=1;i<=5;i++){\n  const gm=new Map();for(const s of genericStates)for(const v of generic(s,i,9,spec,new Set(),false).states)gm.set(JSON.stringify(fromRows(v.rows)),v);\n  genericStates=[...gm.values()];\n  check(\"exact_existing_nine_level_\"+i,canon(genericStates.map(s=>fromRows(s.rows)))===canon(level[i]),{states:genericStates.length});\n }\n const returns=level[5].map(s=>all(6,s,16)),rFrames=[...new Map(returns.flatMap(x=>x.states).map(x=>[JSON.stringify(x.frame),x.frame])).values()];\n check(\"unique_return16_frame\",rFrames.length===1);\n for(let n=0;n<level[5].length;n++){\n  const s={rows:toRows(level[5][n]),prefixes:[],history:[]},direct=generic(s,6,16,spec,new Set(),false),balance=generic(s,6,16,spec,new Set(),true),inv=oracle(s.rows,spec.growth).paths.filter(x=>x.output===16);\n  check(\"return_certificate_\"+n,canon(returns[n].states)===canon(direct.states.map(x=>({output:x.output,frame:fromRows(x.rows)}))));\n  check(\"return_balance_\"+n,canon(direct.states.map(x=>x.rows))===canon(balance.states.map(x=>x.rows)));\n  check(\"return_inequality_\"+n,canon(direct.states.map(x=>({output:x.output,frame:fromRows(x.rows)})))===canon([...new Map(inv.map(x=>[JSON.stringify({output:x.output,frame:fromRows(x.next)}),{output:x.output,frame:fromRows(x.next)}])).values()]));\n }\n const returned=rFrames[0],post=all(7,returned,null),postFrames=[...new Map(post.states.map(x=>[JSON.stringify(x.frame),x.frame])).values()],g7=generic({rows:toRows(returned),prefixes:[],history:[]},7,null,spec,new Set(),false),b7=generic({rows:toRows(returned),prefixes:[],history:[]},7,null,spec,new Set(),true),o7=oracle(toRows(returned),spec.growth);\n check(\"unrestricted_column7_twenty\",postFrames.length===20,{states:postFrames.length,outputs:[...new Set(post.states.map(x=>x.output))].sort((a,b)=>a-b)});\n check(\"column7_generic_exact\",canon(post.states)===canon(g7.states.map(x=>({output:x.output,frame:fromRows(x.rows)}))));\n check(\"column7_balance_exact\",canon(g7.states.map(x=>({output:x.output,frame:fromRows(x.rows)})))===canon(b7.states.map(x=>({output:x.output,frame:fromRows(x.rows)}))));\n check(\"column7_inequality_exact\",canon(post.states)===canon([...new Map(o7.paths.map(x=>[JSON.stringify({output:x.output,frame:fromRows(x.next)}),{output:x.output,frame:fromRows(x.next)}])).values()]));\n const postCerts=[];\n for(let wanted=0;wanted<=18;wanted++){\n  const r=all(7,returned,wanted);check(\"post_certificate_\"+wanted,r.states.every(x=>postFrames.some(s=>eq(s,x.frame))),{states:r.states.length});\n  postCerts.push({wanted,stats:r.stats,states:r.states});\n }\n const stops=postFrames.map((s,n)=>{const r=all(8,s,null),direct=generic({rows:toRows(s),prefixes:[],history:[]},8,null,spec,new Set(),false),balance=generic({rows:toRows(s),prefixes:[],history:[]},8,null,spec,new Set(),true),inv=oracle(toRows(s),spec.growth);\n  check(\"column8_empty_\"+n,r.states.length===0&&r.stats.upper_pass===0&&direct.states.length===0&&balance.states.length===0&&inv.paths.length===0,{staged:r.stats,oracle_counts:inv.counts});\n  return {frame:s,upper_context:[s[0],s[1],s[2],s[3][0]],stats:r.stats};\n });\n const contexts=[...new Map(stops.map(x=>[JSON.stringify(x.upper_context),x])).values()];\n check(\"two_upper_stop_contexts\",contexts.length===2);\n return{schema:\"p196.actual196-a0-tag0-gap3.finite-data.v1\",status:\"AUTHOR_DATA_ONLY_LEAN_SOURCE_REQUIRED\",spec,existing_levels:level.slice(0,6),return_certificates:returns,returned,post_states:post.states,post_frames:postFrames,post_certificates:postCerts,stop_contexts:contexts,stop_context_indices:stops.map(x=>contexts.findIndex(c=>eq(c.upper_context,x.upper_context))),stops,checks,all_pass:checks.every(x=>x.pass),totals:{checks:checks.length,return_frames:1,unrestricted_column7_frames:20,column8_frames:0,upper_stop_contexts:2,closed_certificates:23}};\n}",
  "independent_generic_model": "function tagZeroAllColumnOutputs(state,index,wanted,spec,w3,balanceMode){\n const out=new Map(),g=spec.growth,stats={bit_choices:0,completed:0,negative_output:0};\n function rec(k,q,path,nextRows){\n  if(k===g.length){\n   stats.completed++;\n   if(wanted !== null && q!==wanted)return;\n   const cols=path.map(x=>x.q);\n   let prefixes=state.prefixes.map((p,j)=>index<=2?[...p,cols[j]]:p);\n   if(index===2&&prefixes.some(p=>!w3.has(p.reduce((n,a)=>19*n+a,1))))return;\n   const next={output:q,rows:nextRows,prefixes,history:[...state.history,cols]};\n   const key=JSON.stringify({output:q,rows:next.rows,prefixes:next.prefixes});\n   if(!out.has(key))out.set(key,next);\n   return;\n  }\n  const offset=g.length-9;\n  if(index===1&&k>=offset&&k<=offset+2&&q!==[2,4,9][k-offset])return;\n  if(index===2&&k>=offset&&k<=offset+2&&q!==[8,17,15][k-offset])return;\n  const row=state.rows[k],mirror=g[k]?row[0]:q;\n  for(let bit=0;bit<=1;bit++){\n   stats.bit_choices++;\n   const high=Math.floor((mirror+bit)/10),low=Math.floor((q+row[1])/10);\n   if(high!==row[2])continue;\n   if(g[k]&&bit!==Math.floor(q/10)&&bit!==Math.floor((q+1)/10))continue;\n   const y=balanceMode?q+mirror+row[1]+bit-10*(low+high):(q+row[1])%10+(mirror+bit)%10;\n   if(y<0||y>18){stats.negative_output++;continue;}\n   rec(k+1,y,[...path,{q,low,bit}],[...nextRows,[g[k]?q:0,low,bit]]);\n  }\n }\n for(let a=0;a<19;a++)rec(0,a,[],[]);\n return {states:[...out.values()],stats};\n}",
  "independent_carry_inequality_oracle": "function carryColumnOracle(rows,growth){\n const counts=Array(rows.length+1).fill(0),outputs=new Set(),paths=[];\n function go(k,x,columns,next){\n  counts[k]++;\n  if(k===rows.length){outputs.add(x);paths.push({columns,next,output:x});return;}\n  const [old,lo,hi]=rows[k];\n  for(const l of[0,1])for(const h of[0,1])for(const z of[0,1]){\n   if(10*l>x+lo||x+lo>=10*(l+1))continue;\n   const mirrored=growth[k]===1?old:x;\n   if(10*hi>mirrored+h||mirrored+h>=10*(hi+1))continue;\n   if(growth[k]===1&&(10*h>x+z||x+z>=10*(h+1)))continue;\n   if(growth[k]===0&&z!==0)continue;\n   const y=x+mirrored+lo+h-10*(l+hi);\n   if(y<0||y>18)throw Error(\"out of range\");\n   go(k+1,y,[...columns,x],[...next,[growth[k]?x:0,l,h]]);\n  }\n }\n for(let x=0;x<19;x++)go(0,x,[],[]);\n return {counts,outputs:[...outputs].sort((a,b)=>a-b),paths};\n}",
  "source_builder": "function buildGapThreeSource(data){\n const frame=a=>\"⟨\"+a.map(x=>Array.isArray(x)?frame(x):String(x)).join(\",\")+\"⟩\";\n const cases=n=>Array(n).fill(\"h\").join(\" | \");\n const cert6=data.existing_levels[5].map((s,i)=>\"private theorem return_certificate_\"+i+\" :\\n    Certificate 6 16 \"+frame(s)+\" [returnFrame] := by\\n  decide +kernel\\n\").join(\"\\n\");\n const cert7=Array.from({length:19},(_,i)=>\"private theorem after_certificate_\"+i+\" :\\n    Certificate 7 \"+i+\" returnFrame afterSeven := by\\n  decide +kernel\\n\").join(\"\\n\");\n const stopCert=data.stop_contexts.map((c,i)=>\"private theorem stop_certificate_\"+i+\" :\\n    StopCertificate \"+frame(c.frame)+\" := by\\n  decide +kernel\\n\").join(\"\\n\");\n const wantedDisj=Array.from({length:19},(_,i)=>\"wanted = \"+i).join(\" ∨ \");\n return `import P196.Actual196AZeroTenClockGapBound\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth\n  OverflowCarryNormalization NormalizationBridge CarryHistory\n  SevenColumnProjection Direct196Overflow\n  Actual196AZeroTenClockGapBound\n\nnamespace Actual196AZeroTagZeroGapThreeExclusion\n\n/-- The unique frame after five nine coefficients and the return at column6. -/\ndef returnFrame : Frame := ${frame(data.returned)}\n\n/-- All physical frames after the unrestricted next column. -/\ndef afterSeven : List Frame := [\n  ${data.post_frames.map(frame).join(\",\\n  \")}]\n\n${cert6}\n${cert7}\n/-- The upper four rows already forbid any eighth-column continuation. -/\ndef StopCertificate (s : Frame) : Prop :=\n  ∀ a : Fin 19, ∀ br bx byy bz : Fin 2,\n    if Guard s a.val br.val then\n      Actual196AZeroTaggedClock.upperStep 0 8 s.inner.upper\n        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10)\n        bx.val byy.val bz.val = none\n    else True\n\n${stopCert}\nprivate theorem six_step_output_bounded (wanted : Nat)\n    (s t : Actual196AZeroSixClockGapBound.Frame)\n    (x bw bu z4 z3 z2 z1 : Nat)\n    (hstep : Actual196AZeroSixClockGapBound.step wanted s x\n      bw bu z4 z3 z2 z1 = some t) : wanted ≤ 18 := by\n  unfold Actual196AZeroSixClockGapBound.step at hstep\n  split at hstep\n  · rename_i hg\n    rcases hg with ⟨_,_,_,_,_,_,_,_,_,_,hp⟩\n    omega\n  · cases hstep\n\n/-- An unrestricted emitted coefficient is still the sum of two digits. -/\nprivate theorem next_output_bounded (i wanted : Nat) (s t : Frame)\n    (hn : Next i wanted s t) : wanted ≤ 18 := by\n  obtain ⟨a,br,bx,byy,bz,bw,bu,z4,z3,z2,z1,hstep⟩ := hn\n  by_cases hg : Guard s a.val br.val\n  · cases hu : Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper\n        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10)\n        bx.val byy.val bz.val with\n    | none =>\n        have hbad : (none : Option Frame) = some t := by\n          simpa only [Actual196AZeroTenClockGapBound.step,if_pos hg,\n            Actual196AZeroTaggedClock.step,hu] using hstep\n        cases hbad\n    | some pair =>\n        obtain ⟨w,_upper⟩ := pair\n        cases hb : Actual196AZeroSixClockGapBound.step wanted s.inner.base w\n            bw.val bu.val z4.val z3.val z2.val z1.val with\n        | none =>\n            have hbad : (none : Option Frame) = some t := by\n              simpa only [Actual196AZeroTenClockGapBound.step,if_pos hg,\n                Actual196AZeroTaggedClock.step,hu,hb] using hstep\n            cases hbad\n        | some base =>\n            exact six_step_output_bounded wanted s.inner.base base w\n              bw.val bu.val z4.val z3.val z2.val z1.val hb\n  · have hbad : (none : Option Frame) = some t := by\n      simpa only [Actual196AZeroTenClockGapBound.step,if_neg hg] using hstep\n    cases hbad\n\nprivate theorem return_is_unique (s t : Frame)\n    (hs : s ∈ level 5) (hn : Next 6 16 s t) : t = returnFrame := by\n  have hc : Certificate 6 16 s [returnFrame] := by\n    simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with h | h\n    · subst s\n      exact return_certificate_0\n    · subst s\n      exact return_certificate_1\n  have hm := ten_certificate_mem 6 16 s t [returnFrame] hc hn\n  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm\n\nprivate theorem after_certificate (wanted : Nat) (hw : wanted ≤ 18) :\n    Certificate 7 wanted returnFrame afterSeven := by\n  have hcases : ${wantedDisj} := by omega\n  rcases hcases with ${cases(19)} <;> subst wanted\n${Array.from({length:19},(_,i)=>\"  · exact after_certificate_\"+i).join(\"\\n\")}\n\nprivate theorem after_stopped (s : Frame) (hs : s ∈ afterSeven) :\n    StopCertificate s := by\n  simp only [afterSeven,List.mem_cons,List.not_mem_nil,or_false] at hs\n  rcases hs with ${cases(data.post_frames.length)} <;> subst s\n${data.stop_context_indices.map(i=>\"  · exact stop_certificate_\"+i).join(\"\\n\")}\n\nprivate theorem stopped_has_no_next (wanted : Nat) (s t : Frame)\n    (hs : StopCertificate s) (hn : Next 8 wanted s t) : False := by\n  obtain ⟨a,br,bx,byy,bz,bw,bu,z4,z3,z2,z1,hstep⟩ := hn\n  have hu := hs a br bx byy bz\n  by_cases hg : Guard s a.val br.val\n  · simp only [if_pos hg] at hu\n    have hbad : (none : Option Frame) = some t := by\n      simpa only [Actual196AZeroTenClockGapBound.step,if_pos hg,\n        Actual196AZeroTaggedClock.step,hu] using hstep\n    cases hbad\n  · have hbad : (none : Option Frame) = some t := by\n      simpa only [Actual196AZeroTenClockGapBound.step,if_neg hg] using hstep\n    cases hbad\n\nprivate theorem no_gap_three_path (f : Nat → Frame)\n    (wanted7 wanted8 : Nat) (h0 : f 0 = initial)\n    (hnines : ∀ n, n < 5 → Next (n+1) 9 (f n) (f (n+1)))\n    (hreturn : Next 6 16 (f 5) (f 6))\n    (hseven : Next 7 wanted7 (f 6) (f 7))\n    (height : Next 8 wanted8 (f 7) (f 8)) : False := by\n  have hmem : ∀ n, n ≤ 5 → f n ∈ level n := by\n    intro n\n    induction n with\n    | zero =>\n        intro _hn\n        simpa only [h0] using\n          (show initial ∈ level 0 from by decide +kernel)\n    | succ n ih =>\n        intro hn\n        exact ten_next_mem n (by omega) (f n) (f (n+1))\n          (ih (by omega)) (hnines n (by omega))\n  have hsix : f 6 = returnFrame :=\n    return_is_unique (f 5) (f 6) (hmem 5 (by decide)) hreturn\n  have hseven' : Next 7 wanted7 returnFrame (f 7) := by\n    simpa only [hsix] using hseven\n  have hw : wanted7 ≤ 18 :=\n    next_output_bounded 7 wanted7 returnFrame (f 7) hseven'\n  have hpost : f 7 ∈ afterSeven :=\n    ten_certificate_mem 7 wanted7 returnFrame (f 7) afterSeven\n      (after_certificate wanted7 hw) hseven'\n  exact stopped_has_no_next wanted8 (f 7) (f 8)\n    (after_stopped (f 7) hpost) height\n\n/-- No output restriction is placed on the two columns after the return. -/\ntheorem ten_rows_no_gap_three (L : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r) (hL : 12 ≤ L)\n    (hnines : ∀ i, 1 ≤ i → i ≤ 5 → p i = 9)\n    (hreturn : p 6 = 16) : False := by\n  apply no_gap_three_path\n    (fun n => physicalFrame L (n+1) v1 v2 v3 v4 u w z y x r)\n    (p 7) (p 8)\n  · exact ten_physical_initial L p v1 v2 v3 v4 u w z y x r h\n  · intro n hn\n    exact ten_physical_next 9 L (n+1) p v1 v2 v3 v4 u w z y x r h\n      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))\n  · exact ten_physical_next 16 L 6 p v1 v2 v3 v4 u w z y x r h\n      (by decide) (by omega) hreturn\n  · exact ten_physical_next (p 7) L 7 p v1 v2 v3 v4 u w z y x r h\n      (by decide) (by omega) rfl\n  · exact ten_physical_next (p 8) L 8 p v1 v2 v3 v4 u w z y x r h\n      (by decide) (by omega) rfl\n\n/-- The finite contradiction retains the exact same actual nine-row history. -/\ntheorem joined_tag_zero_gap_three_impossible (t L : Nat)\n    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)\n    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0\n      d e1 e2 e3 e4 e5 e6 e7 e8 e9)\n    (ht : 10 ≤ t) (hL : 12 ≤ L)\n    (hhead : columnSum d L 0 = 16)\n    (hnines : ∀ i, 1 ≤ i → i ≤ 5 → columnSum d L i = 9)\n    (hreturn : columnSum d L 6 = 16) : False := by\n  obtain ⟨e10,_hcan10,hrows⟩ := joined_tag_zero_ten_rows t L\n    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead\n  exact ten_rows_no_gap_three L (columnSum d L)\n    (columnSum e1 L) (columnSum e2 L) (columnSum e3 L)\n    (columnSum e4 L) (columnSum e5 (L-1))\n    (columnSum e6 (L-2)) (columnSum e7 (L-2))\n    (columnSum e8 (L-2)) (columnSum e9 (L-2))\n    (columnSum e10 (L-3)) hrows hL hnines hreturn\n\n/-- This sharpens the prior tag0 bound using the same actual witnesses. -/\ntheorem joined_tag_zero_gap_le_two (t L m : Nat)\n    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)\n    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0\n      d e1 e2 e3 e4 e5 e6 e7 e8 e9)\n    (ht : 10 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+7 ≤ L)\n    (hhead : columnSum d L 0 = 16)\n    (hnines : ∀ i, 1 ≤ i → i < m+3 → columnSum d L i = 9)\n    (htail : columnSum d L (m+3) = 16) : m ≤ 2 := by\n  have hbound := joined_tag_zero_gap_le_three t L m\n    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht hm hwide hhead hnines htail\n  apply Classical.byContradiction\n  intro hnot\n  have hm3 : m = 3 := by omega\n  subst m\n  exact joined_tag_zero_gap_three_impossible t L\n    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead\n    (fun i hi hi5 => hnines i hi (by omega))\n    (by simpa only [Nat.reduceAdd] using htail)\n\n#print axioms ten_rows_no_gap_three\n#print axioms joined_tag_zero_gap_three_impossible\n#print axioms joined_tag_zero_gap_le_two\n\nend Actual196AZeroTagZeroGapThreeExclusion\n`;\n}",
  "package_checker": "function gapThreePackage(ctx,pinOf,extract){\n const checks=[],check=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw Error(name);},clean=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),same=(a,b)=>[\"blob\",\"sha256\",\"bytes\"].every(k=>a[k]===b[k]);\n for(const[k,v]of Object.entries(ctx.texts))check(\"exact_text_\"+k,same(pinOf(v.raw),v.pin),clean(v.pin));\n const raw=ctx.texts.source.raw,fd=JSON.parse(ctx.texts.finite.raw);\n check(\"generated_source_exact\",ctx.rebuilt_source===raw);\n check(\"finite_data_all_pass\",fd.all_pass&&fd.checks.every(x=>x.pass));\n checks.push(...fd.checks.map(c=>({...c,name:\"finite_\"+c.name})));\n const imports=raw.split(\"\\n\").filter(x=>x.startsWith(\"import \")).map(x=>x.slice(7)),prints=raw.split(\"\\n\").filter(x=>x.startsWith(\"#print axioms \")).map(x=>x.slice(14));\n check(\"one_exact_import\",JSON.stringify(imports)==='[\"P196.Actual196AZeroTenClockGapBound\"]');\n check(\"three_exact_prints\",JSON.stringify(prints)==='[\"ten_rows_no_gap_three\",\"joined_tag_zero_gap_three_impossible\",\"joined_tag_zero_gap_le_two\"]');\n check(\"source_guard_clear\",!/\\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\\b/.test(raw));\n check(\"no_execution_in_source\",!/\\bIO\\.Process\\b|#eval|#reduce/.test(raw));\n check(\"explicit_options\",raw.includes(\"set_option autoImplicit false\\nset_option Elab.async false\\nset_option maxRecDepth 100000\\nset_option maxHeartbeats 4000000\"));\n check(\"unique_return_and_twenty_post\",fd.totals.return_frames===1&&new Set(fd.post_frames.map(JSON.stringify)).size===20);\n check(\"unrestricted_columns\",raw.includes(\"(wanted7 wanted8 : Nat)\")&&raw.includes(\"(p 7) (p 8)\")&&!/\\bp [78] = (?:0|9)\\b/.test(raw));\n check(\"physical_last_index\",raw.includes(\"(hL : 12 ≤ L)\")&&raw.includes(\"ten_physical_next (p 8) L 8\"));\n check(\"shared_selector_once\",raw.split(\"joined_tag_zero_ten_rows\").length===2&&!raw.includes(\"previous_columns\"));\n check(\"same_e10_columns\",raw.includes(\"(columnSum e10 (L-3)) hrows\")&&raw.includes(\"d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht\"));\n const certs=[...raw.matchAll(/^private theorem ((?:return_certificate_|after_certificate_|stop_certificate_)\\d+) :/gm)].map(x=>x[1]);\n check(\"23_closed_certificates\",certs.length===23);\n for(const n of certs)check(\"closed_\"+n,extract(raw,n).text.endsWith(\":= by\\n  decide +kernel\"));\n check(\"nineteen_emitted_values\",Array.from({length:19},(_,i)=>raw.includes(\"wanted = \"+i)).every(Boolean)&&raw.includes(\"have hw : wanted7 ≤ 18\"));\n const declarations=[...raw.matchAll(/^(private )?(theorem|def) ([A-Za-z_]\\w*)/gm)].map(m=>{const d=extract(raw,m[3],m.index),h=d.text.slice(0,d.text.indexOf(\":=\")).trimEnd();return{name:m[3],kind:m[2],private:!!m[1],start_character:d.start,end_character:d.end,header:h,header_pin:clean(pinOf(h)),declaration_pin:clean(pinOf(d.text))};});\n check(\"36_declarations_33theorems_3defs\",declarations.length===36&&declarations.filter(d=>d.kind===\"theorem\").length===33&&declarations.filter(d=>d.kind===\"def\").length===3);\n for(const d of declarations)check(\"declaration_\"+d.name,same(pinOf(raw.slice(d.start_character,d.end_character)),d.declaration_pin));\n const entries=[];\n for(const r of ctx.api_requests){\n  const b=ctx.bodies[r.blob];let d;if(r.literal){const start=b.indexOf(r.literal);check(\"unique_API_\"+r.name,start>=0&&b.indexOf(r.literal,start+1)<0);d={start,end:start+r.literal.length,text:r.literal};}else d=extract(b,r.declaration);\n  check(\"API_\"+r.name,b.slice(d.start,d.end)===d.text);\n  entries.push({name:r.name,source:clean(pinOf(b)),start_character:d.start,end_character:d.end,start_byte:pinOf(b.slice(0,d.start)).bytes,end_byte:pinOf(b.slice(0,d.end)).bytes,excerpt:d.text,excerpt_pin:clean(pinOf(d.text)),scope:r.scope||\"DIRECT_SOURCE_OR_PHYSICAL_CONTRACT\"});\n }\n const bodies=[...new Map(entries.map(e=>[e.source.blob,e.source])).values()];\n for(const p of bodies)check(\"full_API_body_\"+p.blob,same(pinOf(ctx.bodies[p.blob]),p),p);\n const api={schema:\"p196.actual196-a0-tag0-gap3.exact-APIs.v1\",source:ctx.texts.source.pin,entries,full_source_bodies:bodies,standard_library:\"Unchanged Lean4.19 core tactics and Nat.reduceAdd; exact inherited List membership declarations are included.\",shared_selector_Root292:ctx.texts.selector_review.pin};\n const base=JSON.parse(ctx.texts.closure.raw),closure=JSON.parse(JSON.stringify(base)),module=\"P196.Actual196AZeroTagZeroGapThreeExclusion\";\n closure.module=module;closure.nodes.push({module,source:ctx.texts.source.pin,imports,status:\"AUTHOR_CHECKED_INDEPENDENT_REVIEW_AND_STRICT_PENDING\"});closure.edges.push([module,imports[0]]);closure.order.push(module);closure.total++;closure.pending_count++;closure.previous_closure=ctx.texts.closure.pin;\n closure.authority_note=\"All142 parent nodes and239 edges are retained exactly. Only the new pending module and its one project edge are appended. The137 accepted nodes remain unchanged; no accepted object is decoded or rebuilt.\";\n closure.current_binding={source:ctx.texts.source.pin,TenClock:ctx.texts.selector.pin,selector_Root292:ctx.texts.selector_review.pin,Ten1084:ctx.texts.ten1084.pin,aliases_Root17:ctx.texts.alias_review.pin,EarlierClock71:ctx.texts.earlier_review.pin,SixClock176:ctx.texts.six_review.pin,Tagged1926:ctx.texts.tagged_review.pin};\n check(\"closure143_137_6\",closure.nodes.length===143&&closure.total===143&&closure.accepted_count===137&&closure.pending_count===6);\n check(\"inherited_edges_exact\",JSON.stringify(closure.edges.slice(0,-1))===JSON.stringify(base.edges));\n for(let i=0;i<base.nodes.length;i++)check(\"inherited_node_\"+base.nodes[i].module,JSON.stringify(closure.nodes[i])===JSON.stringify(base.nodes[i]));\n const pos=Object.fromEntries(closure.order.map((m,i)=>[m,i])),names=new Set(closure.nodes.map(n=>n.module));\n check(\"topology_closed_ordered\",closure.edges.every(([a,b])=>names.has(a)&&(b===\"Std\"||names.has(b)&&pos[b]<pos[a])));\n check(\"235project5Std\",closure.edges.filter(e=>e[1]!==\"Std\").length===235&&closure.edges.filter(e=>e[1]===\"Std\").length===5);\n const manual=[\n [\"reuse\",\"The original level0 through level5 and their induction are reused unchanged; the new finite argument starts at return16 in column6.\"],\n [\"domains\",\"The oldest coefficient is Fin19 and every row carry is Fin2, exactly matching Next. Certificate pruning uses the unchanged upperStep/lowerStep definitions.\"],\n [\"unrestricted_output\",\"A successful lower step emits a sum of two residues modulo10, hence at most18. All nineteen outputs are covered; no post-return0/9 restriction is assumed.\"],\n [\"upper_contradiction\",\"All twenty post frames have one of two upper four-row contexts. Both forbid any upperStep at8, independently of the six lower carries and output.\"],\n [\"physical_path\",\"physicalFrame at consecutive n+1 indices uses the same eleven row functions. Every transition is the exact ten_physical_next API; width12 keeps index8 below L-3.\"],\n [\"canonical_selector\",\"The sole shared selector returns genuine e10 at t-10,widthL-3. The original d and nine witnesses are passed without replacement.\"],\n [\"refined_bound\",\"The previous joined bound m<=3 is reused. With m>2, m=3 and L>=13; the new contradiction gives m<=2 under the same hypotheses.\"],\n [\"limits\",\"This source does not derive an unrestricted decimal196 result, perform a gap1/gap2 search, or claim compilation. All original source bytes remain immutable.\"]\n ].map(([name,disposition])=>({name,disposition}));\n const finite_inputs={closed_certificates:23,upper_inputs:fd.return_certificates.reduce((n,x)=>n+x.stats.upper_inputs,0)+fd.post_certificates.reduce((n,x)=>n+x.stats.upper_inputs,0)+fd.stop_contexts.reduce((n,x)=>n+x.stats.upper_inputs,0),lower_inputs:fd.return_certificates.reduce((n,x)=>n+x.stats.lower_inputs,0)+fd.post_certificates.reduce((n,x)=>n+x.stats.lower_inputs,0),full_combinations_represented:21*19*1024+2*19*16};\n const audit={schema:\"p196.actual196-a0-tag0-gap3.author-audit.v1\",status:\"AUTHOR_DATA_AND_SOURCE_PASS_INDEPENDENT_REVIEW_STRICT_PENDING\",source:ctx.texts.source.pin,checks,data_checks:checks.length,manual_dispositions:manual,manual_count:manual.length,all_pass:checks.every(x=>x.pass),declarations,counts:{declarations:36,theorems:33,definitions:3,prints:3,certificates:23,API_entries:entries.length,API_bodies:bodies.length,closure_nodes:143,accepted_nodes:137,pending_nodes:6},finite_inputs,initializer_metadata_corrigendum:ctx.texts.initializer_corrigendum.pin,execution:{native:0,Lean:0,project_helper:0,accepted_binary_decode:0,proof_replay:0,activation:0}};\n return{api,closure,audit};\n}",
  "declaration_extractor": "function extractDecl(raw,name,expectedStart){const safe=name.replace(/[.*+?^${}()|[\\]\\\\]/g,\"\\\\$&\");const re=new RegExp(\"^(?:(?:private|protected|noncomputable) )?(?:theorem|def|abbrev|structure) \"+safe+\"\\\\b\",\"gm\");const matches=[...raw.matchAll(re)].filter(m=>expectedStart===undefined||m.index===expectedStart);if(matches.length!==1)throw Error(\"Declaration ambiguous \"+name+\" \"+matches.length);const start=matches[0].index;const next=/^(?:(?:private|protected|noncomputable) )?(?:theorem|def|abbrev|structure|inductive)\\b|^(?:namespace|end|#print|set_option)\\b/gm;next.lastIndex=start+matches[0][0].length;const m=next.exec(raw);let end=m?m.index:raw.length;const comment=raw.lastIndexOf(\"\\n/--\",end);if(comment>start&&raw.slice(comment,end).includes(\"-/\"))end=comment+1;while(end>start&&/\\s/.test(raw[end-1]))end--;return {start,end,text:raw.slice(start,end)};}",
  "pin_function_dependency": "Use the existing exact UTF8/SHA1/SHA256 pin function; no change to hashing implementations.",
  "input_pins": {
    "source": {
      "blob": "e922e36cf01d18fe699872ee56aa8487efa3f4ba",
      "sha256": "b1fd9181d58f1583b0b273f7d099a93b43e8c71b1778679d5522d394fc030160",
      "bytes": 14251
    },
    "finite": {
      "blob": "1469fc034515cc97d196cbfd9b83bc0e4dfd17a5",
      "sha256": "f6207241b4ee07deb3921e130299e26cd103678805d81f684aadf899d1bfe253",
      "bytes": 74697
    },
    "selector": {
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "sha256": "48b660da0fa1e1ce6499a5f9a22cb6429d4a380f9228e85276f33fa335647ad5",
      "bytes": 28239
    },
    "selector_review": {
      "blob": "c78ebea4266860ca4b16867e8b646799f05e7937",
      "sha256": "fff765a58935fd385ca69b415e98cefe4ced07caad2395dc7f638f3a8ff18011",
      "bytes": 2593
    },
    "closure": {
      "blob": "8e3b9910c3a4c60c1a60b52d1ebf5ec539a514ae",
      "sha256": "b12d577d0224d3f604d9da47707b0ac8dece7881d708c4d13f8735513780c4c5",
      "bytes": 99618
    },
    "ten1084": {
      "blob": "1ee47e50d216748ad13fdec0593dada642c50828",
      "sha256": "0ea2c848ed20ff9bb36a51498b7a1bf69327910dde065472c9d828baa30101a9",
      "bytes": 14278
    },
    "alias_review": {
      "blob": "3a1ca9898544867eaf4e8580e0e967d3fc374bef",
      "sha256": "535b0d0f964f8561d321472a516c5cabfb6c8dd1d59d0c6c94c232e1ce3ed988",
      "bytes": 2879
    },
    "earlier_review": {
      "blob": "4e5f37bfe7d52c2ffe86e0414b27b6b941d6f690",
      "sha256": "2e0b71689e8ec178ce90df9716b970d2b9890518d40f5f5048369b30a9967525",
      "bytes": 2573
    },
    "six_review": {
      "blob": "1525ddda93a36bb5836ffa056de504ddafad9087",
      "sha256": "88e5655b503677bcfb9612571e4c6d0dc88eba08703e8fd9d43609dacdb39d2c",
      "bytes": 2064
    },
    "tagged_review": {
      "blob": "b9176887254dd67058d81cb47450589505914533",
      "sha256": "00ba336610e30c32053834bab3b1f5abed90991c9d3c2ea480f966ef4c56e7c5",
      "bytes": 12829
    },
    "initializer_corrigendum": {
      "blob": "7518865ad5c4c4577fb596720cebee573869bb7e",
      "sha256": "be59b5bc9e75dbdb4e3a81754bf544ea98435209123bf5f7fc86f3ea7dc37018",
      "bytes": 3202
    }
  },
  "API_requests": [
    {
      "name": "Actual196AZeroTenClockGapBound.Frame",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "Frame"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.Guard",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "Guard"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.step",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "step"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.Next",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "Next"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.Certificate",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "Certificate"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.initial",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "initial"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.level",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "level"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.TenRows",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "TenRows"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.physicalFrame",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "physicalFrame"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.ten_certificate_mem",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "ten_certificate_mem"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.ten_next_mem",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "ten_next_mem"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.ten_physical_initial",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "ten_physical_initial"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.ten_physical_next",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "ten_physical_next"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.joined_tag_zero_ten_rows",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "joined_tag_zero_ten_rows"
    },
    {
      "name": "Actual196AZeroTenClockGapBound.joined_tag_zero_gap_le_three",
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "declaration": "joined_tag_zero_gap_le_three"
    },
    {
      "name": "Actual196AZeroTaggedClock.UpperFrame",
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "declaration": "UpperFrame"
    },
    {
      "name": "Actual196AZeroTaggedClock.Frame",
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "declaration": "Frame"
    },
    {
      "name": "Actual196AZeroTaggedClock.upperStep",
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "declaration": "upperStep"
    },
    {
      "name": "Actual196AZeroTaggedClock.step",
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "declaration": "step"
    },
    {
      "name": "Actual196AZeroTaggedClock.JoinedNine",
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "declaration": "JoinedNine"
    },
    {
      "name": "Actual196AZeroSixClockGapBound.Frame",
      "blob": "1d45a5238c7ba3237eb0077967f964efa7058f69",
      "declaration": "Frame"
    },
    {
      "name": "Actual196AZeroSixClockGapBound.step",
      "blob": "1d45a5238c7ba3237eb0077967f964efa7058f69",
      "declaration": "step"
    },
    {
      "name": "columnSum",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "declaration": "columnSum"
    },
    {
      "name": "List.not_mem_nil",
      "blob": "371fb0c02c2ffd8a52ac5eeba17a4f1a40ed32de",
      "literal": "@[simp] theorem not_mem_nil {a : α} : ¬ a ∈ [] := nofun",
      "scope": "INHERITED_EXACT_LEAN_LIST_BODY"
    },
    {
      "name": "List.mem_cons",
      "blob": "371fb0c02c2ffd8a52ac5eeba17a4f1a40ed32de",
      "literal": "@[simp] theorem mem_cons : a ∈ (b :: l) ↔ a = b ∨ a ∈ l :=\n  ⟨fun h => by cases h <;> simp [Membership.mem, *],\n   fun | Or.inl rfl => by constructor | Or.inr h => by constructor; assumption⟩",
      "scope": "INHERITED_EXACT_LEAN_LIST_BODY"
    }
  ],
  "source_initialization_correction": {
    "blob": "7518865ad5c4c4577fb596720cebee573869bb7e",
    "sha256": "be59b5bc9e75dbdb4e3a81754bf544ea98435209123bf5f7fc86f3ea7dc37018",
    "bytes": 3202
  }
}
