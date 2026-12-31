return function check(B){
"use strict";

function clean(s){let out="",i=0,depth=0,quoted=false;while(i<s.length){
 if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
 if(!quoted&&s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;continue;}
 if(!quoted&&s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
 if(s[i]==='"'&&(i===0||s[i-1]!=="\\"))quoted=!quoted;out+=s[i++];}if(depth)throw Error("Unclosed comment");return out;}
const norm=s=>clean(s).replace(/\s+/g,"");
const imports=s=>[...clean(s).matchAll(/^import[ \t]+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const prints=s=>[...clean(s).matchAll(/^#print axioms[ \t]+([A-Za-z0-9_.']+)/gm)].map(m=>m[1]);
function declarations(s){
 const c=clean(s), cmds=[...c.matchAll(/^(?:(private|protected)[ \t]+)?(theorem|lemma|def|abbrev|structure|inductive|class|instance|namespace|section|end|macro|syntax|open|attribute|set_option|import|#print)\b([^\n]*)/gm)], stack=[],rows=[];
 for(let j=0;j<cmds.length;j++){const x=cmds[j],k=x[2],tail=x[3].trim();
 if(k==="namespace"){stack.push({kind:k,name:tail.split(/\s+/)[0]});continue;}
 if(k==="section"){stack.push({kind:k,name:tail.split(/\s+/)[0]||""});continue;}
 if(k==="end"){stack.pop();continue;}
 if(!["theorem","lemma","def","abbrev","structure","inductive","class","instance"].includes(k))continue;
 const name=tail.split(/[\s(:]/)[0];if(!name)continue;let end=j+1<cmds.length?cmds[j+1].index:s.length;
 const sep=c.indexOf(":=",x.index),headerEnd=sep>=0&&sep<end?sep:end;
 rows.push({name,kind:k,private:x[1]==="private",namespace:stack.filter(z=>z.kind==="namespace").map(z=>z.name).join("."),start:x.index,end,text:s.slice(x.index,end),header:c.slice(x.index,headerEnd),bodyStart:headerEnd+2});
 }return rows;
}
const examples=s=>{const t=clean(s),starts=[...t.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((start,i)=>{let e=i+1<starts.length?starts[i+1]:t.length;const h=t.indexOf("\n#print",start);if(h>=0&&h<e)e=h;const v=t.slice(start,e),sep=v.indexOf(":=");if(sep<0)throw Error("Missing example body");return{header:v.slice(7,sep),body:v.slice(sep+2).trim(),whole:v};});};


const H=new Function(B.hash_helper)(),checks=[],details={};
const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinOK=(s,p)=>{const q=H.pin(s);return ["bytes","sha256","git_blob"].every(k=>p[k]===q[k]);};
const P=JSON.parse(B.plan),D=JSON.parse(B.provider_companion),AP=JSON.parse(B.api_inventory);
const basis=JSON.parse(B.core010_plan);
const pendingNames={
 core010:"P196.Direct196Overflow.BFourFourteenFourteenElevenReturn",
 late:"P196.Direct196Overflow.BFwdW3LateEightExclusions",
 two_small:"P196.Direct196Overflow.BTwoSixteenSmallThird",
 neutral:"P196.Direct196Overflow.BNeutralNineOneZero",
 low_fifth:"P196.Direct196Overflow.BFiveTwelveLowFifthObstruction"
};
const target=P.targets[0],ns=target.module.replace(/^P196\./,""),allSources={...D.provider_sources,[target.module]:B.source};
for(const [k,m]of Object.entries(pendingNames))allSources[m]=B[k+"_source"];
const expectedPins={
 source:"6198f7a31c566e631eb5e7cf1077187e21d07155",
 audit:"8cf0d92bbff5772baab2c738f051aaa0c1f7e6a7",
 plan:"854dcfc27870b85e1b6a502f99f7e4f8948897d8",
 provider_companion:"80effdab3f974b48a25b2ebcb4b73bf6922b77de",
 hash_helper:"7d7b238906d71611d127b26f82e32e94647fed9b",
 core010_source:"eb92cfafbfb2e99552d787626aea5707f809ad0d",
 core010_audit:"4cda75ee5b6ffb18d9e9ba604d0fee8206894413",
 core010_plan:"b55b44a2df731328af428d9ccc06e688251b27d0",
 late_source:"355143fb187ed2f2dea878b3986fbcef904c6548",
 late_audit:"63a8130cfb8a03a8c821c63d08d33b157c63c6fb",
 late_plan:"a48f8d0f522a203da36bdf24590665e51ae4bf02",
 two_small_source:"25dfc298d2739d177638908b9dcd599709498be4",
 two_small_audit:"4bd729a00b44fd86291117e272700621dd031c4d",
 two_small_plan:"78b4868b534d3e0d0e0102ee7abad2ffd2760507",
 neutral_source:"663ff3cff604ceaaabe32fbde74ac676c34bfea6",
 neutral_audit:"206a6974d5edea89f596cd276b8e76e07f97cd12",
 neutral_plan:"4443f8d532e825f0c99f30c353b88385499580f1",
 low_fifth_source:"8b3ee1a1373347bfa5ebccd7554e231b2bba1514",
 low_fifth_audit:"99ad97c9ae47a585a88ebf1bee660384e570e5a3",
 low_fifth_plan:"c0e7281f9ef265f23facd115e1358c68922dc52f",
 arithmetic:"ec79bf381077c2df17a94b943067272f867c01be"
};
for(const [key,pin]of Object.entries(expectedPins))add("identity."+key,H.pin(B[key]).git_blob===pin,H.pin(B[key]));
add("scope.pending_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_proof_replays===0&&P.object_reads===0&&P.ref_actions===0);
add("scope.fixed_counts",P.accepted_provider_count===136&&P.pending_provider_count===5&&P.target_count===1&&P.node_count===142&&P.project_import_edges===217);
add("scope.literal_basis",pinOK(B.core010_plan,P.literal_provider_basis));
const providerNames=Object.keys(P.providers);
add("providers.exact_parent_set",same(providerNames.slice().sort(),Object.keys(basis.providers).sort()));
add("providers.exact_companion_set",same(providerNames.slice().sort(),Object.keys(D.provider_sources).sort()));
for(const m of providerNames){const r=P.providers[m],s=D.provider_sources[m];
 add("provider.whole_row."+m,same(r,basis.providers[m]));
 add("provider.source."+m,pinOK(s,r.source));
 add("provider.imports."+m,same(imports(s),r.imports)&&same(imports(s),P.graph[m]));
 add("provider.original_object_metadata."+m,!!r.object&&typeof r.object.sha256==="string"&&same(r.object,basis.providers[m].object));}
for(const [k,m]of Object.entries(pendingNames)){const row=P.pending_providers[m],old=JSON.parse(B[k+"_plan"]),original=(old.targets||[old.target]).find(x=>x.module===m);
 add("pending.source_audit."+k,pinOK(B[k+"_source"],row.source)&&pinOK(B[k+"_audit"],row.audit));
 add("pending.plan_origin."+k,pinOK(B[k+"_plan"],row.source_plan)&&pinOK(B[k+"_plan"],P.parent_plan_origins[m]));
 add("pending.whole_original_target."+k,same(row.original_row,original));
 add("pending.original_contract."+k,Object.keys(original).filter(x=>x!=="status").every(x=>same(row[x],original[x])));
 add("pending.no_acceptance."+k,row.status==="SOURCE_ONLY_UNCOMPILED"&&!row.object&&!row.accepted);
 add("pending.imports."+k,same(imports(B[k+"_source"]),row.imports)&&same(row.imports,P.graph[m]));
 for(const [m2,r]of Object.entries(old.providers))add("pending.literal_shared_provider."+k+"."+m2,same(r,P.providers[m2]));}
const known=new Set(Object.keys(P.graph)),edges=[],standard=new Set();
for(const m of known){add("graph.actual_body."+m,typeof allSources[m]==="string"&&same(imports(allSources[m]),P.graph[m]));
 for(const dep of P.graph[m])if(dep.startsWith("P196.")){edges.push([m,dep]);add("graph.closed."+m+"->"+dep,known.has(dep));}else standard.add(dep);}
add("graph.scope",known.size===142&&edges.length===217&&same([...standard].sort(),["Lean","Std"])&&same(P.standard_roots.slice().sort(),["Lean","Std"]));
const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
add("graph.topology_unique",P.topological_order.length===142&&new Set(P.topological_order).size===142&&same(P.topological_order.slice().sort(),[...known].sort()));
add("graph.topology_order",edges.every(([m,d])=>pos[d]<pos[m]));
const visited=new Set();function walk(m){if(visited.has(m))return;visited.add(m);for(const d of P.graph[m])if(known.has(d))walk(d);}walk(target.module);
add("graph.minimal_singleton",same([...visited].sort(),[...known].sort()));
add("target.exact_bytes",pinOK(B.source,target.source)&&pinOK(B.audit,target.audit));
add("target.imports",same(imports(B.source),target.imports)&&same(imports(B.audit),[target.module]));
const ds=declarations(B.source),pubs=ds.filter(d=>!d.private),ex=examples(B.audit);
add("target.public_scope",pubs.length===2&&same(pubs.map(d=>[d.kind,d.name]),[
 ["def","FourFourteenFourteenFifteenElevenLateEarlierAt"],
 ["theorem","actual_four_fourteen_fourteen_fifteen_eleven_late_history"]]));
add("target.complete_endpoints",same(pubs.filter(x=>x.kind==="theorem").map(x=>ns+"."+x.name),target.theorem_endpoints)&&same(pubs.filter(x=>x.kind==="def").map(x=>ns+"."+x.name),target.definition_endpoints)&&target.full_theorem_count===1&&target.definition_count===1);
add("target.audit_examples",ex.length===2);
const theorem=pubs.find(x=>x.kind==="theorem"),predicate=pubs.find(x=>x.kind==="def");
const fullHeader=theorem.header.replace(/^theorem\s+\w+/,""),auditHeader=ex[0].header.replace(new RegExp("_root_\\."+ns.replace(/\./g,"\\.")+"\\.","g"),"");
add("audit.full_theorem_type",norm(fullHeader)===norm(auditHeader),{source:fullHeader.trim(),audit:ex[0].header.trim()});
add("audit.full_application",norm(ex[0].body)===norm("_root_."+target.theorem_endpoints[0]+" t L d room late can head"));
const predBody=clean(B.source).slice(predicate.bodyStart,theorem.start).trim(),bodyEq=ex[1].header.indexOf("=");
const predAudit=ex[1].header.slice(bodyEq+1).trim();
add("audit.predicate_signature",norm(predicate.header.replace(/^def\s+\w+/,""))===norm("(t L : Nat) (d : Nat → Nat) : Prop"));
add("audit.literal_complete_predicate",predAudit.startsWith("(")&&predAudit.endsWith(")")&&norm(predBody)===norm(predAudit.slice(1,-1)));
add("audit.predicate_rfl",ex[1].body==="rfl");
add("audit.predicate_application",norm(ex[1].header.slice(0,bodyEq))===norm("(t L : Nat) (d : Nat → Nat) : _root_."+target.definition_endpoints[0]+" t L d"));
for(const [label,s]of [["source",B.source],["audit",B.audit]]){
 add("queries."+label,same(prints(s),[...target.theorem_endpoints,...target.definition_endpoints]));
 add("options."+label,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 add("checked_terms_only."+label,!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|extern|implemented_by)\b/.test(clean(s).replace(/^#print axioms.*$/gm,"")));}
details.public_contract={full_theorems:1,predicates:1,source_type:fullHeader.trim(),predicate_body_pin:H.pin(predBody)};


const macros={
 reuse110Ten:["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
 reuse110Nine:["P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"],
 reuse110Core:["P196.Direct196Overflow.BFourFourteenFourteenElevenReturn","Direct196Overflow.BFourFourteenFourteenElevenReturn"]
};
for(const [macro,[m,space]]of Object.entries(macros)){
 const start=B.source.indexOf('macro "'+macro+'["'),end=B.source.indexOf("\n\n",start),block=B.source.slice(start,end);
 add("macro.exact_binding."+macro,start>=0&&block.includes("let supplier := "+String.fromCharCode(96)+m)&&block.includes("let space := "+String.fromCharCode(96)+space)&&block.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 const names=[...new Set([...clean(B.source).matchAll(new RegExp("\\b"+macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]))];
 for(const name of names)add("macro.used_private_declaration."+macro+"."+name,AP.declarations.some(r=>r.module===m&&r.namespace===space&&r.name===name&&r.private));
}
for(const r of AP.declarations){
 const s=allSources[r.module],found=declarations(s).find(d=>d.name===r.name&&d.namespace===r.namespace);
 add("api.complete_source."+r.module+"."+r.namespace+"."+r.name,pinOK(s,r.source));
 add("api.literal_declaration."+r.module+"."+r.namespace+"."+r.name,s.slice(r.start,r.end)===r.text&&pinOK(r.text,r.declaration_pin));
 add("api.exact_scope."+r.module+"."+r.namespace+"."+r.name,!!found&&found.start===r.start&&found.end===r.end&&found.private===r.private);
 add("api.original_qualification."+r.module+"."+r.name,r.new_proof_credit===0&&r.supplier_status===(P.pending_providers[r.module]?"SOURCE_ONLY_UNCOMPILED_PENDING":"INHERITED_ACCEPTED_WITH_ORIGINAL_QUALIFICATIONS"));
}
add("api.total",AP.declarations.length===38);
const fields=JSON.parse(B.fields),q=norm(predBody),src=norm(B.source);
add("history.exact_input_row",q.includes(norm("Canonical (orbit 196 t) d L ∧ wordPrefix (columnSum d L) 5=[4,14,14,15,11] ∧ 102≤t ∧ 11≤L")));
add("history.same_three_witnesses",q.includes(norm("∃ (y z s : Nat → Nat) (K R N : Nat),")));
add("history.all_77_fields",fields.length===77&&q.endsWith(norm(fields.map(x=>x.term).join(" ∧ "))));
const initial="  exact ⟨can,head,late,by omega,y,z,s,K,R,N,\n    ";
const expectedCtor=initial+fields.map(x=>x.proof).join(",")+"⟩";
add("history.constructor_all_fields",B.source.includes(expectedCtor));
const rowSpecs=[
 {w:"K",d:"y",clock:"t-1",out:"L",nextD:"d",nextW:"L",width:"K=L",time:"101≤t-1",mode:0,head:[2,7,7,7,15],low:[0,0,0,0,1],far:[0,0,0,1,1],delay:[-1,-1,-1,-1,-1]},
 {w:"R",d:"z",clock:"t-2",out:"K",nextD:"y",nextW:"K",width:"R+1=K",time:"100≤t-2",mode:1,head:[11,5,2,5,9],low:[1,0,0,0,0],far:[0,0,0,1,1],delay:[1,5,2,6,0]},
 {w:"N",d:"s",clock:"t-3",out:"R",nextD:"z",nextW:"R",width:"N=R",time:"99≤t-3",mode:0,head:[5,12,10,12,9],low:[0,1,1,1,1],far:[1,1,1,0,0],delay:[-1,-1,-1,-1,-1]}
];
for(const r of rowSpecs){const c="(columnSum "+r.d+" "+r.w+")";
 add("history.canonical_clock."+r.d,q.includes(norm("Canonical (orbit 196 ("+r.clock+")) "+r.d+" "+r.w)));
 add("history.admissibility."+r.d,q.includes(norm("Admissible "+r.w+" "+c)));
 add("history.width."+r.d,q.includes(norm(r.width))&&q.includes(norm(r.time)));
 add("history.whole_map."+r.d,q.includes(norm("(∀ i,i<"+r.out+" → nextColumns "+c+" "+r.w+" i=columnSum "+r.nextD+" "+r.nextW+" i)")));
 add("history.mode_and_next_width."+r.d,q.includes(norm("carry "+c+" "+r.w+"="+r.mode))&&q.includes(norm("nextWidth "+c+" "+r.w+"="+r.out)));
 add("history.exact_head."+r.d,q.includes(norm("wordPrefix "+c+" 5=["+r.head.join(",")+"]")));
 for(let i=1;i<=5;i++){
  add("history.low_carry."+r.d+"."+i,q.includes(norm("carry "+c+" "+i+"="+r.low[i-1])));
  add("history.far_carry."+r.d+"."+i,q.includes(norm("carry "+c+" ("+r.w+"-"+i+")="+r.far[i-1])));
  add("history.physical_cut."+r.d+"."+i,q.includes(norm("actualState "+r.w+" "+c+" "+i+"=⟨"+[r.mode,r.low[i-1],r.far[i-1],r.delay[i-1],"true"].join(",")+"⟩")));
 }
 add("history.actual_terminal_carry."+r.d,q.includes(norm("SevenColumn.carry (columnSum "+r.d+" "+r.w+" 4) (carry "+c+" ("+r.w+"-5))=carry "+c+" ("+r.w+"-4)")));
}
add("history.raw_ng_y",q.includes(norm("NoOverflow [4,14,14,15,11] (wordPrefix (columnSum y K) 5) 0 0")));
add("history.raw_g_z",q.includes(norm("OverflowTail [7,7,7,15] (segment (columnSum z R) 1 4) 11 1 1")));
add("history.raw_ng_s",q.includes(norm("NoOverflow [11,5,2,5,9] (wordPrefix (columnSum s N) 5) 0 0")));
add("history.no_terminal_exclusion_claim",!/\bFalse\b/.test(predicate.header+predBody+theorem.header));
add("history.minimum_entrance_only",norm(fullHeader)===norm("(t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 102≤t) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,15,11]) : FourFourteenFourteenFifteenElevenLateEarlierAt t L d"));
add("proof.first_actual_predecessor",src.includes(norm("ZeroGapASecondActual.previous_columns t L d (by omega) can")));
add("proof.first_ng_uses_generic_existing_mode",src.includes(norm("short_forward_nongrowing 4 [14,14,15,11] (by decide) (by decide) (reuse110Core[growing_four_fourteen_impossible] [14,15,11]) qY K adY roomY imageY")));
add("proof.same_actual_growing_predecessor",src.includes(norm("reuse110Nine[actual_two_seven_seven_growing_predecessor] (t-1) K y (by omega) (by omega) canY head3Y")));
add("proof.late_guard_same_z",src.includes(norm("BFwdW3LateEightExclusions.actual_late_eight_prefixes_excluded (t-2) R z canZ (by omega)"))&&src.includes(norm("lateZ.1 (by simpa [a1,b0] using head3Z)"))&&src.includes(norm("lateZ.2.1 (by simpa [a1,b1] using head3Z)")));
add("proof.late_guard_threshold",102-2>=100&&101-2<100);
add("proof.last_actual_predecessor",src.includes(norm("ZeroGapASecondActual.previous_columns (t-2) R z (by omega) canZ")));
add("proof.last_ng_head_bound",src.includes(norm("forward_head_gt_ten_nongrowing qS N adS (by omega)")));
add("proof.neutral_both_cases",src.includes(norm("(q 4=4 ∧ carry q 5=0 ∧ carry q (N-5)=b) ∨ (b=0 ∧ q 4=9 ∧ carry q 5=1 ∧ carry q (N-5)=0)"))&&src.includes(norm("BNeutralNineOneZero.neutral_nine_one_zero_source_cases")));
add("proof.only_low_fifth_removed",src.includes(norm("BFiveTwelveLowFifthObstruction.actual_five_twelve_bad_low_fifth_impossible (t-3) N b s (by omega) bbit canS bad")));
add("proof.terminal_fifth_emission_retained",src.includes(norm("have rev4 : SevenColumn.carry (q 4) f=r := back 4 (by omega)"))&&src.includes(norm("have f1 : f=1 := by rw [q4,r1] at rev4 change (9+f)/10=1 at rev4 omega")));
add("proof.width_corners_explicit",src.includes(norm("R=5 ∨ R=6 ∨ R=7 ∨ R=8 ∨ R=9"))&&src.includes(norm("ad.2.2.2.2 4 (by decide) (by decide)")));
details.history={fields:77,rows:3,carry_equalities:30,physical_cuts:15,actual_terminal_equalities:3,raw_relations:3,clock_guard:102,derived_current_width:11,derived_older_width:10};


const carry=(x,b)=>Math.floor((x+b)/10),low=(x,b)=>(x+b)%10;
function ngRows(out){let rows=[{q:[],l:[],h:[],lo:0,hi:0}];for(const y of out){const next=[];
 for(const r of rows)for(let x=0;x<19;x++)for(let b=0;b<2;b++){const a=carry(x,r.lo);
 if(a<2&&r.hi===carry(x,b)&&y===low(x,r.lo)+low(x,b))next.push({q:[...r.q,x],l:[...r.l,a],h:[...r.h,b],lo:a,hi:b});}rows=next;}return rows.map(({q,l,h})=>({q,l,h}));}
function gRows(out){const rows=[];
 function walk(i,q,l,h,prev,lo,hi){if(i===out.length){for(let k=0;k<2;k++)if(carry(prev,k)===hi)rows.push({q,l,h:[...h,k]});return;}
 for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(carry(prev,z)===hi&&out[i]===low(x,lo)+low(prev,z))walk(i+1,[...q,x],[...l,carry(x,lo)],[...h,z],x,carry(x,lo),z);}
 for(let q0=1;q0<19;q0++)if(1+low(q0,0)===out[0])walk(1,[q0],[carry(q0,0)],[],q0,carry(q0,0),1);return rows;}
const first=ngRows([4,14,14,15,11]),middle=gRows([2,7,7,7,15]),last0=ngRows([11,5,2,5,9]),last1=ngRows([11,5,11,5,9]);
const expectedFirst=[{q:[2,7,7,7,15],l:[0,0,0,0,1],h:[0,0,0,1,1]}];
const expectedMiddle=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)expectedMiddle.push({q:[11,5+9*a,2+9*b,5,9],l:[1,a,b,0,0],h:[a,b,0,1,1]});
const expectedLast0=[{q:[5,12,10,12,4],l:[0,1,1,1,0],h:[1,1,1,0,0]},{q:[5,12,10,12,9],l:[0,1,1,1,1],h:[1,1,1,0,0]}];
const expectedLast1=[{q:[5,12,15,2,4],l:[0,1,1,0,0],h:[1,1,0,0,1]}];
const sort=x=>x.map(y=>JSON.stringify(y)).sort();
add("arithmetic.first_ng_unique",same(first,expectedFirst));
add("arithmetic.middle_all_four_bits",same(sort(middle),sort(expectedMiddle)));
add("arithmetic.last_b0_both_neutral_branches",same(sort(last0),sort(expectedLast0)));
add("arithmetic.last_b1_fifth_four",same(last1,expectedLast1));
const original=JSON.parse(B.arithmetic),ngProject=x=>x.map(r=>({q:r.q,l:r.l,h:r.h})),gProject=x=>x.map(r=>({q:r.q,l:r.l,h:r.far}));
add("arithmetic.original_checkpoint_ng",same(ngProject(original.first_ng),first)&&same(ngProject(original.last_ng_b0),last0)&&same(ngProject(original.last_ng_b1),last1));
add("arithmetic.original_checkpoint_g",same(sort(gProject(original.middle_g)),sort(middle)));
const allProfiles=[...first,...middle,...last0,...last1];
for(const [i,r]of allProfiles.entries()){
 add("arithmetic.scalar_domains."+i,r.q.every(x=>0<=x&&x<19)&&r.l.every(x=>x<2)&&r.h.every(x=>x<2));
 add("arithmetic.final_reverse_port."+i,carry(r.q[4],r.h[4])===r.h[3]);}
const surviving=[...last0,...last1].filter(r=>r.q[4]!==4);
add("arithmetic.low_fifth_elimination_retains_exact_survivor",same(surviving,[expectedLast0[1]]));
const finalG=middle.filter(r=>r.q[1]===5&&r.q[2]===2);
add("arithmetic.final_g_profile",same(finalG,[expectedMiddle[0]]));
for(const [i,r]of rowSpecs.entries()){const actual=i===0?first[0]:i===1?finalG[0]:surviving[0];
 add("arithmetic.public_ports."+r.d,same(actual.q,r.head)&&same(actual.l,r.low)&&same(actual.h,r.far));
 const delays=r.mode?r.head.map((x,j)=>low(x,r.far[j])):Array(5).fill(-1);
 add("arithmetic.public_cut_delays."+r.d,same(delays,r.delay));
 add("arithmetic.public_terminal."+r.d,carry(r.head[4],r.far[4])===r.far[3]);}
const widthCorners=[];
for(let R=5;R<=9;R++)for(let b=0;b<2;b++){
 const head=[11,5,2+9*b,5,9],sums=Array(R).fill(null),conflicts=[];
 for(let i=0;i<5;i++)for(const j of [i,R-1-i]){if(sums[j]!==null&&sums[j]!==head[i])conflicts.push({i,j,old:sums[j],next:head[i]});sums[j]=head[i];}
 const oddCenter=R%2===1&&sums[(R-1)/2]!==null&&sums[(R-1)/2]%2===1;
 widthCorners.push({R,b,reflection_conflict:conflicts.length>0,odd_center:oddCenter});
 add("width.corner."+R+"."+b,conflicts.length>0||oddCenter);
}
details.target_specific_arithmetic={first_ng:first,middle_g:middle,last_ng_b0:last0,last_ng_b1:last1,width_corners:widthCorners,qualification:"Target-specific finite original-cell arithmetic only. No accepted invariant/table regeneration, proof replay, or actual orbit occurrence is asserted."};
details.counts={accepted:136,pending:5,targets:1,nodes:142,project_edges:217,used_api_declarations:38,full_theorems:1,predicates:1};
const failures=checks.filter(x=>!x.pass);
return {schema:"p196.residual110.author_source_check.v1",status:failures.length?"AUTHOR_CHECK_FINDINGS":"PASS_AUTHOR_SOURCE_CHECK_NATIVE_PENDING",author:"/root/lean_environment",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,unresolved_findings:failures,results:checks,details,
qualification:"Author-side whole source/type/predicate/API/metadata checks and bounded target-specific arithmetic. The distinct whole-source peer is separate. No Lean elaboration, compiler, kernel, provider object access, accepted proof replay, or execution environment action.",
native_actions:0,accepted_proof_replays:0,object_reads:0,provider_restorations:0,host_actions:0,ref_actions:0};

};
