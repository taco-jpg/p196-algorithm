function reviewReturnedFourth(I,pin){
 const checks=[],C=(id,p,detail)=>checks.push({id,status:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit,O=I.originalSource,B=I.baseline,F=I.foundation,API=JSON.parse(I.api),P=JSON.parse(I.baselinePeer),D=JSON.parse(I.compatibility);
 const module="P196.Actual196NongrowthAdjacency.ReturnedFourthParentBitZero";
 const names=["actual196_row_cannot_have_ten_thirteen_six_returned_fourth_prefix","actual196_row_cannot_have_ten_thirteen_fifteen_returned_fourth_prefix","actual196_returned_fourth_affine_parent_first_bit_zero"],endpoints=names.map(n=>module+"."+n);
 const expected={source:[37333,"c5f18d5d4642cebf22f7f141820db22627b51027","220969a8b130df9d3869a56c0db6d81e6b2b6dc6df2492e772131140f6e3610b"],audit:[1975,"2fbc5f10b350a3d310920dca2c3b8af5f7ebe77a","52a5a944c5af7342fb898e751ad7e5d7e04781a485c238d70fcd887dee632a7f"],originalSource:[37333,"11f5a02804f4a038e62676afe61e8e23ef9f009d","804d977b6d35a5bfef9a67290d01ee29091e6dcc91ca3de325faf5faa7a9c256"],baseline:[24585,"bbfecc6da2ede3cf417e14aa123f05ce032381fa","8c123237fed2ecca29cce500cd2f79db19cdf2cf5d3c9752f4e77fe1fb8912d8"],baselinePeer:[21761,"38c9d31b31c41538724da68c7738389ef3dde14f","243bd4fac941aa33d08a2839b0d32858936ba15e6df346313f54d75eb6ea9771"],foundation:[218799,"8a865176625283648a8a20dd2411ed77670eb0a2","ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"]};
 for(const [key,want]of Object.entries(expected)){const p=pin(I[key]);C("exact_input:"+key,eq([p.bytes,p.git_blob,p.sha256],want));}
 C("exact_unchanged_audit",A===I.originalAudit);
 C("print_permutation_forward",O.split(D.patch.before).length===2&&O.replace(D.patch.before,D.patch.after)===S);
 C("print_permutation_inverse",S.split(D.patch.after).length===2&&S.replace(D.patch.after,D.patch.before)===O);
 C("current_compatibility_pair",D.current_pair==="4c5589d28970246a09c0094d59c5ac3cf65e3f54");
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(x=>x[1]),prints=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 C("Foundation_only_import",eq(imports(S),["P196.Foundations.LychrelDigitSums"]));C("audit_import",eq(imports(A),[module]));
 C("three_public_declarations",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
 C("source_FQN_prints",eq(prints(S),endpoints));C("audit_FQN_prints",eq(prints(A),endpoints));
 C("single_namespace",eq(S.match(/^namespace .+$/gm),["namespace "+module])&&eq(S.match(/^end .+$/gm),["end "+module]));
 C("prints_inside_unchanged_parser_scope",[...S.matchAll(/^#print axioms .+$/gm)].every(x=>S.indexOf("namespace "+module)<x.index&&x.index<S.lastIndexOf("end "+module)));
 C("no_holes_or_native_shortcuts",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b/.test(S+"\n"+A));
 C("no_new_axiom_or_constant",!/^\s*(?:axiom|constant)\b/m.test(S+"\n"+A));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){C("source_option:"+option,S.includes("set_option "+option+"\n"));C("audit_option:"+option,A.includes("set_option "+option+"\n"));}
 const decl=(t,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(t);if(!m)throw Error("missing "+n);const tail=t.slice(m.index),nxt=/\n(?:private (?:theorem|def)|theorem|def|#print|end)\b/.exec(tail);return(nxt?tail.slice(0,nxt.index):tail).replace(/\n\/--[^\0]*$/,"").trim();};
 const oldNames=["NgCell","ng_cell","ng_0_0_10","ng_0_0_13","ng_0_1_15","ng_0_0_5","ng_0_1_6","ng_1_0_17","ng_0_0_2","ng_0_1_8","ng_1_0_7","GrowingHead","growing_head","growing_head_ten","growing_head_five","growing_head_two","growing_head_one","growing_emission","high_transition","ng_outer_one_impossible","five_six_second_scalar","one_six_second_scalar","five_fourteen_third_scalar","fourteen_fourteen_third_scalar","growing_ten_thirteen_impossible","growing_two_thirteen_impossible","eighteen_delay_lower","one_six_fourteen_small_impossible","same_canonical_columns","actual_predecessor"];
 const reuse=oldNames.map(n=>{const x=decl(S,n),exact=x===decl(B,n);C("exact_private_reuse:"+n,exact);return{name:n,exact,...pin(x)};});
 C("genuine_baseline_peer",P.schema==="p196-independent-source-api-review-v1"&&P.status==="SOURCE_API_PASS_NATIVE_PENDING"&&P.reviewed_commit==="a19a7a9ec60cc123aa857f6970fe2249bd77acf5"&&P.checks_failed===0&&eq(P.blockers,[]));
 const pb=pin(B);C("baseline_peer_source_binding",P.source.bytes===pb.bytes&&P.source.sha256===pb.sha256&&P.source.git_blob_sha1===pb.git_blob);
 const examples=[...A.matchAll(/^example\b/gm)],publicTypes={},auditTypes={},typePins={},argumentNames={},auditApps={},rawEqual={};
 C("three_full_audit_examples",examples.length===3);
 const expectedArgs=[["k","W","d","hk","hc","hW","h0","h1","h2","h3"],["k","W","d","hk","hc","hW","h0","h1","h2","h3"],["k","W","u","v","w","d","hk","hc","hW","hu","hv","hw","h0","h1","h2","h3"]];
 for(let j=0;j<3;j++){const n=names[j],f=endpoints[j],ds=decl(S,n),off=("theorem "+n).length,rs=ds.slice(off,ds.indexOf(":=",off)),end=A.indexOf(":=",examples[j].index+7),ra=A.slice(examples[j].index+7,end),t=rs.trim();publicTypes[f]=t;auditTypes[f]=ra.trim();rawEqual[f]=rs===ra;typePins[f]={raw_source:pin(rs),raw_audit:pin(ra),trimmed:pin(t)};
  C("full_type_equal:"+n,t===ra.trim());C("mathematical_declaration_unchanged:"+n,ds===decl(O,n));
  C("actual196_guard:"+n,t.includes("Canonical (orbit 196 k) d W"));C("time_width_guards:"+n,t.includes("(hk : 4 ≤ k)")&&t.includes("(hW : 5 ≤ W)"));
  let depth=0,start=-1,actual=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(depth++===0)start=i+1;}else if(t[i]===")"){if(--depth===0){const b=t.slice(start,i);actual.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}}else if(t[i]===":"&&depth===0)break;}
  argumentNames[f]=actual;C("all_arguments:"+n,eq(actual,expectedArgs[j]));auditApps[f]=A.slice(end+2,A.indexOf("\n#print",end)).trim();C("full_audit_application:"+n,auditApps[f]===f+" "+actual.join(" "));
  C("author_full_types:"+n,API.full_public_types[f]===t&&API.full_expanded_types[f]===ra.trim());
 }
 C("current_API_source_audit_pair",API.paired_commit==="4c5589d28970246a09c0094d59c5ac3cf65e3f54"&&API.source.commit===API.paired_commit&&API.audit.commit===API.paired_commit&&API.native_acceptance===false);
 C("type_bytes",eq(endpoints.map(f=>typePins[f].trimmed.bytes),[253,254,300]));
 const at=publicTypes[endpoints[2]];C("no_w_le_v_premise",!at.includes("w ≤ v")&&!at.includes("hwv"));C("independent_bit_bounds",["(hu : u ≤ 1)","(hv : v ≤ 1)","(hw : w ≤ 1)"].every(x=>at.includes(x)));C("exact_returned_fourth",at.includes("columnSum d W 3 = 3 + 9*w")&&at.endsWith(": u = 0"));
 for(const n of names.slice(0,2)){const d=decl(S,n);C("four_canonical_predecessors:"+n,(d.match(/\bactual_predecessor\b/g)||[]).length===4);C("same_original_times:"+n,["actual_predecessor k W d","actual_predecessor (k-1) W a","actual_predecessor (k-2) W b","actual_predecessor (k-3) W c"].every(x=>d.includes(x)));C("three_ng_width_substitutions:"+n,["subst L","subst M","subst N"].every(x=>d.includes(x)));C("actual_reindex_equalities:"+n,d.includes("(k-1)-1 = k-2")&&d.includes("(k-2)-1 = k-3"));}
 C("affine_same_kWd_calls",names.slice(0,2).every(n=>decl(S,names[2]).includes(n+"\n          k W d hk hc hW")));
 const z=decl(S,"nongrowing_zero_fourth_cuts_impossible");C("correlated_zero_apis",["DecimalZeroGap.next_zero_no_overflow","DecimalZeroGap.simultaneous_zero_carries","DecimalZeroGap.backCarry","column_equation p 3","rw [hzlow, hlow4, hl3] at hcolumn"].every(x=>z.includes(x)));
 for(const n of ["next_zero_no_overflow","simultaneous_zero_carries","backCarry","column_equation"])C("Foundation_zero_API:"+n,new RegExp("\\b(?:theorem|def) "+n+"\\b").test(F));
 C("same_third_reflected_transition",decl(S,"one_six_thirteen_small_impossible").includes("ht2 hout")&&decl(S,"one_six_thirteen_small_impossible").includes("7 ≤ (p 2 + carry p (L-3))%10"));
 const scalars=[],dom=ns=>ns.reduce((xs,n)=>xs.flatMap(x=>Array.from({length:n},(_,i)=>[...x,i])),[[]]);
 const run=(name,ds,p,q)=>{const models=[],bad=[];for(const xs of ds)if(p(...xs)){models.push(xs);if(!q(...xs))bad.push(xs);}C("new_scalar:"+name,bad.length===0,{assignments:ds.length,satisfying:models.length});scalars.push({name,assignments:ds.length,satisfying_assignments:models,counterexamples:bad});};
 const cell=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 for(const [name,l,h,y,x0,a0,b0]of [["ng_1_0_3",1,0,3,1,0,0],["ng_1_0_12",1,0,12,5,0,1],["ng_1_0_13",1,0,13,6,0,0],["ng_0_0_1",0,0,1,0,0,1],["ng_1_0_2",1,0,2,0,0,1],["ng_1_1_3",1,1,3,11,1,0],["ng_1_1_12",1,1,12,15,1,1],["ng_0_0_11",0,0,11,5,0,1],["ng_0_0_15",0,0,15,7,0,1],["ng_1_0_5",1,0,5,2,0,0]])run(name,dom([19,2,2]),(x,a,b)=>cell(x,l,h,y,a,b),(x,a,b)=>x===x0&&a===a0&&b===b0);
 run("five_thirteen_third_scalar",dom([19,2,2]),(x,b,c)=>b===Math.floor((x+c)/10)&&x%10+(5+b)%10===13,x=>x===8||x===17);
 run("fourteen_thirteen_third_scalar",dom([19,2,2]),(x,b,c)=>b===Math.floor((x+c)/10)&&(x+1)%10+(14+b)%10===13,x=>x===8||x===17);
 run("eight_or_seventeen_delay_lower",[[8,0],[8,1],[17,0],[17,1]],()=>true,(x,b)=>(x+b)%10>=7);
 run("growing_five_six_third_bound",dom([2,2,10]).map(([s,b,z])=>[s?10:1,b,z]),()=>true,(x,b,z)=>z+(x+b)%10<=11);
 run("zero_fourth_low1_high0_impossible",dom([19,2,2]),(x,a,b)=>cell(x,1,0,0,a,b),()=>false);
 const bad=checks.filter(x=>x.status!=="PASS");return{schema:"p196-returned-fourth-independent-source-checks-v1",checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,blockers:bad.map(x=>x.id),module,endpoints,full_public_types:publicTypes,full_expanded_types:auditTypes,public_argument_counts:endpoints.map(f=>argumentNames[f].length),argument_names:argumentNames,audit_applications:auditApps,type_pins:typePins,raw_source_audit_types_equal:rawEqual,reused_private_declarations:reuse,scalar_assignment_count:scalars.reduce((n,x)=>n+x.assignments,0),scalars};
}
