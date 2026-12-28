function check(A){
 const I=A.build_input,O=A.outputs;
 const H=new Function(A.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(A.parser+";return{decl,prop,project,spine,compact,afterArrows,topAt};")();
 const rows=[];const ok=(id,test,evidence)=>{if(!test)throw Error(id);rows.push({id,pass:true,...(evidence===undefined?{}:{evidence})});};
 const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const same=(a,b)=>P.compact(a)===P.compact(b);
 const checkpin=(id,x)=>{const p=pin(x.raw);ok(id,JSON.stringify(p)===JSON.stringify({git_blob:x.pin.git_blob,bytes:x.pin.bytes,sha256:x.pin.sha256}),p);};
 for(const[k,x]of Object.entries(O))checkpin("output-pin-"+k,x);
 for(const[k,x]of Object.entries(I.parent))if(x&&x.raw&&x.pin)checkpin("parent-pin-"+k,x);
 for(const g of["ports","next","future","frame","allguards"])for(const[k,x]of Object.entries(I[g]))if(x&&x.raw&&x.pin)checkpin(g+"-pin-"+k,x);
 checkpin("older-bound-pin",I.older_bound);checkpin("double-pin",I.double);checkpin("canonical-donor-pin",I.donor.source);
 checkpin("foundation-pin",I.foundation);
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),now=P.decl(O.source.raw,"theorem "+I.endpoint),audit=P.decl(O.audit.raw,"example");
 ok("domain-all24",now.names.length===24&&JSON.stringify(now.names)===JSON.stringify(old.names),now.names);
 ok("domain-literal",now.domain===old.domain);
 ok("source-result-inverse",now.result.split(I.sourceNewPal).join(I.sourceOldPal)===old.result);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 const inverseAudit=O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal);
 ok("whole-expanded-audit-inverse",inverseAudit===I.parent.audit.raw);
 ok("unique-source-delta",now.result.split(I.sourceNewPal).length===2);
 ok("unique-audit-delta",O.audit.raw.split(I.auditNewPal).length===2);
 ok("parent-pal-source-retained",same(P.prop(I.sourceNewPal).right.left.raw,P.prop(I.sourceOldPal).right.raw));
 ok("parent-pal-audit-retained",same(P.prop(I.auditNewPal).right.left.raw,P.prop(I.auditOldPal).right.raw));
 ok("same-source-audit-new-extra",same(P.prop(I.sourceNewPal).right.right.raw,P.prop(I.auditNewPal).right.right.raw));
 ok("extra-literal-source",same(P.prop(I.sourceNewPal).right.right.raw,I.extra));
 ok("extra-literal-audit",same(P.prop(I.auditNewPal).right.right.raw,I.extra));
 ok("source-single-public",(O.source.raw.match(/\ntheorem /g)||[]).length===1);
 ok("literal-full-audit",O.audit.raw.includes("example : ∀ "+now.domain+","));
 ok("audit-complete-application",O.audit.raw.includes("exact "+newfq+" "+now.names.join(" ")));
 ok("source-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint));
 ok("audit-axiom-query",O.audit.raw.includes("#print axioms "+newfq));
 for(const n of ["sorry","admit","native_decide","unsafe","axiom","by_contra"]){
   const body=now.body.replace(/--[^\n]*/g,"");
   ok("no-proof-token-"+n,!new RegExp("\\b"+n+"\\b").test(body));
 }
 ok("three-imports",JSON.stringify(O.source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===JSON.stringify(I.imports));
 ok("prefix-obstruction-explicit",I.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"));
 ok("parent-single-call",(now.body.match(new RegExp(I.parent.endpoint,"g"))||[]).length===1);
 ok("parent-call24",now.body.includes(I.parent.endpoint+"\n      "+now.names.join(" ")));
 ok("same-eight-witnesses",now.body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&now.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-stop",now.body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&now.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
 ok("whole-existing-conclusion",now.body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
 ok("no-new-existential",!I.extra.includes("∃"));
 ok("no-new-actual-domain",!I.extra.includes("Canonical"));

 ok("canonical-helper-block-literal",O.source.raw.includes(I.donor.literal_helpers)&&I.donor.source.raw.includes(I.donor.literal_helpers));
 ok("canonical-frame-literal",now.body.includes(I.donor.canonical_frame));
 ok("prefix-frame-literal",now.body.includes(I.donor.prefix_frame));
 ok("physical-call-literal",now.body.includes(I.donor.physical_call));
 ok("room-proof-literal",now.body.includes(I.donor.room_proof));
 const tree=P.prop(I.sourceOldPal).right;
 const at=d=>P.project(tree,[...Array(d-1).fill(1),2]);
 const high=P.afterArrows(at(I.paths.high),["columnSum f U 7=17"]);
 const room=P.afterArrows(at(I.paths.room),["columnSum f U 7=17"]);
 const ten=P.afterArrows(at(I.paths.f10),["columnSum f U 7=17","columnSum f U 9=0"]);
 ok("parent-room16",same(room.left.raw,"16≤N"));
 ok("parent-f8zero",same(high.left.raw,"columnSum f U 8=0"));
 ok("parent-f10nine",same(ten.right.left.raw,"(columnSum f U) (9+1)=9"));
 const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2"];
 const joined=P.afterArrows(at(I.paths.joined),guards),fresh=P.afterArrows(P.prop(I.extra),[...guards,"columnSum f U 15=10"]);
 ok("joined-choice",same(joined.left.raw,"columnSum f U 15=9 ∨ columnSum f U 15=10"));
 const oldfields=P.spine(joined.right.left);
 const expectedOld=["(columnSum m N) (13+1)=0","backCarry (columnSum m N) N (13+1)=0","carry (columnSum m N) (13+2)=0","(columnSum m N) (13+2)=9","backCarry (columnSum m N) N (13+2)=1","(columnSum k K) (13+2)=10","(columnSum j J) (13+2)=0"];
 expectedOld.forEach((s,i)=>ok("retained-older-field-"+i,same(oldfields[i].raw,s)));
 const exactPath=d=>"hExisting"+".1".repeat(d-1)+".2";
 for(const[k,d]of Object.entries(I.paths))ok("path-used-"+k,now.body.includes(exactPath(d)));

 const one=P.afterArrows(at(I.paths.old_one),guards.slice(0,3));
 const inlet=P.spine(one.right.left);
 for(const[i,s]of [[1,"(columnSum m N) (9+3)=4 ∨ (columnSum m N) (9+3)=13"],[4,"carry (columnSum k K) (9+4)=1"],[5,"carry (columnSum j J) (9+4)=0"],[6,"carry (columnSum c C) (9+4)=1"],[7,"carry (columnSum b B) (9+4)=0"],[8,"backCarry (columnSum j J) (N+1) (9+4)=1"]])ok("old-inlet-"+i,same(inlet[i].raw,s));
 ok("old-inlet-selection-literal",now.body.includes(I.donor.current_older_ports));
 ok("old-inlet-only-path-change",I.donor.current_older_ports.replace(exactPath(I.paths.old_one),"hBase.1.1.1.1.1.1.1.2")===I.donor.old_older_ports);
 ok("strict-room-internal",now.body.includes("have hNMore : 16<N := by")&&now.body.includes("have hUEq : U=17 := by omega")&&now.body.includes("have hIndex : U-1-2=14 := by omega"));
 ok("room-f2-thirteen",now.body.includes("have hF2 : columnSum f U 2=13"));
 ok("map-includes-boundary",now.body.includes("have hMK : ∀ i, i<N+1"));
 ok("export-interior-map",now.body.includes("(fun r hr => hMK r (by omega)) hKJ hJC hCB hBF"));
 const instantiate=(s,m)=>s.replace(new RegExp("\\b("+Object.keys(m).join("|")+")\\b","g"),x=>m[x]);
 const port=P.decl(I.ports.source.raw,"theorem high_seventeen_one_five_two_small_ports");
 const nxt=P.decl(I.next.source.raw,"theorem ten_zero_nine_ten_ports");
 const sm=P.decl(I.next.source.raw,"theorem low_one_three_high_small_profiles");
 const gr=P.decl(I.future.source.raw,"theorem three_growing_ten_small_profiles");
 const bad=P.decl(I.future.source.raw,"theorem reflected_fifteen_small_guard_impossible");
 const lo=P.decl(I.future.source.raw,"theorem two_nongrowing_zero_zero_one_bound");
 const cap=P.decl(I.older_bound.raw,"theorem growing_next_bound_of_matched_previous");
 for(const[n,d,a]of[["export",port,30],["next",nxt,25],["small",sm,23],["growth",gr,21],["fifteen",bad,27],["bound",lo,15],["older-cap",cap,10]])ok("full-arity-"+n,d.names.length===a,d.names);
 const rm={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"13"};
 ok("whole-export-result",I.exportResult===instantiate(port.result,rm));
 const nr={k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",L:"(N+1)",i:"15"};
 ok("whole-next25-result",I.nextResult===instantiate(nxt.result,nr));
 ok("whole-small23-result",I.smallResult===instantiate(sm.result,{...nr,i:"16"}));
 ok("whole-growing21-result",I.growthResult===instantiate(gr.result,{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"16"}));
 const results=P.spine(fresh);
 ok("extra-F16-choice",same(results[0].raw,"columnSum f U 16=6 ∨ columnSum f U 16=7 ∨ columnSum f U 16=8 ∨ columnSum f U 16=9"));
 ok("extra-nonnine-K8",same(results[1].raw,"columnSum f U 16≠9 → columnSum k K 16=8"));
 ok("extra-export30",same(results[2].raw,I.exportResult));
 ok("extra-next25",same(results[3].raw,I.nextResult));
 ok("extra-small23",same(results[4].raw,I.smallResult));
 ok("export-low0011-back1000",same(port.result,"carry k (i+2)=0 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧ backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧ backCarry c (N+1) (i+2)=0 ∧ backCarry b (N+1) (i+2)=0"));
 ok("explicit-export-index15",now.body.includes("change carry (columnSum k K) 15=0 ∧ carry (columnSum j J) 15=0"));
 ok("explicit-next-index16",now.body.includes("change columnSum c C 15=1 ∧ columnSum b B 15=4 ∧"));
 ok("explicit-growing-cap-index16",now.body.includes("change columnSum k K 16+backCarry (columnSum m N) N 15≤10 at hKBoundRaw"));
 ok("cap-base-zero",now.body.includes("(columnSum m N) (columnSum k K) N 15 0 hmA hMGrow"));

 const stripLets=s=>{const defs=[];s=s.trim();while(s.startsWith("let ")){const j=s.indexOf("\n"),m=/^let ([A-Za-z][A-Za-z0-9]*) := (.+)$/.exec(s.slice(0,j).trim());if(!m)throw Error("Malformed let");defs.push({name:m[1],value:m[2]});s=s.slice(j+1).trim();}return{defs,node:P.prop(s)};};
 const inherited=stripLets(joined.right.right.raw);
 const current=stripLets(I.extra.slice(I.extra.indexOf(I.futureLets)));
 ok("same-nine-future-rows",inherited.defs.length===9&&JSON.stringify(inherited.defs)===JSON.stringify(current.defs),current.defs);
 ok("new-mode-whole",same(current.node.left.raw,I.mode));
 ok("new-D16-range",same(current.node.right.left.raw,"2≤dd 16 ∧ dd 16≤4"));
 ok("new-growing21-whole",same(current.node.right.right.raw,I.growthResult));
 const growing=inherited.node.left,shared=inherited.node.right;
 ok("old-growing-E15-relation",same(growing.left.raw,"ee 15=dd 15+2"));
 ok("old-growing-E16-low",same(growing.right.left.raw,"carry ee (15+1)=1"));
 ok("old-growing-E15-back",same(growing.right.right.left.raw,"backCarry ee (U+2) 15=1"));
 const ors=n=>n.kind==="or"?[n.left,...ors(n.right)]:[n];
 const grows=ors(growing.right.right.right);
 ok("old-growing-three-arms",grows.length===3);
 ok("old-ten-six-ports",same(grows[2].right.raw,"aa 15=3 ∧ ee 15=10 ∧ carry ff (15+1)=1 ∧ backCarry ff U 15=1 ∧ carry aa (15+1)=0 ∧ backCarry aa (U+1) 15=0"));
 ok("explicit-growing16-normalization",now.body.includes("change ee 15=dd 15+2 ∧ carry ee 16=1"));
 const sharedFields=P.spine(shared),q3=P.afterArrows(sharedFields[5],["qq 14=3"]),q12=P.afterArrows(sharedFields[6],["qq 14=12"]);
 ok("q12-lower9",same(q12.left.raw,"9≤dd 15"));
 ok("D15eight-excludes-q12",now.body.includes("change 9≤dd 15 at hBad")&&now.body.includes("have hD15 : dd 15=8"));
 const futureRows=ors(q3.right.right);
 ok("four-source-shared-rows",futureRows.length===4);
 const futureScalars=futureRows.map(x=>P.spine(x).map(n=>n.raw));
 for(let i=0;i<2;i++)ok("D15seven-arm-"+i,same(futureScalars[i][0],"dd 15=7"));
 ok("q15ten-is-exact-third-row",same(futureRows[2].raw,I.mode));
 ok("q15fifteen-D15eight",same(futureScalars[3][0],"dd 15=8"));
 ok("q15fifteen-Qprev15",same(futureScalars[3][3],"qq 15=15"));
 ok("q15fifteen-Qbackprev1",same(futureScalars[3][8],"backCarry qq (U+3) 15=1"));
 const highs=["backCarry dd (U+3) 16=1","backCarry uu (U+3) 16=1","backCarry rr (U+3) 16=0"];
 highs.forEach((s,i)=>ok("q15fifteen-back-"+i,same(futureScalars[3][5+i],s)));
 const lowHigh=["carry dd 16=0","carry uu 16=1","carry rr 16=1","carry qq 16=1","carry ss 16=1"];
 lowHigh.forEach((s,i)=>ok("q15fifteen-low-"+i,same(futureScalars[3][9+i],s)));
 ok("actual-allguard-supplier",I.allguards.source.raw.includes("theorem actual_high_seventeen_zero_all_guards"));
 ok("same-allguard-call",now.body.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8"));
 ok("actual-sixteen-guard",now.body.includes("hGuards 16 (by omega)"));
 ok("next-reflected-index",now.body.includes("carry ss 16+carry ss ((U+3)+1-1-16)"));
 ok("fifteen-guard-low1",now.body.includes("have hSCarry16 : carry ss 16=1 := hSL16"));
 ok("both-residue-exclusions",now.body.includes("have hResidue16 : ss 16%5≠2 ∧ ss 16%5≠3"));
 ok("no-residue-two-exclusion-on-ten",now.body.indexOf("have hResidue16")>now.body.indexOf("hTenMode")&&now.body.indexOf("have hResidue16")<now.body.indexOf("have hModeCopy"));
 ok("ten-bound-no-guard-domain",!lo.domain.includes("Guard")&&!lo.domain.includes("Residue")&&!lo.domain.includes("s :"));
 ok("ten-mode-lows01",same(futureScalars[2][9],"carry dd 16=0")&&same(futureScalars[2][10],"carry uu 16=1"));
 for(const[i,s]of ["backCarry dd (U+3) 16=0","backCarry uu (U+3) 16=0","backCarry rr (U+3) 16=1"].entries())ok("ten-mode-back-"+i,same(futureScalars[2][5+i],s));
 ok("actual-bound15-call",now.body.includes("dd uu rr (U+3) 16 hDA hUA hRA (by omega) hDNG hUNG rfl rfl\n    ⟨hDL16,hUL16⟩ ⟨hDB16,hUB16,hRB16⟩"));
 ok("complete-future27-call",now.body.includes("dd uu rr qq ss (U+3) 16 hDA hUA hRA hQA (by decide) (by omega)")&&now.body.includes("⟨hDL16,hUL16,hRL16,hQL16⟩ ⟨hDB16,hUB16,hRB16⟩ hQ15 hQB15 hResidue16"));
 ok("actual-growing21-restriction",now.body.includes("have hProfiles := hPoint.2.2.2.2 hDRange"));
 ok("complete-result-constructor",now.body.endsWith("exact ⟨hF16,hNonNine,hExport,hNext,hSmall,hTenMode,hDRange,hPoint⟩"));

 const splitArgs=(body,token,count)=>{
   let p=body.indexOf(token);if(p<0)throw Error("Missing application "+token);p+=token.length;
   const args=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
   for(let n=0;n<count;n++){while(/\s/.test(body[p]||""))p++;const start=p;
     if("([{⟨".includes(body[p])){const stack=[];do{const z=body[p++];if("([{⟨".includes(z))stack.push(z);else if(")]}⟩".includes(z)&&stack.pop()!==pairs[z])throw Error("Application delimiter");}while(stack.length&&p<body.length);}
     else while(p<body.length&&!/\s/.test(body[p]))p++;
     args.push(body.slice(start,p));
   }
   return{args,after:body.slice(p).trimStart()};
 };
 const specs=[
  ["export",port,"HighSeventeenOneFiveTwoSmall.high_seventeen_one_five_two_small_ports"],
  ["next",nxt,"OneFiveTwoNextPorts.ten_zero_nine_ten_ports"],
  ["cap",cap,"OlderHighAdjacentBounds.growing_next_bound_of_matched_previous"],
  ["small",sm,"OneFiveTwoNextPorts.low_one_three_high_small_profiles"],
  ["growth",gr,"OneFiveTwoTenFuture.three_growing_ten_small_profiles"],
  ["fifteen",bad,"OneFiveTwoTenFuture.reflected_fifteen_small_guard_impossible"],
  ["bound",lo,"OneFiveTwoTenFuture.two_nongrowing_zero_zero_one_bound"]
 ];
 const calls={};
 for(const[n,d,token]of specs){const v=splitArgs(now.body,token,d.names.length);calls[n]=v.args;
   ok("complete-application-"+n,/^(have|change|obtain|exact)\b/.test(v.after),d.names.map((name,i)=>({name,argument:v.args[i]})));
 }
 ok("export-index13",calls.export[6]==="N"&&calls.export[7]==="13");
 ok("export-no-new-caller-ports",same(calls.export[25],"hM12")&&same(calls.export[26],"⟨hKL13,hJL13,hCL13,hBL13⟩")&&calls.export[27]==="hBack");
 ok("next-index15",calls.next[5]==="(N+1)"&&calls.next[6]==="15");
 ok("next-choice-ten",same(calls.next[24],"(Or.inr hF15Ten)"));
 ok("cap-index15-base0",calls.cap[3]==="15"&&calls.cap[4]==="0");
 ok("small-index16",calls.small[5]==="(N+1)"&&calls.small[6]==="16");
 ok("small-back0111",same(calls.small[22],"⟨hKB16,hJB16,hCB16,hBB16⟩"));
 ok("growth-index16",calls.growth[4]==="U"&&calls.growth[5]==="16");
 ok("growth-current-low101",same(calls.growth[18],"⟨hTenFrame.2.2.1,hTenFrame.2.2.2.2.1,hGrowing.2.1⟩"));
 ok("growth-previous-back101",same(calls.growth[19],"⟨hTenFrame.2.2.2.1,hTenFrame.2.2.2.2.2,hGrowing.2.2.1⟩"));
 ok("growth-upper-from-small23",calls.growth[20]==="hSmall.1");
 ok("fifteen-index16",calls.fifteen[5]==="(U+3)"&&calls.fifteen[6]==="16");
 ok("fifteen-guard-not-unconditional",calls.fifteen[26]==="hResidue16");
 ok("bound-index16",calls.bound[3]==="(U+3)"&&calls.bound[4]==="16");
 const grFields=P.spine(P.prop(gr.result)),restricted=P.afterArrows(grFields[4],["2≤d i ∧ d i≤4"]);
 ok("growth-backF-zero",same(restricted.left.raw,"backCarry f N i=0"));
 ok("growth-backA-zero",same(restricted.right.left.raw,"backCarry a (N+1) i=0"));
 const growthRows=ors(restricted.right.right);
 ok("four-growing-rows",growthRows.length===4);
 growthRows.forEach((r,i)=>ok("F16-growth-choice-"+i,same(P.spine(r)[0].raw,"f i="+[6,7,8,9][i])));
 const smallRows=ors(P.prop(sm.result).right);
 ok("four-older-small-rows",smallRows.length===4);
 for(const i of[0,1,3])ok("non-eight-K-forces-F9-"+i,smallRows[i].raw.includes("f i=9"));
 ok("remaining-K8",same(P.spine(smallRows[2])[0].raw,"k i=8"));
 ok("no-extra-tail-caller",!now.names.includes("hF15Ten")&&!now.names.includes("hGuard16"));
 const metadata=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw);
 ok("metadata-full24",metadata.endpoints.length===1&&metadata.endpoints[0].arity===24);
 ok("metadata-whole-source-type",metadata.endpoints[0].complete_type==="∀ "+now.domain+", "+now.result);
 ok("metadata-whole-expanded-audit",metadata.endpoints[0].expanded_audit_type===audit.result);
 ok("ledger-all-supplier-arities",JSON.stringify(ledger.applications.map(x=>x.arity))===JSON.stringify([30,25,10,23,21,27,15]));
 ok("ledger-no-new-caller",ledger.new_actual_premises.length===0&&!ledger.same_actual_guard_added_as_caller);
 ok("ledger-parent-and-phases",ledger.full_parent_retained&&ledger.all_m_phases_retained);
 ok("source-only-selected",I.status==="SOURCE_ONLY_UNCOMPILED"&&metadata.native===0);
 ok("ports-peer394",I.ports.peer.checks===394&&I.ports.peer.status==="PASS_SOURCE_ONLY_UNCOMPILED");
 ok("next-peer1395",I.next.peer.checks===1395&&I.next.peer.status==="PASS_SOURCE_ONLY_UNCOMPILED");
 ok("future-peer1167",I.future.peer.checks===1167&&I.future.peer.status==="PASS_SOURCE_ONLY_UNCOMPILED");
 ok("saved-before-build",A.build_receipt.saved_before_execution.builder.full_readback&&A.build_receipt.saved_before_execution.input.full_readback);
 ok("two-whole-builds",A.build_receipt.whole_builds===2&&A.build_receipt.byte_identical);
 for(const[k,v]of Object.entries(A.readback))ok("genuine-readback-"+k,v.genuine_create&&v.full_readback);
 const findings=[
 "Original24 and the complete current e4c parent/audit are retained by a literal inverse, with all same eight witnesses and the same matchedStop.",
 "The existing one-five-two branch gives F15nine/ten and all older/growing/shared future fields; the new implication is conclusion-side F15ten.",
 "Same F2thirteen versus F14two excludes N16 internally, supplying16<N and every map used at15/16.",
 "The new same30 port export supplies low0011/back1000 at15 from the already retained older inlet; no caller port was added.",
 "Current proof-only NextPorts25 yields complete next low1000/back0111 at16 under F15ten.",
 "Existing growing bound10 with M15nine/back1 bounds K16 by9, supplying the exact public23 classifier.",
 "The F15ten growing frame yields D15eight and the full21 D16 upper9; no future row was substituted.",
 "Inherited shared101 rows leave Q15ten/fifteen after D15eight, with every low/reflected carry correlated.",
 "Only the Q15fifteen branch has S16low1; SAME actual guard16 excludes both residues2 and3 there, satisfying full27 False.",
 "The surviving Q15ten frame uses the guard-free full15 bound D16between2and4; residue2 remains allowed in that mode.",
 "The complete full21 restriction gives F16six/seven/eight/nine and all four carry rows; public23 gives nonnineF16⇒K16eight.",
 "All new public30/25/23/21/27/15 contracts and full applications are checked against current source/audit bodies.",
 "Both original M phases and all parent conclusions remain; no new actual caller, canonical witness, width assumption, or tail is introduced.",
 "Selected dependency peer receipts are source-only; inherited parent author-only qualifications and native statuses are not promoted.",
 "This author report checks source/API/composition and exact inherited clauses; no old proof suite, census, host, Lean compiler, or native execution occurred."
 ];
 return{schema:"p196-one-five-two-ten-next-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:rows.length,findings:findings.length,artifacts:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),rows,findings_text:findings,applications:calls,activity:{host:0,native:0,refs:0,census:0,old_suite:0}};
}