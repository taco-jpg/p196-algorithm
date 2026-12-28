function checkTask52B(B,I,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=B.source,A=B.audit,ns=I.module,D=JSON.parse(B.donors),E=JSON.parse(B.extension),R=JSON.parse(B.residuals),T=JSON.parse(B.status);
 const rawOf=(s,n)=>{const p="theorem "+n,a=s.indexOf(p);if(a<0)throw Error("missing "+n);const b=s.indexOf(":= by",a+p.length);if(b<0)throw Error("missing proof");return s.slice(a+p.length,b);};
 const binders=raw=>{const out=[];let i=0;while(i<raw.length){while(/\s/.test(raw[i]||""))i++;if(raw[i]!=="(")break;let j=i+1,d=1;for(;j<raw.length&&d;j++){if(raw[j]==="(")d++;else if(raw[j]===")")d--;}if(d)throw Error("binder");const g=raw.slice(i+1,j-1),c=g.indexOf(":");if(c<0)throw Error("colon");out.push(...g.slice(0,c).trim().split(/\s+/));i=j;}return out;};
 const declarations=s=>{const ms=[...s.matchAll(/^(?:(private) )?(theorem|def) (\w+)/gm)],out={};for(let i=0;i<ms.length;i++){let b=s.slice(ms[i].index,ms[i+1]?.index??s.length);const e=b.indexOf("\nend ");if(e>=0)b=b.slice(0,e);b=b.replace(/\n\/--[\s\S]*$/,"").trimEnd();out[ms[i][3]]=b;}return out;};
 const dec=declarations(S),parentDec=Object.fromEntries(["parent44_source","parent49_source","parent52_source","task36_source"].map(k=>[k,declarations(B[k])]));
 check("21 complete ordinary references",Object.keys(I.references).length===21&&Object.keys(B).length===21);
 for(const[k,r]of Object.entries(I.references)){check("whole input "+k,eq(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));check("immutable ordinary locator "+k,/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&!/ORIGINAL_LOG|\.olean$|\.tar$|\.zip$|\.bin$/.test(r.path));}
 check("actual core source and audit",I.source_core===I.references.source.commit&&I.source_core===I.references.audit.commit);
 check("actual sole parent",I.actual_core_readback.parent===I.source_parent);
 check("actual tree bound",I.actual_core_readback.source_tree===I.source_tree);
 check("exact nine additions",I.actual_core_readback.all9Add===true&&I.actual_core_readback.complete_files.length===9);
 for(const r of I.actual_core_readback.complete_files){check("complete core readback "+r.path,r.whole_read_exact===true&&r.actual_git_blob===r.git_blob);const key=Object.keys(I.references).find(k=>I.references[k].path===r.path&&I.references[k].commit===I.source_core);check("core readback pin "+r.path,!!key&&eq(H(B[key]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 check("source only status",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.native_acceptance===false&&T.independent_review===false);
 check("no prior or new scalar execution",T.scalar_diagnostic_executions===0&&T.old_suite_executions===0&&I.new_scalar_diagnostics===0);
 check("fixed source imports",S.startsWith("import P196.Foundations.LychrelDigitSums\nimport P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\nimport P196.Actual196NongrowthAdjacency.TenFourSixFifteenReturnFrontier\n")&&(S.match(/^import /gm)||[]).length===3);
 check("sole audit import",A.startsWith("import "+ns+"\n")&&(A.match(/^import /gm)||[]).length===1);
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 6000000"])check("fixed source/audit option "+x,S.includes(x)&&A.includes(x));
 check("no holes or unavailable tactics",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S.replace(/^#print axioms.*$/gm,"")));
 check("57 complete declarations",Object.keys(dec).length===57);
 check("three public endpoints",(S.match(/^theorem /gm)||[]).length===3);
 check("34 literal donors",D.count===34&&D.declarations.length===34);
 for(const d of D.declarations){const key=Object.keys(parentDec).find(k=>I.references[k].commit===d.source_commit&&I.references[k].path===d.source_path);check("donor origin "+d.name,!!key);check("donor original whole body "+d.name,!!key&&parentDec[key][d.name]===d.body);check("donor current literal "+d.name,dec[d.name]===d.body&&d.adaptation==="literal complete declaration");check("donor whole pin "+d.name,eq(H(d.body),d.pin));}
 const raw={},full={},orders={},counts={};
 for(const ep of I.endpoints){const n=ep.slice(ns.length+1),t=rawOf(S,n);raw[ep]=t;full[ep]=t.trim();orders[ep]=binders(t);counts[ep]=orders[ep].length;
  check("complete public raw length "+n,H(t).bytes===I.raw_type_lengths[ep].utf8_bytes&&t.length===I.raw_type_lengths[ep].characters);
  check("exact caller order "+n,eq(orders[ep],I.argument_order[ep]));
  check("entire imported type and application "+n,A.includes("example"+t+":= by\n  exact "+ep+" "+orders[ep].join(" ")+"\n"));
  check("one source print "+n,S.split("#print axioms "+ep).length===2);
  check("one audit print "+n,A.split("#print axioms "+ep).length===2);
  let d=0,good=true;for(const c of t){if(c==="(")d++;if(c===")"){d--;if(d<0)good=false;}}check("full parenthesis structure "+n,good&&d===0);
 }
 check("expected raw290/3843/13440",eq(Object.values(raw).map(t=>H(t).bytes),[290,3843,13440]));
 check("expected callers14/13/9",eq(Object.values(counts),[14,13,9]));
 const parentN=I.parent52_endpoint.split(".").pop(),parentRaw=rawOf(B.parent52_source,parentN),wrap=raw[I.endpoints[2]];
 check("whole9032-byte parent",parentRaw===I.parent52_raw_type&&parentRaw===E.parent_raw_type&&H(parentRaw).bytes===9032);
 check("current wrapper raw exact",wrap===E.current_raw_type);
 check("one exact parent frame",E.frame.count===1&&parentRaw.split(E.frame.before).length===2&&wrap.split(E.frame.after).length===2);
 check("forward parent extension",parentRaw.replace(E.frame.before,()=>E.frame.after)===wrap);
 check("inverse parent extension",wrap.replace(E.frame.after,()=>E.frame.before)===parentRaw);
 check("exact4408-byte insertion",H(wrap).bytes-H(parentRaw).bytes===4408);
 for(const x of ["(W = 8 → c = 1)","(b = 0 → c = 1 →","[9,14,2+9*a,7+9*b]","[10,4+9*a,6+9*b,5+2*e+9*c]","(b = 1 →"])check("retained or appended full guard "+x,wrap.includes(x));
 const body=dec.actual196_ten_four_seven_nine_coupled_low_second_frontier;
 check("entire existing parent called",body.includes("TenFourSixFifteenReturnFrontier.actual196_ten_four_seven_nine_closed_low_second_frontier"));
 check("old closed-return proof retained as witness",body.includes("hboundary,ha0,hwidth,hclosed,?_"));
 check("new exact same-row invocation",body.includes("((((k-1)-1)-1)-1) (W-1) s e c he hcb hcanS"));
 check("unchanged original e and c in attachment",wrap.includes("5+c+e*c+9*v3")&&wrap.includes("(e+c)%2")&&wrap.includes("1-e*c"));
 const chain=dec.actual_ten_four_fifteen_three_ng;
 check("b1 excludes parent growing alternative",chain.includes("k W d 1 e c (by decide) he hc")&&chain.includes("have hb0 : (1 : Nat) = 0 := hg.2.2.1"));
 check("same three clock witnesses",chain.includes("Canonical (orbit 196 (k-1)) p1 W")&&chain.includes("Canonical (orbit 196 ((k-1)-1)) q1 W")&&chain.includes("Canonical (orbit 196 (((k-1)-1)-1)) r1 W"));
 for(const x of ["[5,2,7,12+e+5*c]","[2,11,3,6+2*c+e*c]","[1,5,11,12+c+e*c]","[0,0,0,1,1-c]","[0,1,0,0,(e+c)%2]","[0,0,1,1,1-e*c]"])check("coupled complete row or carry "+x,chain.includes(x));
 check("five-two growth exclusion reused",dec.incoming_five_two_seven_coupled_profile.includes("five_two_forces_nongrowing p L ha hL h0 h1"));
 check("small-third growth exclusion reused exactly",dec.incoming_two_eleven_three_coupled_profile.includes("two_eleven_small_third_forces_nongrowing p L 3 ha hL (by decide) h0 h1 h2"));
 check("no peripheral eleven-eighteen source",!S.includes("eleven_eighteen"));
 const cut=dec.actual196_ten_thirteen_seven_sixteen_small_fourth_impossible;
 check("explicit exceptional guard",raw[I.endpoints[0]].includes("(hT : T ≤ 16) (hne : T ≠ 9)"));
 for(const n of ["incoming_ten_thirteen_seven_sixteen_bound","incoming_five_six_thirteen_eighteen_bound","incoming_two_thirteen_six_eight_bound"])check("high cut actual profile "+n,cut.includes(n));
 check("same high-cut width at three steps",["hLW : L = W","hJW : J = W","hMW : M = W"].every(x=>cut.includes(x)));
 check("both terminal actual lower bounds",cut.includes("actual196_one_six_thirteen_fourth_ge_seven")&&cut.includes("actual196_one_six_fourteen_fourth_ge_eight"));
 check("critical V lower and upper bounds retained",dec.incoming_two_thirteen_six_eight_bound.includes("(hlo : 10*u ≤ V) (hhi : V ≤ 8+5*u)"));
 check("no y9 wrap silently dropped",dec.ng_one_zero_small_fourth_bound.includes("_hlo : 10*u ≤ V")&&dec.ng_one_reverse_bit_small_fourth.includes("_hne : T ≠ 9"));
 const ret=dec.actual196_ten_four_fifteen_coupled_descent;
 check("final actual clock and width",ret.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s1 (W-1)")&&ret.includes("W-1 < W"));
 check("final explicit product coupling",ret.includes("[10,4+9*a2,7+9*u2,5+c+e*c+9*v2]"));
 check("full final carries",ret.includes("[0,1,a2,u2,v2]")&&ret.includes("[1,a2,u2,v2,t2]"));
 check("a1 cut uses same canonical s1",ret.includes("(W-1) s1 u2 (5+c+e*c+9*v2)")&&ret.includes("hcanS (by omega)"));
 check("width9 asserted",raw[I.endpoints[1]].includes("9 ≤ W ∧"));
 check("width8 midpoint equality",ret.includes("have hmid : W-4 = 4")&&ret.includes("have hpLow := hpl.2.2.2.2")&&ret.includes("have hc0 : c = 0"));
 check("width7 central parity and both incoming alternatives",ret.includes("have hcentral := haS.2.2.2.2 3")&&ret.includes("actual_ten_four_seven_sixteen_fourteen_width_seven_impossible"));
 const w=dec.actual_ten_four_seven_sixteen_fourteen_width_seven_impossible;
 check("width7 NG odd central contradiction",w.includes("ng_zero_reverse_bit_fourteen")&&w.includes("ha.2.2.2.2 3"));
 check("width7 G fourth-bound contradiction",w.includes("growing_ten_four_seven_sixteen_fourteen_impossible"));
 for(const name of ["incoming_one_five_eleven_coupled_profile","growing_ten_four_seven_sixteen_fourteen_impossible","actual196_ten_four_fifteen_coupled_descent"])check("named let carries preserved "+name,!/rcases[^\n]*with rfl/.test(dec[name]));
 check("residual returned family open",R.remaining[0].status==="OPEN_ACTUAL_PREDECESSOR_OBLIGATION");
 check("no uniform same-family conclusion",R.not_claimed.includes("closed return to exactly the initial third6/15 family"));
 const P=JSON.parse(B.parent52_api);
 check("parent52 exact source and audit",eq(P.source,I.references.parent52_source)&&eq(P.audit,I.references.parent52_audit));
 check("parent52 genuine remains separately pending",I.parent52_review_status==="GENUINE_REVIEW_PENDING_NATIVE_PENDING"&&P.native_acceptance===false);
 for(const ep of P.endpoints){const t=rawOf(B.parent52_source,ep.split(".").pop());check("parent52 full maps "+ep,P.raw_public_types[ep]===t&&P.raw_expanded_types[ep]===t&&P.full_public_types[ep]===t.trim()&&P.full_expanded_types[ep]===t.trim());check("parent52 imported full audit "+ep,B.parent52_audit.includes("example"+t+":= by"));}
 for(const tag of ["parent44","parent49"]){const q=JSON.parse(B[tag+"_review"]);check(tag+" standard genuine source only",q.schema==="p196-independent-source-api-review-v1"&&q.status==="SOURCE_API_PASS_NATIVE_PENDING"&&q.native_acceptance===false);check(tag+" exact source",q.source_origin_commit===I.references[tag+"_source"].commit&&eq(q.source,I.references[tag+"_source"]));check(tag+" exact audit",q.audit_origin_commit===I.references[tag+"_audit"].commit&&eq(q.audit,I.references[tag+"_audit"]));}
 return{schema:"p196-task52-b1-current-author-source-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,raw_public_types:raw,full_public_types:full,argument_order:orders,explicit_argument_counts:counts,native_processes:0,retained_suite_executions:0,scalar_diagnostic_reexecutions:0,new_scalar_enumerations:0};
}
