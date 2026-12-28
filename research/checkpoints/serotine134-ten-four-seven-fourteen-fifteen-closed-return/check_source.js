function checkTask52C(B,I,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=B.source,A=B.audit,ns=I.module,D=JSON.parse(B.donors),E=JSON.parse(B.extension),R=JSON.parse(B.residuals),T=JSON.parse(B.status);
 const rawOf=(s,n)=>{const p="theorem "+n,a=s.indexOf(p);if(a<0)throw Error("missing "+n);const b=s.indexOf(":= by",a+p.length);if(b<0)throw Error("missing proof");return s.slice(a+p.length,b);};
 const binders=raw=>{const out=[];let i=0;while(i<raw.length){while(/\s/.test(raw[i]||""))i++;if(raw[i]!=="(")break;let j=i+1,d=1;for(;j<raw.length&&d;j++){if(raw[j]==="(")d++;else if(raw[j]===")")d--;}if(d)throw Error("binder");const g=raw.slice(i+1,j-1),c=g.indexOf(":");if(c<0)throw Error("colon");out.push(...g.slice(0,c).trim().split(/\s+/));i=j;}return out;};
 const declarations=s=>{const ms=[...s.matchAll(/^(?:(private) )?(theorem|def) (\w+)/gm)],out={};for(let i=0;i<ms.length;i++){let b=s.slice(ms[i].index,ms[i+1]?.index??s.length);const e=b.indexOf("\nend ");if(e>=0)b=b.slice(0,e);b=b.replace(/\n\/--[\s\S]*$/,"").trimEnd();out[ms[i][3]]=b;}return out;};
 const dec=declarations(S),parentDec=Object.fromEntries(["parent44_source","parent52_source","parentB_source"].map(k=>[k,declarations(B[k])]));
 check("23 complete ordinary references",Object.keys(I.references).length===23&&Object.keys(B).length===23);
 for(const[k,r]of Object.entries(I.references)){check("whole input "+k,eq(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));check("immutable ordinary locator "+k,/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&!/ORIGINAL_LOG|\.olean$|\.tar$|\.zip$|\.bin$/.test(r.path));}
 check("actual core source and audit",I.source_core===I.references.source.commit&&I.source_core===I.references.audit.commit);
 check("actual sole parent",I.actual_core_readback.parent===I.source_parent&&I.actual_core_readback.exact_single_parent===true);
 check("actual tree bound",I.actual_core_readback.source_tree===I.source_tree);
 check("exact nine source additions",I.actual_core_readback.all9Add===true&&I.actual_core_readback.complete_files.length===9);
 for(const r of I.actual_core_readback.complete_files){check("complete core readback "+r.path,r.whole_read_exact===true&&r.actual_git_blob===r.git_blob);const key=Object.keys(I.references).find(k=>I.references[k].path===r.path&&I.references[k].commit===I.source_core);check("core readback pin "+r.path,!!key&&eq(H(B[key]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
 check("source only status",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.native_acceptance===false&&T.independent_review===false);
 check("no prior or new scalar execution",T.scalar_diagnostic_executions===0&&T.old_suite_executions===0&&I.new_scalar_diagnostics===0);
 const imports=["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier","P196.Actual196NongrowthAdjacency.TenThirteenSixFifteenTerminalCut","P196.Actual196NongrowthAdjacency.TenFourSixFifteenReturnFrontier","P196.Actual196NongrowthAdjacency.TenFourFifteenCoupledReturnFrontier"];
 check("fixed six source imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),imports));
 check("sole complete audit import",A.startsWith("import "+ns+"\n")&&(A.match(/^import /gm)||[]).length===1);
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("fixed source/audit option "+x,S.includes(x)&&A.includes(x));
 check("no holes or unavailable tactics",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S.replace(/^#print axioms.*$/gm,"")));
 check("28 complete declarations",Object.keys(dec).length===28);
 check("two public endpoints",(S.match(/^theorem /gm)||[]).length===2);
 check("20 literal donors",D.count===20&&D.declarations.length===20);
 for(const d of D.declarations){const key=Object.keys(parentDec).find(k=>I.references[k].commit===d.source_commit&&I.references[k].path===d.source_path);check("donor actual origin "+d.name,!!key);check("donor complete original body "+d.name,!!key&&parentDec[key][d.name]===d.body);check("current donor literal "+d.name,dec[d.name]===d.body&&d.adaptation==="literal complete declaration");check("donor complete pin "+d.name,eq(H(d.body),d.pin));}
 const G=D.adapted_growing_exclusion;
 check("growth adaptation actual source",G.source===I.references.parentB_source.commit&&G.path===I.references.parentB_source.path);
 check("growth whole before body",G.before.trimEnd()===parentDec.parentB_source.growing_ten_four_seven_sixteen_fourteen_impossible);
 check("growth whole after body",G.after.trimEnd()===dec.growing_ten_four_seven_high_fourth_impossible);
 check("growth adaptation explicitly separated",D.qualification.includes("adaptation")&&D.qualification.includes("not a literal donor"));
 const raw={},full={},orders={},counts={};
 for(const ep of I.endpoints){const n=ep.slice(ns.length+1),t=rawOf(S,n);raw[ep]=t;full[ep]=t.trim();orders[ep]=binders(t);counts[ep]=orders[ep].length;
  check("complete public raw length "+n,H(t).bytes===I.raw_type_lengths[ep].utf8_bytes&&t.length===I.raw_type_lengths[ep].characters);
  check("exact caller order "+n,eq(orders[ep],I.argument_order[ep]));
  check("whole imported type and application "+n,A.includes("example"+t+":= by\n  exact "+ep+" "+orders[ep].join(" ")+"\n"));
  check("one source diagnostic "+n,S.split("#print axioms "+ep).length===2);
  check("one audit diagnostic "+n,A.split("#print axioms "+ep).length===2);
  let d=0,good=true;for(const c of t){if(c==="(")d++;if(c===")"){d--;if(d<0)good=false;}}check("full parenthesis structure "+n,good&&d===0);
 }
 check("raw3815/18676",eq(Object.values(raw).map(t=>H(t).bytes),[3815,18676]));
 check("callers11/9",eq(Object.values(counts),[11,9]));
 const parentRaw=rawOf(B.parentB_source,I.parentB_endpoint.split(".").pop()),wrap=raw[I.endpoints[1]];
 check("whole13440-byte parent",parentRaw===I.parentB_raw_type&&parentRaw===E.parent_raw_type&&H(parentRaw).bytes===13440);
 check("current full wrapper raw",wrap===E.current_raw_type);
 check("one exact parent frame",E.frame.count===1&&parentRaw.split(E.frame.before).length===2&&wrap.split(E.frame.after).length===2);
 check("forward whole parent extension",parentRaw.replace(E.frame.before,()=>E.frame.after)===wrap);
 check("inverse whole parent recovery",wrap.replace(E.frame.after,()=>E.frame.before)===parentRaw);
 check("exact5236-byte insertion",H(wrap).bytes-H(parentRaw).bytes===5236&&E.inserted_bytes===5236);
 for(const x of ["(W = 8 → c = 1)","(b = 0 → c = 1 →","[9,14,2+9*a,7+9*b]","[10,4+9*a,6+9*b,5+2*e+9*c]","(b = 1 →","[0,1,0,0,(e+c)%2]","[0,0,1,1,1-e*c]","u3 = 0 → v3 = 1 → e*c = 0"])check("full retained or guarded field "+x,wrap.includes(x));
 const grow=dec.growing_ten_four_seven_high_fourth_impossible;
 for(const x of ["(h2 : nextColumns p L 2 = 7)","(h3 : 13 ≤ nextColumns p L 3)","have hp0 : p 0 = 9","have hl1 : carry p 1 = 0","have hh1 : carry p (L-1) = 1","growing_ten_four_second_scalar (p 1) a","growing_ten_four_seven_third_scalar (p 2) a v","simp only [hp1,hl1,Nat.reduceAdd,Nat.reduceDiv]","have hl3 : carry p 3 = a","have hr3 : (2+9*a+v)%10 ≤ 3","Nat.mod_lt (p 3+a)"])check("growth same-column obligation "+x,grow.includes(x));
 check("growth no generalized third bit",!/\bu\b/.test(grow));
 const scalar=dec.ng_zero_one_fourteen_fifteen;
 for(const x of ["NgCell x 0 1 (14+z) l h","x = 17 ∧ l = 1 ∧ h = z","z = 0 ∨ z = 1","rcases hzCases with rfl | rfl","all_goals refine ⟨?_,?_,?_⟩ <;> omega"])check("new scalar symbolic obligation "+x,scalar.includes(x));
 const profiles=[
 ["incoming_ten_four_seven_fourteen_fifteen_profile","[5,2,3,17]","[0,0,0,0,1]","[0,0,0,1,z]","growing_ten_four_seven_high_fourth_impossible","ng_zero_one_fourteen_fifteen"],
 ["incoming_five_two_three_seventeen_profile","[2,11,1,8]","[0,0,1,0,0]","[0,1,0,0,1]","five_two_forces_nongrowing","ng_one_zero_three_seven _ _ _ 0"],
 ["incoming_two_eleven_one_eight_profile","[1,5,10,13]","[0,0,0,1,1]","[0,0,1,1,1]","two_eleven_small_third_forces_nongrowing p L 1","ng_zero_one_one"]
 ];
 for(const [n,...xs]of profiles){for(const x of xs)check("complete profile "+n+" : "+x,dec[n].includes(x));check("profile keeps all four conjuncts "+n,dec[n].includes("refine ⟨hng,?_,?_,?_⟩"));check("profile complete low carries "+n,dec[n].includes("show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4"));check("profile complete high carries "+n,dec[n].includes("hng,hh1,hh2,hh3,hh4"));}
 check("last exact one-one-eight cell",dec.incoming_two_eleven_one_eight_profile.includes("ng_cell p L 3 1 1 8")&&dec.incoming_two_eleven_one_eight_profile.includes("p 3 = 13 ∧ carry p 4 = 1 ∧ carry p (L-4) = 1"));
 const three=dec.actual_ten_four_seven_fourteen_fifteen_three_ng;
 for(const [n,v,clock]of [["P","p1","k"],["Q","q1","(k-1)"],["R","r1","((k-1)-1)"]]){check("SAME actual predecessor "+n,three.includes("actual_predecessor "+clock+" W "));check("original whole join retained "+n,three.includes("hnext"+n+",hjoin"+n+",hpre"+n+",hlow"+n+",hhigh"+n));check("four inherited output joins "+n,[0,1,2,3].every(i=>three.includes("hjoin"+n+" "+i+" (by omega)")));}
 for(const [n,v]of [["P","L"],["Q","M"],["R","N"]]){check("NG width equality "+n,three.includes("simpa only [nextWidth,if_pos hng"+n+"] using hnext"+n));check("actual width substitution "+v,three.includes("subst "+v));}
 const ret=dec.actual196_ten_four_seven_fourteen_fifteen_closed_return;
 for(const x of ["actual_ten_four_seven_fourteen_fifteen_three_ng k W d z hz","TenFourSevenNineReturnFrontier.actual196_one_five_ten_eleven_thirteen_incoming","(((k-1)-1)-1) W r1 1 (by decide) hcanR hW","TenThirteenSixFifteenTerminalCut.actual196_ten_thirteen_six_fifteen_family_impossible","(W-1) s1 b2 1 c2 hbb2 (by decide) hcb2","TenFourSixFifteenReturnFrontier.actual196_ten_four_six_fifteen_width_lower","have hW9 : 9 ≤ W","[10,4+9*a2,6+9*b2,7+9*c2]","hpreS',hlowS,hhighS,hboundary,ha0"])check("closed return same-history obligation "+x,ret.includes(x));
 const w=dec.actual196_ten_four_seven_nine_guarded_closed_return_frontier;
 for(const x of ["TenFourFifteenCoupledReturnFrontier.actual196_ten_four_seven_nine_coupled_low_second_frontier","hNG hngP e he h3P","hboundary,ha0,hwidth,hclosed,hB1","hB1 hb1","hcanS2,haS2,hgS2,hnextS2,hjoinS2,hpreS2,hlowS2,hhighS2,ha30","intro hu0 hv1 hprod","actual196_ten_four_seven_fourteen_fifteen_closed_return","((((((((k-1)-1)-1)-1)-1)-1)-1)-1) ((W-1)-1) s2 c hcb hcanS2","rw [hv1,hprod] at hs3"])check("full parent guarded application "+x,w.includes(x));
 check("guard stays inside existing actual s2",E.mapping.d==="s2"&&E.mapping.z==="c"&&E.mapping.W==="((W-1)-1)"&&E.guard==="u3 = 0 → v3 = 1 → e*c = 0");
 check("source keeps original e*c product",wrap.includes("5+c+e*c+9*v3")&&wrap.includes("e*c = 0"));
 check("residual guard exact",R.parent_guard.guard==="u3=0 ∧ v3=1 ∧ e*c=0"&&R.parent_guard.specialization==="z=c");
 check("residual excludes global conclusions",R.prohibited_conclusions.length===2&&R.retained_without_new_resolution.some(x=>x.includes("u3=1, v3=0, or e*c=1")));
 check("new return width decrease",R.closed_port.minimum_width===9&&R.closed_port.steps[3].width==="W-1"&&R.closed_port.steps[3].family_parameter==="Task52 e_new=1");
 check("unexecuted finite evidence",R.new_scalar_censuses===0&&R.old_suite_executions===0&&R.native_processes===0);
 for(const tag of ["parent44","parent49","parent52","parentB"]){
  const P=JSON.parse(B[tag+"_api"]);
  for(const which of ["source","audit"]){const ref=I.references[tag+"_"+which],pin=P[which];check(tag+" exact "+which,tag==="parent44"?ref.path.endsWith("/"+pin.path)&&eq(H(B[tag+"_"+which]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}):eq(pin,ref));}
  for(const ep of (tag==="parent44"?Object.keys(P.raw_public_types):P.endpoints)){const t=rawOf(B[tag+"_source"],ep.split(".").pop());check(tag+" complete four maps "+ep,P.raw_public_types[ep]===t&&P.raw_expanded_types[ep]===t&&P.full_public_types[ep]===t.trim()&&P.full_expanded_types[ep]===t.trim());check(tag+" complete imported audit "+ep,B[tag+"_audit"].includes("example"+t+":= by"));}
 }
 for(const tag of ["parent44","parent49"]){const q=JSON.parse(B[tag+"_review"]);check(tag+" exact current genuine source only",q.schema==="p196-independent-source-api-review-v1"&&q.status==="SOURCE_API_PASS_NATIVE_PENDING"&&q.native_acceptance===false);check(tag+" genuine source identity",q.source_origin_commit===I.references[tag+"_source"].commit&&eq(q.source,I.references[tag+"_source"]));check(tag+" genuine audit identity",q.audit_origin_commit===I.references[tag+"_audit"].commit&&eq(q.audit,I.references[tag+"_audit"]));}
 check("pending dependencies stay qualified",I.parent52_review_status==="GENUINE_REVIEW_PENDING_NATIVE_PENDING"&&I.parentB_review_status==="GENUINE_REVIEW_PENDING_NATIVE_PENDING"&&T.original_parent_genuine_status.Task52b==="GENUINE_REVIEW_PENDING_NATIVE_PENDING");
 return{schema:"p196-task52-guarded-return-current-author-source-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,raw_public_types:raw,full_public_types:full,argument_order:orders,explicit_argument_counts:counts,native_processes:0,retained_suite_executions:0,scalar_diagnostic_reexecutions:0,new_scalar_enumerations:0};
}
