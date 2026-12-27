"use strict";
function verifyRemainingMaskIncomingProfiles(x) {
 const U=Function(x.utility.body+";return P196RawDataBytes;")(),checks=[];
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),ident=o=>({bytes:o.bytes,computed_git_blob:o.computed_git_blob,sha256:o.sha256});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(s,r)=>eq(id(s),r),norm=s=>s.replace(/\s+/g," ").trim(),count=(s,t)=>s.split(t).length-1;
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error("FAIL: "+name);};
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 function args(h){let i=h.indexOf("\n"),out=[];for(;;){while(i<h.length&&/\s/.test(h[i]))i++;if(h[i]!=="(")return out;const a=++i;let d=1;for(;i<h.length;i++){if(h[i]==="(")d++;else if(h[i]===")")d--;if(!d)break;}out.push(...h.slice(a,i).split(":")[0].trim().split(/\s+/));i++;}}
 function code(s){let out="",d=0,l=false,q=false,e=false;for(let i=0;i<s.length;i++){const a=s[i],b=s[i+1];if(l){if(a==="\n"){l=false;out+="\n";}continue;}if(d){if(a==="/"&&b==="-"){d++;i++;}else if(a==="-"&&b==="/"){d--;i++;}else if(a==="\n")out+="\n";continue;}if(q){if(e)e=false;else if(a==="\\")e=true;else if(a==='"')q=false;continue;}if(a==='"')q=true;else if(a==="-"&&b==="-"){l=true;i++;}else if(a==="/"&&b==="-"){d=1;i++;}else out+=a;}if(d||q)throw Error("source lexical boundary");return out;}
 function patch(s,t,rev=false){const a=rev?t.new:t.old,b=rev?t.old:t.new;if(s.slice(t.position,t.position+a.length)!==a)throw Error("span");return s.slice(0,t.position)+b+s.slice(t.position+a.length);}
 ck("complete source input",x.schema==="p196-remaining-mask-eight-family-author-input-v1");
 ck("exact byte utility",same(x.utility.body,x.utility.identity)&&x.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const f=new Map(x.files.map(o=>[o.kind,o])),mods=new Map(x.sources.map(o=>[o.module,o])),pins=new Map([...x.sources,...x.donors].map(o=>[o.computed_git_blob,o]));
 ck("eight complete files",f.size===8&&x.files.length===8&&new Set(x.files.map(o=>o.path)).size===8);
 for(const o of x.files)ck("whole file "+o.kind,same(o.body,ident(o)));
 ck("two complete selected sources",x.sources.length===2&&mods.size===2);
 for(const o of x.sources){ck("whole source "+o.module,same(o.body,ident(o)));ck("source imports "+o.module,eq(imports(o.body),o.imports));}
 for(const o of x.donors)ck("complete copy donor "+o.module,same(o.body,ident(o)));
 const api=JSON.parse(f.get("api").body),ty=JSON.parse(f.get("types").body),cl=JSON.parse(f.get("closure").body),iv=JSON.parse(x.inverse.body),s=f.get("source").body,audit=f.get("audit").body,h=ty.full_header;
 const names=["q","t","Q","T","e","f","hq","hQT","hqt","hT","he","hf","h0","h1","h2","h3","h4","h5","h6"];
 ck("selected source",f.get("source").computed_git_blob==="3253404413adc5c599bfe6c6ef9eee2092a4f5cb");
 ck("selected audit",f.get("audit").computed_git_blob==="d436cc6258d199a8c4b57a577ebdc79eb47d42c3");
 ck("full19 scope",eq(api.scope,{new_modules:1,full_endpoints:1,explicit_arguments:19})&&eq(args(h),names)&&eq(api.target.arguments,names)&&eq(ty.arguments.map(o=>o.name),names));
 ck("whole public header",count(s,h+" := by")===1&&api.target.full_header===h);
 ck("whole imported header",ty.full_imported_header===h.replace(/^theorem\s+\S+/,"example")&&count(audit,ty.full_imported_header+" := by")===1);
 ck("complete imported call",norm(audit).includes(norm("exact @"+api.target.endpoint+" "+names.join(" "))));
 ck("complete result retained",ty.full_result===h.slice(h.indexOf(" :\n")+3));
 ck("axiom print sites",s.includes("#print axioms ten_four_six_six_thirteen_incoming_profiles")&&audit.includes("#print axioms "+api.target.endpoint));
 ck("one public/five private",(code(s).match(/^theorem /gm)||[]).length===1&&(code(s).match(/^private theorem /gm)||[]).length===5);
 ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(code(s)));
 ck("Foundation-only import",eq(imports(s),["P196.Foundations.LychrelDigitSums"]));
 const caller=h.slice(0,h.indexOf(" :\n"));
 ck("no caller age/clock",!/\bcarry\b|\borbit\b|\bCanonical\b/.test(caller)&&api.physical_caller.caller_clock_assumptions.length===0&&api.physical_caller.caller_age_assumptions.length===0);
 for(const t of ["(hq : Admissible Q q)","(hQT : nextWidth q Q = T)","(hqt : ∀ i, i < T → nextColumns q Q i = t i)","(hT : 8 ≤ T) (he : e ≤ 1) (hf : f ≤ 1)","(h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)","(h3 : t 3 = 6) (h4 : t 4 = 13)","(h5 : t 5 = 7+9*e) (h6 : t 6 = 8+9*f)"])ck("physical caller "+t,caller.includes(t));
 ck("both clocks and exact widths",h.includes("(carry q Q = 0 ∧ Q = T ∧")&&h.includes("(carry q Q = 1 ∧ Q+1 = T ∧"));
 ck("six bounded actual witnesses",h.includes("∃ a b c d z r : Nat")&&norm(h).includes("a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ z ≤ 1 ∧ r ≤ 1")&&ty.growing_witness_count===6);
 ck("actual witness constructor",norm(s).includes(norm("refine ⟨carry q (Q-2), carry q (Q-3), carry q (Q-4), carry q (Q-5), carry q (Q-6), carry q (Q-7), hHi2B, hHi3B, hHi4B, hHi5B, hHi6B, hHi7B, ?_, ?_⟩")));
 for(const t of ["[5,2,3,3,6,13+5*e,13+5*f-10*e]","[0,0,0,0,0,0,1,1-e]","[0,0,0,0,0,1,1-e,1-f]","[1,1,a,b,c,d,z,r]","[9,14,1+9*a,5+9*b,17,9,7]","[0,0,1,a,b,1,1,0]","[9,14,1+9*a,5+9*b,8+9*c,8+9*d,9*f+9*z]","[0,0,1,a,b,c,d,z]","e = 0 ∧ f = 1 ∧ c = 1 ∧ d = 0 ∧ z = 0 ∧ 8 ≤ Q","(f = 0 → z ≤ d ∧ z ≤ r)","(f = 1 → d ≤ z ∧ r ≤ z)"])ck("complete profile "+t,h.includes(t));
 ck("all7/8/8 shapes",eq(ty.profile_shapes,{nongrowing:[7,8,8],growing_e0:[7,8,8],growing_e1:[7,8,8]}));
 for(const t of [
 "have hQMin : 7 ≤ Q := by","by_cases hNG : carry q Q = 0",
 "growing_prefix_actual_ports q Q hq (by omega) hG qOut0 qOut1 qOut2 qOut3 qOut4",
 "q 2 = 1+9*carry q (Q-2)","q 3 = 5+9*carry q (Q-3)","q 4 = 8+9*carry q (Q-4)",
 "have hCuts : carry q (Q-4) = 1 ∧ carry q (Q-5) = 0",
 "have hq5 : q 5 = 9 := by omega","have hLo6 : carry q 6 = 1 := by omega",
 "have hZ : carry q (Q-6) = 0 := by omega","have hfOne : f = 1 := by omega",
 "have hq6 : q 6 = 7 := by omega","have hLo7 : carry q 7 = 0 := by omega",
 "have hRoom : 8 ≤ Q := by","by_cases hSeven : Q = 7",
 "have hBad : carry q 7 = 1 := by simpa only [hSeven] using hG",
 "have hPair5 : q 5 = 8+9*carry q (Q-5) ∧ carry q 6 = carry q (Q-5)",
 "have hPair6 : q 6 = 9*f+9*carry q (Q-6) ∧ carry q 7 = carry q (Q-6)",
 "have hFZero : f = 0 → carry q (Q-6) ≤ carry q (Q-5) ∧",
 "have hFOne : f = 1 → carry q (Q-5) ≤ carry q (Q-6) ∧",
 "have hBack6 : carry q (Q-6) = (q 6 + carry q (Q-7)) / 10",
 "have hLow7Eq : carry q 7 = (q 6 + carry q 6) / 10 := rfl",
 "simp only [Nat.reduceAdd] at hEmit6",
 "refine Or.inl ⟨he0, hfOne, hC, hD, hZ, hRoom, ?_, ?_⟩",
 "refine Or.inr ⟨he1, ?_, ?_, hFZero, hFOne⟩"
 ])ck("physical proof "+t,s.includes(t));
 ck("all seven NG cell calls",(s.match(/^      folded_step /gm)||[]).length===7);
 for(let j=0;j<7;j++){const p="q"+j;ck("explicit index normalization "+p,s.includes("simp only [Nat.reduceAdd] at "+p+"LoB "+p+"HiB "+p+"Low "+p+"High "+p+"Emit"));}
 ck("new private full header",count(s,ty.new_private_header+" := by")===1);
 const ng=api.result.nongrowing,gr=api.result.growing;
 ck("NG metadata preserves all arrays",eq(ng.coefficients,["5","2","3","3","6","13+5*e","13+5*f-10*e"])&&eq(ng.low,["0","0","0","0","0","0","1","1-e"])&&eq(ng.high,["0","0","0","0","0","1","1-e","1-f"]));
 ck("G metadata preserves real bits",eq(gr.witnesses,["a","b","c","d","z","r"])&&eq(gr.actual_high,["1","1","a","b","c","d","z","r"]));
 ck("G e0 exact tail and derived room",eq(gr.sixth_bit_zero.actual_cuts,["c=1","d=0","z=0"])&&gr.sixth_bit_zero.derived_room==="8≤Q"&&eq(gr.sixth_bit_zero.coefficients.slice(4),["17","9","7"]));
 ck("G e1 final correlations",eq(gr.sixth_bit_one.correlations,["f=0 → z≤d ∧ z≤r","f=1 → d≤z ∧ r≤z"]));
 ck("whole inverse identity",same(x.inverse.body,x.inverse.identity));
 ck("whole inverse counts",eq(iv.counts,{whole_creations:8,full_header_transforms:1,literal_helper_copies:4,indented_proof_correspondences:1}));
 for(const o of iv.creation_pairs){ck("whole creation "+o.kind,same(o.before,o.before_identity)&&same(o.after,o.after_identity));ck("creation target "+o.kind,o.before===""&&o.after===f.get(o.kind).body);}
 ck("header inverse both directions",patch(iv.header_transform.before,iv.header_transform)===iv.header_transform.after&&patch(iv.header_transform.after,iv.header_transform,true)===iv.header_transform.before);
 ck("header source/audit coupling",iv.header_transform.before===h&&iv.header_transform.after===ty.full_imported_header);
 for(const o of iv.literal_copies){const d=pins.get(o.donor_identity.computed_git_blob);ck("whole helper donor "+o.name,d&&same(d.body,o.donor_identity));ck("literal helper "+o.name,d.body.slice(o.donor_start,o.donor_start+o.text.length)===o.text&&s.slice(o.target_start,o.target_start+o.text.length)===o.text);}
 for(const o of iv.proof_correspondences){const d=pins.get(o.donor_identity.computed_git_blob);ck("whole common-prefix donor",d&&same(d.body,o.donor_identity));ck("exact common-prefix positions",d.body.slice(o.donor_start,o.donor_start+o.before.length)===o.before&&s.slice(o.target_start,o.target_start+o.after.length)===o.after);ck("two-space shift both directions",o.before.split("\n").map(l=>l.startsWith("  ")?l.slice(2):l).join("\n")===o.after&&o.after.split("\n").map(l=>l?"  "+l:l).join("\n")===o.before);}
 const edges=x.sources.flatMap(o=>o.imports.filter(m=>m!=="Std").map(m=>({from:o.module,to:m}))),order=new Map(cl.topological_build_order.map((m,i)=>[m,i]));
 ck("two-node one-edge closure",cl.project_nodes===2&&cl.project_edges===1&&eq(edges,cl.edges)&&order.size===2&&edges.every(e=>mods.has(e.to)&&order.get(e.to)<order.get(e.from)));
 ck("exact Foundation source",x.sources[0].computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("copied sources are not imports",x.donors.every(o=>!imports(s).includes(o.module))&&cl.copy_donors_not_imported.length===4);
 ck("one new module",eq(cl.new_source_build_order,[api.target.module]));
 ck("no native/runtime/base authority",api.native===null&&api.runtime===null&&api.base_commit===null&&cl.native===null&&cl.runtime===null&&cl.base_commit===null);
 ck("future SAME attachment only",api.actual_attachment.wrapper_source===null&&api.actual_attachment.original18_new_premises===0&&api.actual_attachment.branch==="sa=sb=sc=0, sd=1");
 ck("exact original graph bytes",same(x.exploration.body,x.exploration.identity)&&x.exploration.identity.computed_git_blob==="fcbbd2d5a8183bcdd2a1ff07a1dc82cfa5e701f9");
 ck("exact previous depth4 extract",same(x.prior_extract.body,x.prior_extract.identity)&&x.prior_extract.identity.computed_git_blob==="8d984e8a413242dffa8a7d31773e6c00d283390c");
 const graph=JSON.parse(x.exploration.body),extract=JSON.parse(x.prior_extract.body),read=JSON.parse(f.get("graph_read").body),masks=[8,24,40,56];
 const expected=masks.map(mask=>{const root=graph.roots.find(r=>r.mask===mask);return {root,edges:graph.graph[root.key]};});
 ck("recorded first-edge lists only",eq(read.masks,masks)&&eq(read.recorded_first_edges,expected));
 ck("unchanged previous depth4 summaries",eq(read.recorded_depth4_summaries,extract.surviving_roots.filter(r=>masks.includes(r.mask))));
 ck("recorded8 NG only",expected[0].edges.growing.length===0);
 ck("recorded24/40/56 retain both clocks",expected.slice(1).every(o=>o.edges.nongrowing.length>0&&o.edges.growing.length>0));
 ck("no new inversion or native execution",x.exploration.algorithm_execution===false&&x.no_new_enumeration===true&&x.native_execution===false&&read.algorithm_execution===false&&read.new_enumeration===false);
 return{schema:"p196-remaining-mask-eight-family-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,failed_count:0,scope:api.scope,graph:{nodes:2,edges:1},source:api.target.source,audit:api.target.audit,checks,qualification:"Static full19 source/interface/correlated-profile/inverse checks with read-only saved-graph comparisons. No Lean, provider, native, ref change, original18 wrapper, local realization or global invariant is claimed."};
}
