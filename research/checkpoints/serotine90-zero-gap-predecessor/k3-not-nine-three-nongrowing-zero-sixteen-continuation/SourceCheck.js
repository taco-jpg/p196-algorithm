
function checkZeroSixteenContinuation433(I,U){
 const P=I.pool,B=r=>P[I.roles[r]].body,rec=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const out=[];function ck(name,f){try{out.push({name,pass:f()===true});}catch(e){out.push({name,pass:false,error:String(e)});}}
 function ht(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===":"&&d===0)return{header:s.slice(0,i).trim(),type:s.slice(i+1).trim()};}throw Error("header colon");}
 function th(s,n){const a=s.indexOf("theorem "+n),b=s.indexOf(" := by\n",a);if(a<0||b<0)throw Error("theorem "+n);return{...ht(s.slice(a+("theorem "+n).length,b)),proof:s.slice(b+7,s.indexOf("\n#print",b)).trim()};}
 function top(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("conjunction");}
 function argc(s){let d=0,a=0,n=0;for(let i=0;i<s.length;i++){if(s[i]==="("){if(d++===0)a=i+1;}else if(s[i]===")"&&--d===0){const x=s.slice(a,i);n+=x.slice(0,x.indexOf(":")).trim().split(/\s+/).length;}}return n;}
 function priv(s,n){const a=s.indexOf("private theorem "+n),b=s.indexOf("\n\n",a);if(a<0)throw Error(n);return s.slice(a,b<0?s.length:b).trim();}
 function examples(s){const at=Array.from(s.matchAll(/^example\b/gm),m=>m.index);return at.map((a,i)=>{const z=i+1<at.length?at[i+1]:s.indexOf("\n#print",a),x=s.slice(a+7,z),b=x.lastIndexOf(" :=");if(b<0)throw Error("audit delimiter");return{...ht(x.slice(0,b)),proof:x.slice(b+3).trim()};});}
 const s=B("source"),a=B("audit"),m=JSON.parse(B("map")),v=JSON.parse(B("inverse")),manual=JSON.parse(B("manual"));
 const name="global_not_nine_three_nongrowing_zero_sixteen_continuation",pn="global_not_nine_three_nongrowing_zero_eleven_fourth_profile";
 const t=th(s,name),p=th(B("parent_source"),pn),parts=top(t.type),ex=examples(a);
 ck("complete direct-body identities",()=>Object.keys(P).length===I.complete_body_count&&Object.entries(P).every(([sha,w])=>sha===w.record.computed_git_blob&&eq(rec(w.body),w.record)));
 ck("selected source identity",()=>I.roles.source==="8cae47cd26591a8718f941764d3bbefc48911176"&&eq(rec(s),I.selected.source));
 ck("selected audit identity",()=>I.roles.audit==="1e9bf63f6d0fcc733a08805fe007d6ede378a446"&&eq(rec(a),I.selected.audit));
 ck("whole original8 header",()=>t.header===p.header&&t.header===m.original_header&&argc(t.header)===8);
 ck("whole literal parent result",()=>parts[0].startsWith("(")&&parts[0].endsWith(")")&&parts[0].slice(1,-1).trim()===p.type&&m.whole_parent_type===p.type);
 ck("single selected parent theorem application",()=>t.proof.split(pn).length-1===1&&t.proof.includes(pn+"\n    t ell W d e g hCommon hK3"));
 ck("returned G2 selector with internal U2eleven",()=>t.proof.includes("intro p L hHistory hEleven hcU hcT hcR hZero hGSixteen")&&t.proof.includes("sixteen_ten_set_conflict (columnSum g W 2)")&&!m.returned_binders.includes("(hUEleven"));
 ck("three imported audit examples",()=>ex.length===3);
 ck("full8 exact type/application",()=>ex[0].header===t.header&&ex[0].type===t.type&&ex[0].proof===name+" t ell W d e g hCommon hK3");
 const ret=m.returned_binders,extra=ret.slice(0,ret.lastIndexOf("\n"));
 ck("full16 exact type/application",()=>argc(ex[1].header)===16&&ex[1].header===t.header+"\n"+extra&&ex[1].type===("columnSum g W 2=16 →\n"+m.new_result).trim()&&ex[1].proof==="("+name+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero");
 ck("full17 exact type/application",()=>argc(ex[2].header)===17&&ex[2].header===t.header+"\n"+ret&&ex[2].type===m.new_result.trim()&&ex[2].proof==="("+name+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGSixteen");
 ck("exact selected audit import and axiom query",()=>a.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation\n")&&a.includes("#print axioms "+name));
 for(const c of m.literal_copies)ck("literal copy:"+c.name,()=>priv(s,c.name)===c.body&&priv(P[c.donor].body,c.name)===c.body);
 ck("literal incoming-start donor span",()=>s.includes(m.additional_literal_span.body)&&P[m.additional_literal_span.donor].body.includes(m.additional_literal_span.body));
 ck("complete manual declaration coverage",()=>manual.new_declarations.length===47&&manual.new_declarations.every(x=>s.includes("private theorem "+x.name))&&m.literal_copies.length===17&&manual.topics.length===12);
 ck("actual history width orientation",()=>B("global_parent").includes("(iterPairs u L 3).1 = W")&&t.proof.includes("have hWL : W=L := hWidth.symm.trans hWidthZero"));
 ck("SAME actual predecessor clock and map",()=>t.proof.includes("numeric196_width_bounds (t-7)")&&t.proof.includes("rw [fourth_predecessor_clock t ht]")&&t.proof.includes("canonical_columns_agree")&&t.proof.includes("exact (hRep i hiNext).symm.trans (hSame i hiNext)"));
 ck("six exact admitted positive-offset applications",()=>s.split("physical_matched_growing_offset").length-1===6&&m.offset_calls.map(x=>x.offset).join(",")==="6,5,7,8,6,8"&&B("IncomingOffsetExistingFull14").includes("(hOffset : 1≤c ∧ c≤8)"));
 ck("actual growing E width and guard indices",()=>B("entry").includes("incoming_width : W + 1 = L")&&t.proof.includes("have hEll : L+1=ell")&&[2,3,4].every(i=>t.proof.includes("hGuardAt "+i+" hEI"+i)));
 ck("actual ThreeProfile exclusions reused",()=>t.proof.includes("(hProfile.three (by rfl) 3 hEI3).2.2.2.1")&&t.proof.includes("(hProfile.three (by rfl) 4 hEI4).2.2.2.1"));
 ck("ThirdData exact G2sixteen specialization",()=>t.proof.includes("rw [hQSixteen] at hThird")&&priv(s,"sixteen_third_forced").includes("ThirdData 7 15 10 1 0 0 11 y v 16 h k n"));
 ck("current carry retained in growing G3 equation",()=>s.includes("(hBalance : e+10*(c+1)=g+16+1+b)")&&t.proof.includes("E 3+10*(carry G 4+1)=G 3+16+1+backCarry G L 3 := hGrow3"));
 ck("thirteen T9 helper retains zero reflected window",()=>priv(s,"sixteen_thirteen_r").includes("(hWindow : 0=(9+b)/10)")&&t.proof.includes("hT.2.2.1) hTW hTE"));
 ck("zero-row lower6 versus upper1",()=>t.proof.includes("sixteen_incoming_seven_lower")&&t.proof.includes("eleven_three_windows_small (u 4)")&&t.proof.includes("sixteen_bounds_conflict (u 4) hLower4 hSmall"));
 ck("thirteen-row incoming and actual guard contradiction",()=>t.proof.includes("sixteen_incoming_eight_lower")&&t.proof.includes("sixteen_thirteen_g")&&t.proof.includes("sixteen_e_conflict (E 4) hE4Lower hE4Upper"));
 ck("sixteen-next actual A and U/T contradiction",()=>t.proof.includes("sixteen_incoming_sixteen")&&t.proof.includes("sixteen_incoming_nine_upper")&&t.proof.includes("sixteen_next_conflict (u 5) (T u L 5)"));
 ck("surviving incoming matched offsets6 and8",()=>t.proof.includes("physical_matched_growing_offset A N 3 5 6")&&t.proof.includes("physical_matched_growing_offset A N 4 6 8"));
 ck("both E phases and free reflectedE5 retained",()=>m.new_result.includes("E 3=6 ∧ E 4=9")&&m.new_result.includes("E 3=7 ∧ E 4=0")&&m.new_result.includes("backCarry E ell 5≤1")&&t.proof.includes("hEPhases⟩"));
 ck("all final witness fields have exact order",()=>t.proof.endsWith("exact ⟨a,N,ha,hWidthA,hAGrow,hActualMap,hA2,hAL3,hMatchSix.1,hMatchSix.2,\n    hMatchEight.1,hMatchEight.2,hUEleven,hT2,hR2,hU3,hT3,hR3,hG3,hU4,hT4,hR4,hG4,\n    hULow3,hTLow3,hRLow3,hUB3,hTB3,hRB3,hUL4,hTL4,hRL4,hUB4,hTB4,hRB4,\n    hUL5,hTL5,hRL5,hUB5,hTB5,hRB5,hE2,hEL2,hEL3,hEL4,hEL5,hEB3,hGL3,hGL4,hGL5,hEPhases⟩"));
 ck("public proof solver-free and no new least induction",()=>!/\bomega\b/.test(t.proof)&&!/\bNat\.find\b|\binduction\b/.test(s));
 ck("two-file complete additive inverse",()=>v.pair_count===2&&v.stage_count===2&&v.position_count===2&&v.whole_body_count===3&&Object.values(v.pool).every(w=>eq(rec(w.body),w.record)));
 for(const q of v.pairs)ck("creation both directions:"+q.role,()=>{const before=v.pool[q.before.computed_git_blob].body,after=v.pool[q.after.computed_git_blob].body,z=q.stages[0],r=q.reverse[0];return q.stages.length===1&&q.reverse.length===1&&z.at_utf8===0&&z.delete===before&&z.insert===after&&r.at_utf8===0&&r.delete===after&&r.insert===before;});
 const bad=out.filter(x=>!x.pass);
 return{schema:"p196-zero-sixteen-author-source-checks433-v1",status:bad.length?"FAIL_BOUNDED_SOURCE_COMPARISON":"PASS_BOUNDED_SOURCE_COMPARISON_NATIVE_UNRUN",counts:{total:out.length,passed:out.length-bad.length,failed:bad.length},observations:out,failures:bad,manual_declarations:47,manual_topics:12,operations:{new_bounded_comparison:1,ancestor_replay:0,native:0,finite_enumeration:0}};
}
