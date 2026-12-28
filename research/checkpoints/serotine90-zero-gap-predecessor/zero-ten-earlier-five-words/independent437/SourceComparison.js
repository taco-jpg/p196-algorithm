function compareActualEarlierFiveWords437(J,U){
 const rows=[];
 const add=(id,label,f)=>{try{rows.push({id,label,status:f()?"PASS":"FAIL"});}catch(e){rows.push({id,label,status:"ERROR",error:String(e)});}};
 const norm=s=>s.replace(/\s+/g,""),same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=w=>same(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record);
 const I=JSON.parse(J.author_input.body),H=JSON.parse(J.author_history.body),R=JSON.parse(J.author_review.body);
 const get=k=>I.pool[I.roles[k]],S=get("source").body,A=get("audit").body;
 const P=Function(J.parser.body+";return parseDH16Declaration;")(),AP=Function(J.audit_parser.body+";return parseZeroSixteenAudits437;")();
 const name="global_not_nine_three_nongrowing_zero_ten_earlier_five_words",parent="global_not_nine_three_nongrowing_zero_ten_earlier_nine_strip";
 const D=P(S,name),PD=P(get("parent_source").body,parent),ads=AP(A),pads=AP(get("parent_audit").body);
 const M=JSON.parse(get("map").body),V=JSON.parse(get("inverse").body),F=JSON.parse(get("first").body),C=I.construction;
 function unwrap(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function splitAnd(s){s=unwrap(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("Missing top-level conjunction");}
 function selected(s){const m="∃ (a : Nat→Nat) (N : Nat),",i=s.indexOf(m);if(i<0||s.indexOf(m,i+1)>=0)throw Error("Nonunique existential boundary");return{inlets:s.slice(0,i),result:s.slice(i)};}
 const prior=splitAnd(PD.result),next=splitAnd(D.result),oldSel=selected(prior[1]),newSel=selected(next[1]);
 const names=(D.proof.match(/obtain ⟨([\s\S]*?)⟩ :=\s*hParent\.2/)||[])[1]?.split(",").map(x=>x.trim());
 const returned=(D.proof.match(/refine ⟨(a,N,[\s\S]*?)⟩/)||[])[1]?.split(",").map(x=>x.trim());
 const full8=["t","ell","W","d","e","g","hCommon","hK3"],nine=["p","L","hHistory","hEleven","hcU","hcT","hcR","hZero","hGTen"];
 const words=[
 {coefficients:[5,3,2,4,9],low5:0,back5:1},
 {coefficients:[5,3,2,4,14],low5:1,back5:1},
 {coefficients:[5,7,12,4,4],low5:0,back5:1},
 {coefficients:[5,7,12,9,4],low5:0,back5:0},
 {coefficients:[5,7,12,9,9],low5:1,back5:0}
 ];
 const wordText=words.map(w=>"("+w.coefficients.map((v,k)=>"columnSum b K "+k+"="+v).concat(["carry (columnSum b K) 5="+w.low5,"backCarry (columnSum b K) K 5="+w.back5]).join(" ∧ ")+")").join(" ∨ ");
 const expectedCondition="(columnSum p L j=7 → L=2*j+3 → ("+wordText+"))";
 const helpers=["five_zero_one","five_zero_zero","five_one_zero"],manual=JSON.parse(J.manual.body);
 add("01","Complete frozen independent wrappers authenticate",()=>[J.author_input,J.author_index,J.author_review,J.author_history,J.parent_peer_index,J.parent_peer_review,J.parser,J.audit_parser,J.manual].every(auth));
 add("02","All19 direct author-pool bodies authenticate",()=>Object.keys(I.pool).length===19&&Object.entries(I.pool).every(([sha,w])=>auth(w)&&w.record.computed_git_blob===sha));
 add("03","Exact selected source/audit pins",()=>I.roles.source==="5737d29aa8bae178825021800fe432294ac894fb"&&I.roles.audit==="65ca86aa722fd771e595fd6701a76a13ee406f76");
 add("04","FirstComplete preserves both full selected wrappers",()=>auth(F.source)&&auth(F.audit)&&F.source.body===S&&F.audit.body===A);
 add("05","Construction preserves literal selected statement/proof",()=>norm(C.result)===norm(D.result)&&norm("by\n"+C.public_proof)===norm(D.proof)&&norm(C.helpers)===norm(helpers.map(n=>P(S,n).declaration).join("\n")));
 add("06","Complete2/2/2/3 inverse body closure",()=>V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.pooled_bodies===3&&V.pairs.length===2&&Object.keys(V.pool).length===3&&Object.values(V.pool).every(auth));
 add("07","Both creation spans reproduce whole selected bodies",()=>V.pairs.every(x=>x.offset===0&&x.removed===""&&V.pool[x.before].body===""&&x.inserted===V.pool[x.after].body)&&V.pairs[0].after===I.roles.source&&V.pairs[1].after===I.roles.audit);
 add("08","Literal original8 header and operands",()=>D.header===PD.header&&JSON.stringify(D.args)===JSON.stringify(full8));
 add("09","Whole parent result retained as first conjunct",()=>norm(unwrap(next[0]))===norm(unwrap(PD.result)));
 add("10","Same returned9 history inlets",()=>norm(newSel.inlets)===norm(oldSel.inlets)&&JSON.stringify(ads[1].args)===JSON.stringify(full8.concat(nine)));
 add("11","All97 parent fields selected on SAME witnesses",()=>names?.length===97&&JSON.stringify(names)===JSON.stringify(M.retained_names)&&JSON.stringify(names)===JSON.stringify(C.retained_names));
 add("12","Same97 returned with exactly one new field",()=>returned?.length===98&&JSON.stringify(returned.slice(0,97))===JSON.stringify(names)&&returned[97]==="?_");
 add("13","Entire old selected result plus exactly new implication",()=>norm(newSel.result)===norm(oldSel.result+" ∧ "+expectedCondition)&&norm(newSel.result)===norm(M.applied_result));
 add("14","Full8 audit includes complete exact result",()=>ads.length===2&&JSON.stringify(ads[0].args)===JSON.stringify(full8)&&norm(ads[0].header)===norm(D.header)&&norm(ads[0].result)===norm(D.result));
 add("15","Full17 audit header and existential result literal",()=>norm(ads[1].header)===norm(pads[1].header)&&norm(ads[1].result)===norm(newSel.result));
 add("16","Both audit applications and correct local/qualified queries",()=>norm(ads[0].proof)===norm("by exact "+name+" t ell W d e g hCommon hK3")&&norm(ads[1].proof)===norm("by exact ("+name+" t ell W d e g hCommon hK3).2 "+nine.join(" "))&&S.includes("#print axioms "+name+"\n")&&A.includes("#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierFiveWords."+name));
 add("17","Single exact parent call and selected-history application",()=>D.proof.split("Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNineStrip."+parent).length===2&&norm(D.proof).includes(norm(M.parent_call))&&norm(D.proof).includes(norm(M.consequent_call)));
 add("18","Only existing midpoint conditions supply14<=j",()=>D.proof.includes("intro hSeven hMinimal")&&D.proof.includes("have hj14 : 14≤j := (hMidB hSeven hMinimal).1")&&D.proof.includes("Nat.lt_of_lt_of_le (by decide : 4<14) hj14"));
 add("19","One exact strip-at4 application",()=>D.proof.split("hBNineStrip 4 (by decide : 3≤4) hFourBefore").length===2);
 add("20","Three exact eight-field fringe destructurings",()=>D.proof.split("⟨_,hBOne,hBTwo,hBThree,_,hLowFour,_,hBackFour⟩").length===4);
 add("21","Exactly three three-Nat selectors",()=>[...S.matchAll(/^private theorem /gm)].length===3&&helpers.every(n=>JSON.stringify(P(S,n).args.slice(0,3))===JSON.stringify(["x","c","b"])&&P(S,n).args.length===4&&norm(P(S,n).proof)==="byomega"));
 add("22","State0/1 selector full result and inlet",()=>norm(P(S,"five_zero_one").result)===norm("(x=9 ∧ c=0 ∧ b=1) ∨ (x=14 ∧ c=1 ∧ b=1)")&&norm(P(S,"five_zero_one").header).includes(norm("(h : 0+b=1 ∧ ((x=4 ∧ c=0 ∧ 1=0) ∨ (x=9 ∧ c=0 ∧ 1=b) ∨ (x=14 ∧ c=1 ∧ 1=1)))")));
 add("23","State0/0 selector full result and inlet",()=>norm(P(S,"five_zero_zero").result)===norm("x=4 ∧ c=0 ∧ b=1")&&norm(P(S,"five_zero_zero").header).includes(norm("(h : 0+b=1 ∧ ((x=4 ∧ c=0 ∧ 0=0) ∨ (x=9 ∧ c=0 ∧ 0=b) ∨ (x=14 ∧ c=1 ∧ 0=1)))")));
 add("24","State1/0 selector full result and inlet",()=>norm(P(S,"five_one_zero").result)===norm("(x=4 ∧ c=0 ∧ b=0) ∨ (x=9 ∧ c=1 ∧ b=0)")&&norm(P(S,"five_one_zero").header).includes(norm("(h : 1+b=1 ∧ ((x=4 ∧ c=0 ∧ 0=0) ∨ (x=9 ∧ c=1 ∧ 0=b) ∨ (x=14 ∧ c=1 ∧ 0=1)))")));
 add("25","Every selector receives B4/low5/back5 and current4 substitutions",()=>helpers.every(n=>norm(D.proof).includes(norm(n+" (columnSum b K 4) (carry (columnSum b K) 5) (backCarry (columnSum b K) K 5)")))&&D.proof.split("simpa only [hLowFour,hBackFour] using hAtFour").length===4);
 add("26","All five exact coefficient and carry rows",()=>norm(M.new_condition)===norm(expectedCondition)&&JSON.stringify(M.words)===JSON.stringify(words)&&JSON.stringify(F.words)===JSON.stringify(words));
 add("27","Five seven-field alternatives assembled in exact order",()=>[
 "Or.inl ⟨hBZero,hBOne,hBTwo,hBThree,hBFour,hLowFive,hBackFive⟩",
 "Or.inr (Or.inl ⟨hBZero,hBOne,hBTwo,hBThree,hBFour,hLowFive,hBackFive⟩)",
 "Or.inr (Or.inr (Or.inl ⟨hBZero,hBOne,hBTwo,hBThree,hBFour,hLowFive,hBackFive⟩))",
 "Or.inr (Or.inr (Or.inr (Or.inl ⟨hBZero,hBOne,hBTwo,hBThree,hBFour,hLowFive,hBackFive⟩)))",
 "Or.inr (Or.inr (Or.inr (Or.inr ⟨hBZero,hBOne,hBTwo,hBThree,hBFour,hLowFive,hBackFive⟩)))"
 ].every(x=>D.proof.includes("exact "+x)));
 add("28","One parent import; no public omega or rank API",()=>JSON.stringify(S.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEarlierNineStrip"])&&!/\b(omega|native_decide|sorry|admit)\b/.test(D.proof));
 add("29","Original qualified author40 history preserved",()=>H.first_whole.observations===40&&H.first_whole.passed===39&&H.first_whole.failed===1&&H.focused_observations===1&&H.first_pass_claim===false&&H.corrected_whole.invocations===0&&auth(H.first_comparison.result)&&auth(H.focused.result)&&auth(H.correction));
 add("30","Closed parent34 matches exact immediate source/audit",()=>{const r=JSON.parse(J.parent_peer_review.body);return same(r.selected.source,get("parent_source").record)&&same(r.selected.audit,get("parent_audit").record)&&r.comparison.observations===34;});
 add("31","Manual complete selector and row coverage",()=>manual.topics.length===12&&manual.helper_assessments.length===3&&JSON.stringify(manual.words)===JSON.stringify(words));
 add("32","Source-only boundary and full preparation history retained",()=>J.native_calls===0&&J.finite_enumeration_calls===0&&J.author_or_ancestor_replays===0&&J.preparation_history.length===1&&R.source_comparison.corrected_whole_checker_invocations===0);
 return{schema:"p196-independent437-actual-earlier-five-words-checks-v1",status:rows.every(x=>x.status==="PASS")?"PASS_SOURCE_API_ONLY_UNCOMPILED":"QUALIFIED_SOURCE_OBSERVATIONS",invocations:1,total:rows.length,passed:rows.filter(x=>x.status==="PASS").length,failed:rows.filter(x=>x.status!=="PASS").length,rows,native_calls:0,finite_enumeration_calls:0,author_or_ancestor_replays:0};
}
