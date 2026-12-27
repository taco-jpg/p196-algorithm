const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();
const checks=[];function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}const eq=(n,a,b)=>check(n,a===b),norm=s=>s.replace(/\s+/g,"");
const s=input.source,a=input.audit,B=input.base,F=B.source_inputs,byHash={};
for(const raw of Object.values(F))byHash[H.textPin(raw).git_blob]=raw;
eq("exact new source",H.textPin(s).git_blob,"60a36d598cb38e1036cb4195067e540a844eaff5");eq("exact complete audit",H.textPin(a).git_blob,"6b03d9728390c7baebe131f5584555e5b97a1c2f");
for(const x of input.packet.files.filter(x=>x.path.startsWith("parents/")||x.path.startsWith("reviews/"))){check("complete supplier present "+x.path,typeof F[x.path]==="string");eq("complete supplier digest "+x.path,H.textPin(F[x.path]).git_blob,x.git_blob);}
for(const [n,count]of[["reviews/phase134_17.json",134],["reviews/matched119_15.json",119],["reviews/three_twelve69_15.json",69],["reviews/zero48_333_20.json",333]]){const r=JSON.parse(F[n]);eq("reused review "+n,r.passed,count);check("reused review flags "+n,r.checks.every(x=>(x.pass??x.passed)===true));}
const name="physical_matched_nine_first_exit",ss=U.signature(s,name),aa=U.signature(a,"","example");
const oldS=F["parents/ThreeTwelveColumnSeven.lean.txt"],oldA=F["parents/ThreeTwelveColumnSeven.ImportedAudit.lean.txt"],gs=F["parents/MatchedNinePhase.lean.txt"],ga=F["parents/MatchedNinePhase.ImportedAudit.lean.txt"];
const old=U.signature(oldS,"physical_three_twelve_column_seven"),oldAudit=U.signature(oldA,"","example"),phase=U.signature(gs,"physical_three_twelve_first_non_nine"),phaseAudit=U.signature(ga,"","example");
eq("full37 caller count",ss.names.length,37);eq("complete audit37 caller count",aa.names.length,37);eq("source audit complete groups",JSON.stringify(ss.groups),JSON.stringify(aa.groups));
eq("entire old35 caller groups",JSON.stringify(ss.groups.slice(0,-2)),JSON.stringify(old.groups));eq("only N room appended",norm(ss.groups.at(-2)),"(hN13:13≤N)");eq("only actual K5 appended",norm(ss.groups.at(-1)),"(hK5:k5=12)");
const st=T.split(ss.returnType,"∧"),at=T.split(aa.returnType,"∧");
eq("whole old35 source result retained",T.strip(st[0]),old.returnType);eq("whole old35 literal result retained",T.strip(at[0]),oldAudit.returnType);
const qname="P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase",qual=txt=>U.replaceNames(txt,{phaseBase:qname});
eq("whole phase10 result retained",T.strip(st[1]),qual(phase.returnType));eq("whole phase10 literal result retained",T.strip(at[1]),qual(phaseAudit.returnType));
eq("source audit whole public result",norm(ss.returnType),norm(aa.returnType));
const helpers=[];
for(const h of B.helper_plan){const donor=byHash[h.donor_git];check("helper donor present "+h.name,typeof donor==="string");const copied=U.decl(s,h.name),original=U.decl(donor,h.name);eq("whole helper declaration "+h.name,copied,original);helpers.push({name:h.name,donor:h.donor_git,copy:H.textPin(copied)});}
eq("eleven exact helpers",helpers.length,11);

const tail=st.slice(2).join(" ∧ ");check("same strengthened cut existential",tail.startsWith("∃ cut,"));
const cutParts=T.split(tail.slice(tail.indexOf(",")+1).trim(),"∧");eq("complete eight-field cut result",cutParts.length,8);
const phaseCut=U.replaceNames(qual(phase.returnType).replace(/^∃ j,\s*/,""),{j:"cut"});
eq("same complete phase witness strengthened",norm(T.strip(cutParts[0])),norm(phaseCut));
eq("strict reflected endpoint",norm(cutParts[1]),"cut<N-5");
const defBody=name=>U.decl(s,name).split(":=").slice(1).join(":=").trim();
const frame=defBody("NineFrame"),portBody=defBody("ExitPortRows");
eq("frame explicitly contains eight carries",T.split(frame,"∧").length,8);
const expandedFrame=U.replaceNames(frame,{L:"(N+1)"});
eq("full through-cut frame",norm(T.strip(cutParts[2])),norm("∀ i, 7≤i → i≤cut → "+expandedFrame));
eq("all earlier five rows",norm(T.strip(cutParts[3])),norm("∀ i, 7≤i → i<cut → k i=9 ∧ j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9"));
eq("three exit values",norm(T.strip(cutParts[4])),"kcut=4∨kcut=5∨kcut=6");
const portMap={K:"(k cut)",J:"(j cut)",C:"(c cut)",B:"(b cut)",F:"(f cut)",lk:"(carry k (cut+1))",lj:"(carry j (cut+1))",lc:"(carry c (cut+1))",lb:"(carry b (cut+1))",bk:"(backCarry k (N+1) (cut+1))",bj:"(backCarry j (N+1) (cut+1))",bc:"(backCarry c (N+1) (cut+1))",bb:"(backCarry b (N+1) (cut+1))"};
eq("every public correlated port expanded",norm(T.strip(cutParts[5])),norm(U.replaceNames(portBody,portMap)));
eq("exact eight exit families",T.split(portBody,"∨").length,8);
const mSig=U.signature(s,"matched_phase_exit"),mBranches=T.split(mSig.returnType,"∧");
eq("both matched M branches retained",mBranches.length,2);
for(const [slot,base]of[[6,3],[7,6]]){const out=T.split(T.strip(cutParts[slot]),"→"),inside=T.split(T.strip(mBranches[slot-6]),"→");eq("phase"+base+" public guard",norm(out[0]),qname+"(cut-7)="+base);eq("phase"+base+" exact correlated conclusion",norm(out[1]),norm(U.replaceNames(inside[1],{i:"cut"})));}
const body=s.slice(ss.end+2,s.indexOf("\n#print axioms",ss.end)).trim(),flat=norm(body);
const count=(a,b)=>a.split(b).length-1;
eq("one exact old35 call",count(flat,"physical_three_twelve_column_seven"+old.names.join("")),1);
eq("one exact phase10 call",count(flat,"physical_three_twelve_first_non_nine"+"mkNhmhkhN13hMGrowhMKhK5hM6"),1);
check("phase witness copied before destruction",body.indexOf("have hOriginalPhase := hPhase")<body.indexOf("rcases hPhase with"));
for(const fragment of["⟨cut,hLower,hUpper,hNotNine,hBefore,hRows,hEven⟩","have hFramesByOffset : ∀ n, 7+n≤cut","induction n with","hBefore (7+n) (by omega) (by omega)","have hIndex : 7+(i-7)=i","have hPhaseAt := hRows (cut-7) (by omega)","have hPreviousIndex : 6+(cut-7)=cut-1","have hRight : k (N-5)=12 := hReflection.symm.trans hK5","hStrict,hFrames,hEarlier,hExit.1,hExit.2,hMExit.1,hMExit.2"]){check("complete finite proof bridge "+fragment,body.includes(fragment));}
const mBody=U.decl(s,"matched_phase_exit");for(const offset of[1,2,3])eq("matched14 exact offset "+offset,count(norm(mBody),"physical_matched_growing_offset"+"mNi3"+offset+"(carrymi)hmhRoomhGrowhPreviousThreerflhBackPrevioushOut⟨bydecide,bydecide⟩"),1);
check("base6 actual growing balance",mBody.includes("k i+10*carry m (i+1)=m i+6+backCarry m N i"));
check("base6 existing complete window reused",mBody.includes("have hWindow := six_forward_window"));
check("M9 wraps retained together",mBody.includes("rcases hWindow with hZero | hThree | hNine | hTwelve"));

const physical=U.decl(s,"physical_exit_ports"),step=U.decl(s,"nine_frame_step");
for(const r of["k","j","c","b"]){check("actual low bounds "+r,physical.includes("low_bounds "+r+" i"));check("actual inner carry bit "+r,physical.includes("back_bit "+r+" L (i+1)"));check("actual nongrowth equation "+r,physical.includes("ng_relation "+r+" L i"));}
check("old corner reused physically",physical.includes("have hCorner := four_six_nine_corner"));check("nine excluded only at cut",physical.includes("hNotNine : k i≠9"));
for(const [r,helper]of[["k","ng_nine_one_low_zero_back"],["j","ng_nine_zero_low"],["c","ng_nine_one_low_zero_back"],["b","ng_nine_zero_low"]])check("correct nine propagation helper "+r,step.includes(helper+" "+r+" L i"));
const vars=["K","J","C","B","F","lk","lj","lc","lb","bk","bj","bc","bb"];
const expressions=T.split(portBody,"∨").map(T.strip);
const compile=expr=>{check("port expression token guard",/^[A-Za-z0-9_+*()=∧∨\s]+$/.test(expr));const ids=expr.match(/[A-Za-z_][A-Za-z_0-9]*/g)||[];check("port expression variable guard",ids.every(x=>vars.includes(x)));return new Function(...vars,"return ("+expr.replace(/∧/g,"&&").replace(/∨/g,"||").replace(/=/g,"===")+");");};
const evaluators=expressions.map(compile),rows=[],multiplicity=Array(8).fill(0);
let candidates=0;
for(const K of[4,5,6])for(const bk of[0,1])for(const bj of[0,1])for(const bc of[0,1])for(const bb of[0,1]){
 candidates++;const lk=Math.floor((K+1)/10),J=2*K+1+bk-10*lk,lj=Math.floor(J/10),C=2*J+bj-10*(lj+1),lc=Math.floor((C+1)/10),Bv=2*C+1+bc-10*lc,lb=Math.floor(Bv/10),Fv=2*Bv+bb-10*(lb+1);
 if(![K,J,C,Bv,Fv].every(v=>Number.isInteger(v)&&0<=v&&v<=18))continue;
 if(Math.floor((K+bk)/10)!==0||Math.floor((J+bj)/10)!==1||Math.floor((C+bc)/10)!==0||Math.floor((Bv+bb)/10)!==1)continue;
 const values=[K,J,C,Bv,Fv,lk,lj,lc,lb,bk,bj,bc,bb],hits=evaluators.flatMap((f,n)=>f(...values)?[n]:[]);
 eq("unique full correlated family "+values.join(","),hits.length,1);multiplicity[hits[0]]++;
 rows.push({...Object.fromEntries(vars.map((x,n)=>[x,values[n]])),family:hits[0]+1});
}
eq("complete actual inner-bit candidates",candidates,48);eq("complete consistent exit ports",rows.length,21);eq("all free-port multiplicities",multiplicity.join(","),"1,1,2,4,4,4,4,1");
eq("no new public profile predicate in result",/NineFrame|ExitPortRows/.test(ss.returnType),false);
check("no proof escape",!/\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:private\s+)?axiom\s/m.test(s));
eq("sole public theorem",(s.match(/^theorem\b/gm)||[]).length,1);eq("one literal full audit",(a.match(/^example\b/gm)||[]).length,1);
check("all37 literal application",norm(a).includes(name+ss.names.join("")));
check("full imported type printed",a.includes("#print P196.Direct196Nongrowth.ResidualThirdMatchedNineExit."+name));
check("full imported axioms printed",a.includes("#print axioms P196.Direct196Nongrowth.ResidualThirdMatchedNineExit."+name));
const findings=[
 "The original35 caller groups and complete result remain exact; only N>=13 and actual K5=12 append.",
 "The whole finite-phase10 result is preserved and the same destructured cut is strengthened.",
 "The frame induction includes the cut and each growing phase through it; nine coefficients are asserted only strictly before the cut.",
 "Each step uses all four actual nongrowing maps with lower1010/reflected0101; no arbitrary successor row is selected.",
 "Every exit carry is an actual next-index carry, with all low/back bounds obtained from the supplied admissible rows.",
 "The inherited corner restricts K to4/5/6/9; the first-exit hypothesis removes only9.",
 "Reflection of K5=12 and the4/5/6 exit classify the endpoint strictly before N-5.",
 "All eight correlated exit families are fully expanded in the public result and literal audit.",
 "Independent evaluation of the literal eight-family predicate covers48 complete inner-bit assignments and all21 consistent ports.",
 "Phase3 uses the reviewed full14 lemma at offsets1/2/3 with each actual carry, retaining both possible carry values.",
 "Phase6 uses the literal complete old window; M0/K6 and both M9 wrap alternatives remain.",
 "Eleven donor helper declarations are byte-identical after standard declaration boundary extraction; their old classifications were not rerun.",
 "All row-domain inequalities follow from the inherited cut bound; the proof adds no selected-index or future-room hypothesis.",
 "The inclusive even-width midpoint conclusion remains unchanged.",
 "The statement asserts neither actual196 occurrence nor a global contradiction; the21 ports are local corroboration, not full-word realization.",
 "Native compile, official replay, full imported-type and axiom acceptance remain pending."
];
return {schema:"p196-matched-nine-exit-root-independent-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Root370",passed:checks.length,findings,checks,source:H.textPin(s),audit:H.textPin(a),arguments:37,full_endpoints:1,complete_public_header:ss.header,complete_literal_audit:aa.header,helper_reuse:helpers,normalized_exit_rows:rows,multiplicities:multiplicity,complete_candidate_count:candidates,old_classifications_rerun:false,qualification:"Independent source/API review plus new local port corroboration only; all new Lean remains uncompiled."};
