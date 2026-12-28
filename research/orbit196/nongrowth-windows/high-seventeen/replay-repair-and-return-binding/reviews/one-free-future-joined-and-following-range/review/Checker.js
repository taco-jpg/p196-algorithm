return function(I){
 const {H,U,bareDecl}=new Function(I.utilities+"return{H,U,bareDecl};")(),reports={};
 function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,p=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(d===0){p=j;break;}}if(p!==s.length-1)return s;s=s.slice(1,-1).trim();}}
 function split(s,op){s=strip(s);const out=[];let dep=0,last=0;for(let j=0;j<s.length;j++){if("([{⟨".includes(s[j]))dep++;else if(")]}⟩".includes(s[j]))dep--;if(dep===0&&s.slice(j,j+op.length)===op){out.push(s.slice(last,j).trim());last=j+op.length;j+=op.length-1;}}out.push(s.slice(last).trim());return out;}
 const norm=s=>strip(s).replace(/\s+/g,"");
 function call(s,name,count){let p=s.indexOf(name);if(p<0)throw Error("Missing call "+name);p+=name.length;const a=[];for(let k=0;k<count;k++){while(/\s/.test(s[p]||"")&&p<s.length)p++;let st=p,dep=0;for(;p<s.length;p++){const c=s[p];if("([{⟨".includes(c)){dep++;continue;}if(")]}⟩".includes(c)){if(!dep)break;dep--;continue;}if(!dep&&/\s/.test(c))break;}if(p===st)throw Error("Incomplete call "+name);a.push(s.slice(st,p));}return a;}
 function review(key){const checks=[];return {ck:(label,ok,detail)=>checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})}),finish:(findings,pins)=>{const r={schema:"p196-independent-joined35-following36-"+key+"-v1",reviewer:370,author:388,status:checks.every(c=>c.ok)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISON",checks,findings,checkCount:checks.length,findingCount:findings.length,pins,native:null,oldEnumerationReplay:false,oldProofSuiteReplay:false,sourceEdits:0};reports[key]=r;return r;}};}
 function operands(ck,s,name,expected){const actual=call(s,name,expected.length);for(let j=0;j<expected.length;j++)ck("operand "+name+" #"+(j+1),norm(actual[j])===norm(expected[j]),{actual:actual[j],expected:expected[j]});}
 const jn="growing_one_free_future_joined_range",fn="growing_one_eleven_following_reflected_zero";
 const js=U.signature(I.joined,jn),jd=U.decl(I.joined,jn),fs=U.signature(I.following,fn),fd=U.decl(I.following,fn),ra=U.signature(I.range,"nongrowing_one_one_zero_reflected_range"),fa=U.signature(I.free,"growing_one_free_future_ports"),st=U.signature(I.stronger,"previous_nine_zero_low_one_back_impossible");
 const jparts=split(js.returnType,"∧"),fparts=split(fs.returnType,"∧");
 const J=review("joined35"),ck=J.ck;
 ck("exact source9533",H.textPin(I.joined).git_blob==="953315a6241b6f680f385023babeca27065bc1d5");
 ck("exact auditd258",H.textPin(I.joinedAudit).git_blob==="d258ad6a35243c61b528ec29386d97f41fd7ff7d");
 ck("full35 unspecialized arguments",js.names.length===35);
 ck("five ordered top-level outputs",jparts.length===5);
 ck("whole range13 retained with L=N",norm(jparts[0])===norm(U.replaceNames(ra.returnType,{L:"N"})));
 ck("whole freeA21 retained",norm(jparts[1])===norm(fa.returnType));
 ck("same R to Q balance conclusion",norm(jparts[2])===norm("q i=2*r i+backCarry r N (i+1)"));
 ck("D5 futureUback conclusion",norm(jparts[3])===norm("d i=5 → backCarry u N (i+1)=1"));
 const ja=U.signature(I.joinedAudit,"audit_"+jn);ck("audit full type",norm(ja.source_type)===norm(js.source_type));
 operands(ck,I.joinedAudit,"P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange."+jn,js.names);
 operands(ck,jd,"NongrowingOneOneFutureRange.nongrowing_one_one_zero_reflected_range",["d","u","r","N","i","hd","hu","hr","hRoom.2","⟨hDNG,hUNG⟩","⟨hDU,hUR⟩","hDURLow","hDURBack"]);
 operands(ck,jd,"GrowingOneFreeFutureBacks.growing_one_free_future_ports",["q","s","v","w","N","i","hq","hs","hv","hw","hRoom","hQGrow","hSNG","hVNG","hQS","hSV","hVW","hQPrevious","hQSVLow","hQWBack","hGuard"]);
 operands(ck,jd,"have hRQBalance := nongrowing_balance",["r","N","i","hr","hRoom.2","hRNG"]);
 for(const h of ["back_bit","nongrowing_balance"])ck("literal foundation helper "+h,bareDecl(I.joined,h)===bareDecl(I.donor,h));
 ck("range zero-carry inputs actually rewrite same R map",jd.includes("rw [hRQ,hDURLow.2.2,hDURBack.2.2,hRange.2.2.2.2.1] at hRQBalance"));
 const outRows=split(jparts[4],"∨"),L=I.ledger;
 ck("13 joined rows and exact field list",outRows.length===13&&L.joined_rows.length===13&&L.joined_fields.length===11);
 for(let k=0;k<L.joined_rows.length;k++){const expected=L.joined_fields.map((f,j)=>f+"="+L.joined_rows[k][j]).join(" ∧ ");ck("literal joined row "+k,norm(outRows[k])===norm(expected));}
 const qAllowed=[0,3,4,5,8,9,12,13,14,17,18],seen=new Set();
 ck("32 explicit proof leaves, no original scalar search",L.bounded_case_construction.length===32);
 for(const c of L.bounded_case_construction){
  const Uv=c.d===4?9+c.afterD:c.d===5?11+c.afterD:c.d===6?13+c.afterD:9;
  const Rv=c.d===9?0:2*Uv+1+c.afterU-20,Qv=2*Rv+c.afterR;
  const feasible=Rv>=0&&Rv<=9&&qAllowed.includes(Qv)&&(c.d!==9||(c.afterD===0&&c.afterU===1));
  let ok=feasible===(c.row!==null);
  if(feasible){seen.add(c.row);const exp=[c.d,Uv,Rv,Qv,c.d===9?1:0,c.afterD,c.afterU,c.afterR];ok=ok&&JSON.stringify(exp)===JSON.stringify(L.DURQ_rows[c.row]);}
  ck("proof leaf "+[c.d,c.afterD,c.afterU,c.afterR].join("/"),ok,{derivedU:Uv,derivedR:Rv,derivedQ:Qv,row:c.row});
 }
 ck("all12 predecessor join rows",seen.size===12);
 for(const c of L.joined_case_construction){const [D,Uv,Rv,Q,nd,bd,bu,br]=L.DURQ_rows[c.DUR_row],small=[D,Uv,Rv,Q,Q<10?Q+1:Q-8,nd,Q<10?0:1,Q<10?0:1,bd,bu,br];ck("small Q frame row "+c.DUR_row,JSON.stringify(small)===JSON.stringify(L.joined_rows[c.small_row]));ck("S11 frame row "+c.DUR_row,Q===9?c.eleven_row!==null&&JSON.stringify([D,Uv,Rv,9,11,nd,0,1,bd,bu,br])===JSON.stringify(L.joined_rows[c.eleven_row]):c.eleven_row===null);}
 ck("D5 rows retain U after-back1",L.DURQ_rows.filter(r=>r[0]===5).every(r=>r[6]===1));
 ck("complete parent results returned",jd.includes("exact ⟨hRange,hA,hRQExact,hD5Back,hJoined⟩"));
 ck("no unfinished or substituted proofs",!/\b(sorry|admit|native_decide)\b|^\s*axiom\b/m.test(I.joined));
 J.finish(["The complete admitted range13 statement and source-reviewed freeA21 statement are retained as separate parent outputs.","New SAME current R→Q map and its nongrowth equation give Q=2R+afterR.","32 symbolic proof leaves yield exactly12 DURQ rows; the two Q9 frames produce13 joined rows.","The D5 consequence retains futureU reflected bit1; all free S/V following bits remain in the unchanged freeA21 output.","No original scalar enumeration, author comparison or established proof suite was replayed.","Dependent freeA21 native status remains separate; this is source review only."],{source:H.textPin(I.joined),audit:H.textPin(I.joinedAudit)});

 const F=review("following36"),cf=F.ck;
 cf("source identity",H.textPin(I.following).git_blob==="521a0a802ff7308735fa8b1be258832f5005cb77");
 cf("audit identity",H.textPin(I.followingAudit).git_blob==="1202e370d9148c47772e9c01297d4ee283b87636");
 cf("full36 retained35 order",fs.names.length===36&&JSON.stringify(fs.names.slice(0,35))===JSON.stringify(js.names)&&fs.names[35]==="hWholeQS");
 cf("inherited types unchanged",js.groups.every((g,j)=>norm(g)===norm(fs.groups[j])));
 cf("whole35 grouped",fparts.length===2&&norm(fparts[0])===norm(js.returnType));
 cf("S11 consequence",norm(fparts[1])===norm("s i=11 → q i=9 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry q N (i+1)=1 ∧ i+1<N ∧ backCarry s (N+1) (i+1)=0 ∧ v i=3 ∧ w i=6+backCarry v (N+1) (i+1) ∧ 6≤w i ∧ w i≤7"));
 cf("whole SAME map",norm(fs.groups.at(-1))===norm("(hWholeQS : ∀ j, j<N → nextColumns q N j=s j)"));
 const aa=I.followingAudit.replace(/^example\b/m,"theorem peer_following_audit"),as=U.signature(aa,"peer_following_audit");
 cf("audit full type",norm(as.source_type)===norm(fs.source_type));
 operands(cf,I.followingAudit,"P196.Direct196Nongrowth.GrowingOneFreeFutureFollowingPorts."+fn,fs.names);
 operands(cf,fd,"GrowingOneFreeFutureJoinedRange."+jn,js.names);
 operands(cf,fd,"GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible",["q","s","N","(i+1)","hq","hs","hNextPositive","hNextRoom","hQGrow","hWholeQS","hPreviousQ","hPreviousBack","hQLow","hOne"]);
 cf("supplier full14",st.names.length===14);
 cf("literal bit helper",bareDecl(I.following,"back_bit")===bareDecl(I.donor,"back_bit"));
 operands(cf,fd.slice(fd.indexOf("have hSBit")),"back_bit",["s","(N+1)","(i+1)","hs"]);
 operands(cf,fd.slice(fd.indexOf("have hVBit")),"back_bit",["v","(N+1)","(i+1)","hv"]);

 const aParts=split(fa.returnType,"∧");
 cf("whole freeA21 projection",aParts.length===7&&fd.includes("rcases hOld.2.1 with"));
 cf("seven parent fields",fd.includes("⟨hSLo, hSHi, hWSmall, hQValues, hAfterRoom, hQFrame, hFuture⟩"));
 const frame=split(aParts[5],"∨"),small=split(frame[0],"∧"),eleven=split(frame[1],"∧");
 cf("S small excludes11",norm(small[0])===norm("s i≤10")&&fd.includes("have hSmallBound : s i≤10 := hSmall.1"));
 cf("S11 Q ports",norm(eleven.join(" ∧ "))===norm("s i=11 ∧ q i=9 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry q N (i+1)=1"));
 cf("derived next room",norm(aParts[4])===norm("carry q (i+1)=0 → i+1<N")&&fd.includes("have hNextRoom : i+1<N := hAfterRoom hQLow"));
 cf("explicit predecessor transport",norm(fd).includes(norm("have hPreviousIndex : i+1-1=i := by omega"))&&fd.includes("simpa only [hPreviousIndex] using hQ9")&&fd.includes("simpa only [hPreviousIndex] using hQBack"));
 cf("reflected S zero-one split",fd.includes("by_cases hZero : backCarry s (N+1) (i+1)=0")&&fd.includes("have hOne : backCarry s (N+1) (i+1)=1 := by omega"));
 const future=split(aParts[6],"∨"),zz=split(future[0],"∧"),zo=split(split(future[1],"∧")[2],"∨"),oz=split(split(future[2],"∧")[2],"∨");
 cf("future phase alternatives",future.length===3&&zo.length===4&&oz.length===3);
 cf("zero-zero S1",norm(zz[2])===norm("s i=1"));
 for(let j=0;j<4;j++)cf("zero-one S alternative "+j,norm(split(zo[j],"∧")[0])===norm("s i="+[4,5,6,9][j]));
 for(let j=0;j<3;j++)cf("one-zero S alternative "+j,norm(split(oz[j],"∧")[0])===norm("s i="+[9,10,11][j]));
 const sev=split(oz[2],"∧");
 cf("retained V formula",norm(sev[3])===norm("v i=3+backCarry s (N+1) (i+1)"));
 cf("retained W formula",norm(sev[4])===norm("w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)"));
 cf("zero S transport",fd.includes("simpa only [hSBackZero, Nat.add_zero] using hVValue")&&fd.includes("simpa only [hSBackZero, Nat.mul_zero, Nat.add_zero] using hWValue"));
 cf("whole parent constructor",fd.includes("refine ⟨hOld, ?_⟩\n  intro hS11"));
 cf("no unfinished proofs",!/\b(sorry|admit|native_decide)\b|^\s*axiom\b/m.test(I.following));
 F.finish(["Whole35 explicitly grouped before S11 implication.","Explicit whole Q→S map passed unchanged to existing full14.","S11 selects Q9/nextlower0/reflectedcurrent1/reflectednext1 and derives strict next room.","All14 stronger-inlet operands at i+1 are retained; contradiction eliminates S-next-back1.","The only retained S11 future profile yields V3 and W=6+V-next-back, hence6≤W≤7.","Existing stronger14/freeA21 reviews reused without proof replay; source review only."],{source:H.textPin(I.following),audit:H.textPin(I.followingAudit)});
 return {schema:"p196-root370-independent-supplier-pair-review-v1",reports,sourceEdits:0,auditEdits:0,nativeCommands:0,oldSuiteReplays:0,comparisonsPerTarget:1};
};