function recoverActualQ14SecondPrefix436(wrapper,U){
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const checks=[],check=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 check("independent whole input identity",same(identity(wrapper.body),wrapper.record));
 const I=JSON.parse(wrapper.body);
 check("independent input schema",I.schema==="p196-436-actual13-q14second-independent-input-v1");
 check("exact whole author input",same(identity(I.author_input.body),I.author_input.record)&&I.author_input.record.computed_git_blob==="34470ea9710bab888e582aaa206c5bb6f538a03c");
 const A=JSON.parse(I.author_input.body),roles=A.roles,pool=A.pool;
 check("302 complete retained source bodies",Object.keys(pool).length===302&&A.whole_body_count===302);
 for(const [role,w]of Object.entries(I.evidence))check("whole independent evidence "+role,same(identity(w.body),w.record));
 const get=role=>{const w=pool[roles[role]];if(!w)throw Error("missing exact role "+role);return w;};
 for(const role of ["source","audit","first_complete","creation","donor_inverse","operand_map","history","actual_parent_source","actual_parent_audit","actual_parent_map","actual_parent_author_index","actual_parent_author_review","actual_parent_peer_index","actual_parent_peer_review","raw_source","raw_audit","raw_author_index","raw_author_review","raw_peer_index","raw_peer_review","actual_frame_source","actual_guard_source","actual_guard_audit","declaration_parser","raw_parser","lexical"]){
  const w=get(role);check("direct whole source join "+role,same(identity(w.body),w.record)&&w.record.computed_git_blob===roles[role]);
 }
 check("fixed selected source pair",roles.source==="94a3e81e4d76f6873733ebab9cd6198ef71a37f1"&&roles.audit==="613ac81805ae03590850214bf22dfee8f2b87775");
 check("fixed actual c216 parent",roles.actual_parent_source==="c216cd5220139f81555ca1e59625bb75628fad20"&&roles.actual_parent_audit==="96fdec6b5c763a322c03d7e7df298851f2308cc2");
 check("fixed raw Q14second supplier",roles.raw_source==="d5b90e198841783b909e94e69e35a58fd84c5836"&&roles.raw_audit==="072c056d73f6fd30ed831b2b584b2eaaf1cf9173");
 const decl=Function(get("declaration_parser").body+";return declaration;")(),raw=Function(get("raw_parser").body+";return parseDH16Declaration;")(),lex=Function(get("lexical").body+";return q14ThreeLexical437;")()(),n=lex.norm;
 const source=get("source").body,audit=get("audit").body,parent=get("actual_parent_source").body,rawSource=get("raw_source").body;
 const name=source.match(/^theorem ([A-Za-z0-9_]+)/m)[1],pname=parent.match(/^theorem ([A-Za-z0-9_]+)/m)[1],rname=rawSource.match(/^theorem ([A-Za-z0-9_]+)/m)[1];
 const S=decl(source,name),P=decl(parent,pname),R=raw(rawSource,rname),map=JSON.parse(get("operand_map").body),parentMap=JSON.parse(get("actual_parent_map").body);
 const actualPayload=result=>{const marker="v 11=9 → q 14=9 →\n    ",i=result.indexOf(marker);if(i<0||result.indexOf(marker,i+1)>=0)throw Error("actual marker");return{prefix:result.slice(0,i+marker.length),body:result.slice(i+marker.length)};};
 const SP=actualPayload(S.result),PP=actualPayload(P.result),joined=lex.split(SP.body,"∧");
 check("exact original13 header and six original arrows",S.header===P.header&&S.args.length===7&&SP.prefix===PP.prefix);
 check("entire c216 is literal first conjunct",joined.length===2&&SP.body.startsWith("("+PP.body+") ∧"));
 check("declared map uses full parent payload",map.whole_actual_parent_payload===PP.body);
 check("declared result and proof exact",map.complete_result===S.result&&n(map.complete_public_proof.replace(/^by\s*/,""))===n(S.proof));
 const appended=lex.split(joined[1],"→");
 check("all additional hypotheses are returned arrows",appended.length===6&&appended.slice(0,5).map(n).join("|")==="s 14=1|s 15=0|d 17=17|r 17=8|q 18=14");
 const rawBranches=lex.split(R.result,"∧"),rawConditions=lex.split(rawBranches[1],"→");
 check("raw original63 and five returned selections",R.args.length===63&&rawBranches.length===2&&rawConditions.length===6);
 check("exact raw D/R/Q conditions",n(rawConditions[0])==="d (i+7)=17"&&n(rawConditions[1])==="r (i+7)=8"&&n(rawConditions[3])==="q (i+8)=14");
 const convert=s=>s.replace(/\(L\s*\+\s*4\)/g,"(N+1)").replace(/\(L\s*\+\s*3\)/g,"N").replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\(i\s*\+\s*(\d+)\)/g,(_,x)=>String(10+Number(x))).replace(/\bi\s*\+\s*(\d+)\b/g,(_,x)=>String(10+Number(x)));
 const terminal=lex.split(appended[5],"∧"),profile=convert(rawConditions[5]),groups=lex.split(profile,"∧");
 check("guard20 and whole raw profile returned",terminal.length===2&&n(lex.strip(terminal[1]))===n(lex.strip(profile)));
 check("returned actual guard is exact raw following guard",n(lex.strip(terminal[0]))===n(lex.strip(convert(rawConditions[4]))));
 check("fourteen complete profile fields",groups.length===14);
 check("strict20<W is a result",n(groups[0])==="20<W");
 const fixed=["d 20=9","u 20=9","r 20=18","q 20=16","s 20=16","e 20=10"];
 for(let i=0;i<fixed.length;i++)check("correlated current value "+fixed[i],n(groups[i+1])===fixed[i]);
 check("both A20 phases survive",n(groups[7]).includes("a 20=7")&&n(groups[7]).includes("a 20=16")&&n(groups[7]).includes("carry a 21=0")&&n(groups[7]).includes("carry a 21=1")&&n(groups[7]).includes("backCarry a (W+1) 20=0")&&n(groups[7]).includes("backCarry a (W+1) 20=1"));
 check("V20 keeps future reflected S bit",n(groups[8])==="v 20=13+backCarry s (N+1) 21");
 check("future S/V bound keeps both positions",n(groups[9])==="2*backCarry s (N+1) 21+backCarry v (N+1) 21≤2");
 check("prior V19 and current V low preserved",n(groups[10])==="v 19=10"&&n(groups[11])==="carry v 20=1");
 check("four reflected current ports preserved",lex.split(groups[12],"∧").length===4);
 check("ten outgoing ports preserved",lex.split(groups[13],"∧").length===10);
 check("no public solver or unsafe proof",!/\b(?:omega|linarith|nlinarith|simp_all|unfold|native_decide|sorry|admit|unsafe|run_tac)\b/.test(S.proof));
 check("one public endpoint",[...source.matchAll(/^theorem /gm)].length===1);
 check("two direct imports only",source.split("\n").filter(x=>x.startsWith("import ")).length===2);
 const privateNames=[...source.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 check("seven copied helpers plus one new helper",privateNames.length===8&&map.copied_helpers.length===7);
 for(const helper of map.copied_helpers)check("literal copied helper "+helper,raw(source,helper).declaration===raw(parent,helper).declaration);
 const twenty=raw(source,"scalar_actual_guard_twenty");
 check("one-Nat helper full type",twenty.args.join(",")==="W,hRoom"&&n(twenty.header)==="(W : Nat) (hRoom : 18<W)"&&n(twenty.result)==="20<W+4 ∧ W+4-1-20=W+4-21");
 check("exact helper source in map",twenty.declaration===map.new_helper&&n(twenty.proof)==="by omega");
 const pf=P.proof.slice(0,P.proof.indexOf("  have hWholeActual :=")),sf=S.proof.slice(0,S.proof.indexOf("  have hWholeActual :="));
 check("complete common actual proof prefix literal",pf===sf&&n(sf)===n(map.copied_frame));
 const tail=S.proof.slice(sf.length),parentModule=parent.match(/^namespace (.+)$/m)[1],module=source.match(/^namespace (.+)$/m)[1],rawModule=rawSource.match(/^namespace (.+)$/m)[1],parentFQ=parentModule+"."+pname,rawFQ=rawModule+"."+rname;
 check("one full actual parent application",tail.split(parentFQ).length-1===1&&tail.includes("t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hVNine hQExceptional"));
 check("whole actual result returned first",tail.includes("refine ⟨hWholeActual, ?_⟩\n  intro hSHOne hSKZero"));
 const args=lex.call(S.proof,rawFQ,"\n  intro hDT hRT hQX");
 check("one new raw63 call",tail.split(rawFQ).length-1===1&&args.length===63&&map.raw_operands.length===63);
 for(let i=0;i<63;i++){const x=map.raw_operands[i],d=parentMap.raw_operands[i];check("ordered SAME operand "+(i+1)+" "+R.args[i],x.position===i+1&&x.name===R.args[i]&&x.name===d.name&&x.term===d.term&&n(args[i])===n(x.term));}
 check("correct retained18<W projection",tail.includes("have hParentBranch := hWholeActual.1.2 hSHOne hSKZero\n  have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1"));
 const pGuard=P.proof.slice(P.proof.indexOf("  rcases scalar_actual_guard_seventeen"),P.proof.indexOf("  rcases scalar_actual_guard_nineteen"));
 check("same guard17 conversion",tail.includes(pGuard));
 check("guard20 uses only inherited18<W",tail.includes("scalar_actual_guard_twenty W hRoom18")&&tail.includes("have hGuardZ := hGuards 20 hGuardRoom20"));
 check("guard20 reflected index21 is literal",tail.includes("rw [hMirror20] at hGuardZ\n  change _root_.Direct196Nongrowth.DoubleLowGuard (s 20)\n    (carry s 20+backCarry s (N+1) 21)\n    (carry v 20+backCarry v (N+1) 21) at hGuardZ"));
 check("raw five returned inlets exact and ordered",tail.trimEnd().endsWith("exact ⟨hGuardZ,hQSecond.2 hDT hRT hGuardT hQX hGuardZ⟩"));
 check("no strict20 room used before raw result",!tail.includes("have hRoom20")&&!tail.includes("20<W :="));
 const guardSource=get("actual_guard_source").body;
 check("same actual public guard supplier is held",guardSource.includes("actual_seven_step_guards_public")&&guardSource.includes("∀ i, i<W+4 →"));
 const positions=[...audit.matchAll(/^example\n/gm)].map(x=>x.index),examples=[];
 for(let i=0;i<positions.length;i++){const end=i+1<positions.length?positions[i+1]:audit.indexOf("\n#print axioms",positions[i]),seg=audit.slice(positions[i],end),sep=seg.indexOf(" := by"),colon=seg.indexOf(":\n    Palindrome");if(sep<0||colon<0)throw Error("audit boundary");examples.push({header:seg.slice(8,colon).trim(),result:seg.slice(colon+2,sep).trim(),proof:seg.slice(sep+7).trim()});}
 const expected=[S.result,S.result,SP.prefix+lex.strip(joined[1]),SP.prefix+lex.strip(joined[1]),SP.prefix+lex.strip(joined[1])],fq=module+"."+name,call=fq+"\n      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11";
 check("five literal full audits",examples.length===5&&map.audit_applications.join(",")==="13,15,17,19,20");
 for(let i=0;i<examples.length;i++){check("audit original13 header "+i,examples[i].header===S.header);check("audit complete conclusion "+i,n(examples[i].result)===n(expected[i]));check("audit exact selected original13 call "+i,examples[i].proof.includes(call));}
 check("audit full15",examples[1].proof.includes("hVNine hQExceptional"));
 check("audit full17",examples[2].proof.includes("exact hActual.2 hSHOne hSKZero"));
 check("audit full19",examples[3].proof.includes("exact hActual.2 hSHOne hSKZero hDT hRT"));
 check("audit full20",examples[4].proof.includes("exact hActual.2 hSHOne hSKZero hDT hRT hQX"));
 check("sole literal axiom query",audit.trimEnd().endsWith("#print axioms "+fq)&&[...audit.matchAll(/^#print axioms /gm)].length===1);

 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-436-q14second-unreturned-prefix-recovery-v1",status:failures.length?"FAIL_RECOVERED_PREFIX":"PASS_RECOVERED_PREFIX_NOT_FIRST_PASS",input:wrapper.record,author_input:I.author_input.record,selected:I.selected,checks,count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,manual_topics:I.manual_topics,operations:I.prohibited_operations,native_result:null,observed_axioms:null,qualification:"Root-authorized bounded recovery of only the first ERROR's unreturned prefix. Stops before verifyInverse and does not invoke the corrected full checker or any author/ancestor/native gate."};
}
