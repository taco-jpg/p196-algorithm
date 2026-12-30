function checkOneZeroT17NextSource(I,U){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const id=b=>U.rawIdentity(U.utf8Encode(b,16777216)),same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const exact=w=>!!w&&typeof w.body==="string"&&same(id(w.body),w.record),P=I.pool,get=r=>P[I.roles[r]],ws=s=>s.replace(/\s+/g,"");
 for(const [g,w]of Object.entries(P))ck("whole pooled identity "+g,g===w.record.computed_git_blob&&exact(w));
 ck("whole body count",Object.keys(P).length===I.whole_body_count);
 const rec=I.parent_input_recovery,oldPool={};
 for(const row of rec.pool_layout){const w={};for(const n of row.keys)w[n]=n==="body"?P[row.git].body:row.without_body[n];oldPool[row.git]=w;}
 const pv={};for(const n of rec.top_level_order)pv[n]=n==="pool"?oldPool:rec.without_pool[n];
 ck("complete parent input reconstruction",same(id(JSON.stringify(pv,null,2)+"\n"),rec.record));
 const D=Function("return ("+get("declaration_parser").body+")")(),token=Function("return ("+get("argument_parser").body+")")();
 const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(d===0&&j<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;};
 const split=s=>{s=strip(s);let d=0,p=0,a=[];for(let j=0;j<s.length;j++){if("([{⟨".includes(s[j]))d++;else if(")]}⟩".includes(s[j]))d--;else if(d===0&&s[j]==="∧"){a.push(s.slice(p,j).trim());p=j+1;}}a.push(s.slice(p).trim());return a;};
 const span=(s,n)=>{const re=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+n+"\\b","m"),m=re.exec(s);if(!m)throw Error("Missing declaration "+n);const from=m.index,tail=s.slice(from+m[0].length),end=/\n(?:(?:private\s+)?(?:theorem|def)\s|#print\b|end\s)/.exec(tail);return s.slice(from,end?from+m[0].length+end.index:s.length).trim();};
 const S=get("source").body,A=get("audit").body,B=get("parent_source").body,M=JSON.parse(get("operand_map").body),sd=D(S,I.endpoint),pd=D(B,I.parent_endpoint);
 ck("selected source pin",same(get("source").record,I.selected.source));
 ck("selected audit pin",same(get("audit").record,I.selected.audit));
 ck("one exact parent import",S.startsWith("import "+I.parent_module+"\n")&&A.startsWith("import "+I.module+"\n"));
 ck("original63 header literal",sd.header===pd.header&&sd.args.length===63&&pd.args.length===63);
 const parts=split(sd.result);
 ck("whole81421 conclusion first",parts.length===2&&strip(parts[0])===strip(pd.result));
 const newResult=strip(parts[1]),mark="d (i+7)=17 →";
 ck("D_T17 is returned condition",newResult.startsWith(mark)&&ws(newResult.slice(mark.length))===ws(I.new_ports));
 const common=split(newResult.slice(mark.length));
 ck("seven complete common conjuncts",common.length===7&&common[0]==="i+8<L"&&common[1]==="e (i+7)=9"&&common[2]==="a (i+7)=8");
 ck("exact T E ports",ws(strip(common[3]))===ws("carry e (i+7)=0 ∧ carry e (i+8)=0 ∧ backCarry e (L+2) (i+7)=1 ∧ backCarry e (L+2) (i+8)=1"));
 ck("exact T A ports",ws(strip(common[4]))===ws("carry a (i+7)=1 ∧ carry a (i+8)=0 ∧ backCarry a (L+1) (i+7)=0"));
 ck("both T F phases",ws(common[5])===ws(I.f_phase));
 const rm="r (i+7)=9 →",nested=strip(common[6]);
 ck("R_T9 remains conditional",nested.startsWith(rm)&&ws(nested.slice(rm.length))===ws(I.r_nine_result));
 ck("no next guard or new formal",sd.header===pd.header&&(sd.header.match(/DoubleLowGuard/g)||[]).length===(pd.header.match(/DoubleLowGuard/g)||[]).length&&!sd.proof.includes("hGuardT")&&!sd.proof.includes("hGuardX"));
 const pc=I.parent_module+"."+I.parent_endpoint,at=sd.proof.indexOf(pc),end=sd.proof.indexOf("  have hRetained",at),args=token(sd.proof.slice(at+pc.length,end));
 ck("one exact parent call",at>=0&&end>at&&S.split(pc).length===2&&args.length===63);
 for(let j=0;j<63;j++)ck("literal parent operand "+(j+1),args[j]===pd.args[j]&&M.parent_operands[j].operand===args[j]&&M.parent_operands[j].formal===pd.args[j]);
 const tResult=split(pd.result)[0],prior=split(tResult)[0],old=split(prior)[0],upstream=split(old)[0],leading=split(upstream)[1];
 ck("retained exact leading F18",ws(split(leading)[0])==="f0=18"&&sd.proof.includes("hOld.1.2.1.1"));
 const priorParts=split(prior),tBacks=split(priorParts[10]),tLows=split(priorParts[9]);
 ck("current Q reflected inlet literal",ws(tBacks[3])===ws("backCarry q (L+3) (i+7)=1")&&sd.proof.includes("hTBacks.2.2.2"));
 ck("current S/V low inlets literal",ws(tLows[4])===ws("carry s (i+7)=0")&&ws(tLows[5])===ws("carry v (i+7)=0"));
 ck("derived first room before next F map",sd.proof.indexOf("have hNRoom")<sd.proof.indexOf("have hFMN")&&sd.proof.includes("strict_next_room f L (i+7) hf hTRoom hFZero hFTBound"));
 ck("derived second room uses successor F bound",sd.proof.includes("strict_next_room f L (i+8) hf hNRoom hFZero hFNextAll.2"));
 ck("whole parent retained before analysis",sd.proof.includes("refine ⟨hRetained, ?_⟩\n  intro hDT"));
 ck("R_T9 only after common result",sd.proof.includes("hFPhaseT,?_⟩\n  intro hRTNine"));
 ck("correct current-low E growing equation",sd.proof.includes("e (i+7)+e (i+6)+carry e (i+7)+backCarry e (L+2) (i+7)")&&sd.proof.includes("e (i+8)+e (i+7)+carry e (i+8)+backCarry e (L+2) (i+8)"));
 ck("S/V free next reflected bits",!I.r_nine_result.includes("backCarry v (L+4) (i+8)=")&&!I.r_nine_result.includes("backCarry v (L+4) (i+9)=")&&I.r_nine_result.includes("v (i+8)+10*backCarry s (L+4) (i+8)")&&I.r_nine_result.includes("2*s (i+8)+backCarry s (L+4) (i+9)"));
 ck("two exact next DEA profiles",I.r_nine_result.includes("d (i+8)=5 ∧ e (i+8)=15 ∧ a (i+8)=7")&&I.r_nine_result.includes("d (i+8)=6 ∧ e (i+8)=16 ∧ a (i+8)=8"));
 ck("whole correlated next equations",["u (i+8)=2*d (i+8)+1+backCarry d (L+3) (i+9)","r (i+8)+20=2*u (i+8)+1+backCarry u (L+3) (i+9)","q (i+8)+10*carry r (i+9)=2*r (i+8)+1+backCarry r (L+3) (i+9)","s (i+8)+9=q (i+8)"].every(x=>I.r_nine_result.includes(x)));
 ck("both successor F phases",I.r_nine_result.includes(I.f_next_phase));
 for(const row of M.copied_declarations)ck("literal copied declaration "+row.name,span(S,row.name)===row.body.trim()&&span(P[row.source].body,row.name)===row.body.trim());
 ck("ten literal declarations",M.copied_declarations.length===10);
 const names=[...S.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]);
 ck("no duplicate private theorem",new Set(names).size===names.length&&names.length===39);
 for(const row of I.helper_review){
  const d=D(S,row.name),body=S.slice(d.start,d.end),nats=[...d.header.matchAll(/\(([^():]+):\s*Nat\s*\)/g)].reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);
  ck("whole new helper "+row.name,body===row.body&&same(id(body),row.record));
  ck("bounded manual helper "+row.name,nats===row.nat_values&&nats<=6&&row.assessment.length>20&&row.method==="MANUAL_SYMBOLIC_SOURCE_ASSESSMENT_NO_FINITE_OR_NATIVE_EXECUTION");
 }
 ck("thirty new helpers",I.helper_review.length===30);
 ck("strict room helper exact symmetry",span(S,"strict_next_room").includes("hf.2.2.2.1 j hj")&&span(S,"strict_next_room").includes("small_terminal_index L j hBoundary")&&span(S,"strict_next_room").includes("small_fourteen_not_eighteen"));
 ck("no public solver or incomplete proof",!/\b(omega|native_decide|sorry|admit|sorryAx|unsafe|induction)\b/.test(sd.proof)&&!/\b(sorry|admit|sorryAx|unsafe)\b/.test(S));
 let an=0;const named=A.replace(/^example\s+/gm,()=>("theorem __next_t17_audit_"+an+++" ")),ads=Array.from({length:an},(_,j)=>D(named,"__next_t17_audit_"+j));
 ck("three complete imported audits",ads.length===3&&ads.every(d=>d.header===sd.header));
 ck("full63 audit exact type",ads[0].type===sd.type);
 ck("full64 audit exact projected type",ws(ads[1].result)===ws("d (i+7)=17 → "+I.new_ports));
 ck("full65 audit exact nested type",ws(ads[2].result)===ws("d (i+7)=17 → r (i+7)=9 → "+I.r_nine_result));
 const sc=I.module+"."+I.endpoint;
 for(let j=0;j<3;j++){const a=ads[j],from=a.proof.indexOf(sc),tail=a.proof.slice(from+sc.length),stop=j===0?tail.length:tail.indexOf(").2 hDT"),aa=token(tail.slice(0,stop));ck("explicit63 audit operands "+j,from>=0&&aa.length===63&&aa.every((x,n)=>x===sd.args[n]));}
 ck("nested65 exact seventh-conjunct projection",ads[2].proof.endsWith("exact h.2.2.2.2.2.2 hRTNine"));
 ck("source and imported axiom queries",S.includes("#print axioms "+I.endpoint)&&A.includes("#print axioms "+sc));
 const inv=JSON.parse(get("inverse").body);ck("complete2/3/3/4 inverse",inv.pair_count===2&&inv.stage_count===3&&inv.position_count===3&&inv.whole_body_count===4);
 for(const [g,w]of Object.entries(inv.pool))ck("whole inverse body "+g,g===w.record.computed_git_blob&&exact(w));
 for(const z of inv.stages){const b=inv.pool[z.before_record.computed_git_blob],a=inv.pool[z.after_record.computed_git_blob],p=z.position_utf16;
  ck("forward whole stage "+z.stage,b.body.slice(p,p+z.before_text.length)===z.before_text&&b.body.slice(0,p)+z.after_text+b.body.slice(p+z.before_text.length)===a.body);
  ck("reverse whole stage "+z.stage,a.body.slice(p,p+z.after_text.length)===z.after_text&&a.body.slice(0,p)+z.before_text+a.body.slice(p+z.after_text.length)===b.body);
  ck("exact byte position "+z.stage,U.utf8Encode(b.body.slice(0,p),16777216).length===z.position_utf8);
 }
 for(const p of inv.pairs){let g=p.before_record.computed_git_blob;for(const n of p.stage_ids){const z=inv.stages[n-1];ck("linked stage "+n,z.before_record.computed_git_blob===g&&z.role===p.role);g=z.after_record.computed_git_blob;}ck("selected inverse final "+p.role,g===get(p.role).record.computed_git_blob);}
 const correction=JSON.parse(get("correction").body);
 ck("complete prepublication correction retained",exact(correction.before)&&exact(correction.after)&&same(correction.after.record,get("source").record)&&same(correction.audit_unchanged,get("audit").record)&&correction.source_comparison_invocations===0);
 const peer=JSON.parse(get("parent_peer_review").body),pi=JSON.parse(get("parent_peer_index").body);
 ck("closed exact parent source peer",peer.selected.source.computed_git_blob===get("parent_source").record.computed_git_blob&&pi.selected.source.computed_git_blob===get("parent_source").record.computed_git_blob);
 ck("parent metadata correction preserved",peer.source_comparison.effective_source_comparisons===129&&peer.source_comparison.first_metadata_failures===1&&peer.source_comparison.focused_count===8&&peer.source_comparison.full_comparison_replayed===false);
 ck("source-only authorship explicit",I.authorship.self_independent_review===false&&I.native_result===null&&I.object===null&&I.observed_axioms===null);
 ck("all prohibited operations zero",Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-437-one-zero-t17-next-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,failed,selected:I.selected,scope:{original:63,audits:[63,64,65],new_helpers:30,max_new_nat:6,copied_declarations:10,public_solver:0,new_guard:0},native_result:null,check_count:checks.length};
}