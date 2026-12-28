function checkActualT17UpstreamSource(I,U){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const id=b=>U.rawIdentity(U.utf8Encode(b,16777216));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const exact=w=>!!w&&typeof w.body==="string"&&same(id(w.body),w.record);
 const P=I.pool,get=r=>P[I.roles[r]],ws=s=>s.replace(/\s+/g,"");
 for(const [git,w]of Object.entries(P))ck("complete pooled body "+git,git===w.record.computed_git_blob&&exact(w));
 ck("whole pooled count",Object.keys(P).length===I.whole_body_count);
 for(const rec of I.input_recovery){
  const oldPool={};for(const row of rec.pool_layout){const w={};for(const k of row.keys)w[k]=k==="body"?P[row.git].body:row.without_body[k];oldPool[row.git]=w;}
  const val={};for(const k of rec.top_level_order)val[k]=k==="pool"?oldPool:rec.without_pool[k];
  ck("whole original input reconstruction "+rec.role,same(id(JSON.stringify(val,null,2)+"\n"),rec.record));
 }
 const D=Function("return ("+get("declaration_parser").body+")")();
 const token=Function("return ("+get("argument_parser").body+")")();
 const parseExamples=s=>{let n=0;const b=s.replace(/^example\s*\n/gm,()=>("theorem __p196_actual_t17_example_"+n+++"\n"));return Array.from({length:n},(_,j)=>D(b,"__p196_actual_t17_example_"+j));};
 const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(d===0&&j<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;};
 const split=(s,op)=>{s=strip(s);let d=0,p=0,out=[];for(let j=0;j<s.length;j++){if("([{⟨".includes(s[j]))d++;else if(")]}⟩".includes(s[j]))d--;else if(d===0&&s[j]===op){out.push(s.slice(p,j).trim());p=j+1;}}out.push(s.slice(p).trim());return out;};
 const S=get("source").body,A=get("audit").body,T=get("template_source").body,TA=get("template_audit").body;
 const sd=D(S,I.endpoint),td=D(T,I.template_endpoint),rd=D(get("raw_source").body,I.raw_endpoint),od=D(get("old_raw_source").body,I.old_raw_endpoint);
 const ads=parseExamples(A),tads=parseExamples(TA),M=JSON.parse(get("operand_map").body);
 ck("selected source frozen",same(get("source").record,I.first_pair.source));
 ck("selected audit frozen",same(get("audit").record,I.first_pair.audit));
 ck("adjacent namespace and import",S.includes("namespace "+I.module)&&S.includes("end "+I.module)&&A.startsWith("import "+I.module+"\n"));
 ck("exact original seven formal binders",sd.header===td.header&&sd.args.join(",")==="t,W,f,ht,hf,hRoom,hPrefix");
 const mark="v 11=9 → q 14=9 →",p=sd.result.indexOf(mark),tp=td.result.indexOf(mark);
 ck("original13 and two outer conditions literal",p>=0&&tp>=0&&sd.result.slice(0,p+mark.length)===td.result.slice(0,tp+mark.length));
 const actualParts=split(sd.result.slice(p+mark.length),"∧"),oldCore=td.result.slice(tp+mark.length).trim();
 ck("complete prior actual conclusion first",actualParts.length===2&&strip(actualParts[0])===strip(oldCore));
 const inner=strip(actualParts[1]),innerMark="s 14=1 → s 15=0 →";
 ck("same two nested conditions",inner.startsWith(innerMark));
 const rawParts=split(rd.result,"∧");
 ck("raw original63 header literal",rd.header===od.header&&rd.args.length===63);
 ck("raw retains complete previous T17 result",rawParts.length===4&&ws(strip(rawParts[0]))===ws(strip(od.result)));
 const converted=rawParts.slice(1).map(s=>s.replace(/\(i\+7\)/g,"17").replace(/\(i\+6\)/g,"16"));
 const actualAdded=split(inner.slice(innerMark.length),"∧");
 ck("three exact upstream conditional implications",actualAdded.length===3&&actualAdded.every((s,j)=>ws(strip(s))===ws(strip(converted[j]))));
 ck("D17 nine remains a retained case",oldCore.includes("d 17=9"));
 ck("D17 seventeen remains permitted and conditional",oldCore.includes("d 17=17")&&actualAdded[2].includes("d 17=17"));
 ck("J16 T17 exact map",M.substitution.i==="10"&&M.substitution.J==="16"&&M.substitution.T==="17"&&M.substitution.L==="W"&&M.substitution.N==="W+3");
 const callee=I.raw_module+"."+I.raw_endpoint,at=sd.proof.indexOf(callee),end=sd.proof.indexOf("  exact hUpstream.2",at);
 const args=token(sd.proof.slice(at+callee.length,end));
 const oldCallee=I.old_raw_module+"."+I.old_raw_endpoint,oldAt=td.proof.indexOf(oldCallee),oldArgs=token(td.proof.slice(oldAt+oldCallee.length));
 ck("one new raw63 call",at>=0&&end>at&&S.split(callee).length===2&&args.length===63&&oldArgs.length===63);
 for(let j=0;j<63;j++)ck("literal raw operand "+(j+1),M.raw_operands[j].position===j+1&&M.raw_operands[j].formal===rd.args[j]&&ws(args[j])===ws(oldArgs[j])&&ws(M.raw_operands[j].operand)===ws(args[j]));
 ck("last seven operands keep all current guards and selectors",args.slice(-7).join(" ")==="hVNine hFollowingGuard hGuardH hQExceptional hGuardI hSHOne hSKZero");
 ck("new raw proof only projected",sd.proof.endsWith("exact hUpstream.2")&&!sd.proof.includes(oldCallee));
 const wholeCallee=I.template_module+"."+I.template_endpoint,wa=sd.proof.indexOf(wholeCallee),we=sd.proof.indexOf("  refine ⟨hWholeActual, ?_⟩",wa);
 const wholeArgs=token(sd.proof.slice(wa+wholeCallee.length,we));
 const expectedActual=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"];
 ck("complete prior actual applied once at fifteen arguments",wa>=0&&we>wa&&S.split(wholeCallee).length===2&&JSON.stringify(wholeArgs)===JSON.stringify(expectedActual));
 ck("whole actual projection retains original conditional nesting",sd.proof.includes("refine ⟨hWholeActual, ?_⟩\n  intro hSHOne hSKZero"));
 const oldFrame=td.proof.slice(0,td.proof.indexOf("  have hWholeActual :=")),newFrame=sd.proof.slice(0,sd.proof.indexOf("  have hWholeActual :="));
 ck("complete actual frame and guards literal",oldFrame===newFrame);
 for(const n of I.copied_helper_names){const x=D(S,n),y=D(T,n);ck("literal private helper "+n,S.slice(x.start,x.end)===T.slice(y.start,y.end));}
 ck("six private helpers and none new",I.copied_helper_names.length===6&&(S.match(/^private theorem /gm)||[]).length===6);
 ck("no new public solver or incomplete proof",!/\b(omega|native_decide|sorry|admit|sorryAx|unsafe)\b/.test(sd.proof)&&!/\b(sorry|admit|sorryAx|unsafe)\b/.test(S));
 ck("no added named room or guard",sd.header===td.header&&rd.header===od.header);
 ck("carryS12 before residue12 literal",sd.proof.indexOf("have hSLow12")<sd.proof.indexOf("have hNextResidue"));
 for(const k of [13,14,15])ck("internal actual guard "+k,sd.proof.includes("hGuards "+k+" hGuardRoom"+k));
 ck("no guard17 or guard18 invocation",!sd.proof.includes("hGuards 17")&&!sd.proof.includes("hGuards 18"));
 ck("map full public type and scope",M.full_public_type===sd.type&&M.original_actual_arity===13&&M.main_audit_arity===15&&M.nested_audit_arity===17);
 ck("two explicit imported audits",ads.length===2&&tads.length===2);
 ck("full15 audit type exact",ads[0].type===sd.type);
 const auditCallee=I.module+"."+I.endpoint,a0at=ads[0].proof.indexOf(auditCallee),a0args=token(ads[0].proof.slice(a0at+auditCallee.length));
 ck("full15 audit exact application",a0at>=0&&JSON.stringify(a0args)===JSON.stringify(expectedActual));
 const nm="s 14=1 → s 15=0 →",n0=ads[1].result.indexOf(nm),nt=tads[1].result.indexOf(nm);
 ck("full17 original header and nested arrows literal",ads[1].header===td.header&&n0>=0&&nt>=0&&ads[1].result.slice(0,n0+nm.length)===tads[1].result.slice(0,nt+nm.length));
 const auditParts=split(ads[1].result.slice(n0+nm.length),"∧"),oldNested=tads[1].result.slice(nt+nm.length);
 ck("full17 retains whole old raw result plus exact new three",auditParts.length===4&&strip(auditParts[0])===strip(oldNested)&&auditParts.slice(1).every((s,j)=>ws(strip(s))===ws(strip(converted[j]))));
 const a1at=ads[1].proof.indexOf(auditCallee),a1end=ads[1].proof.indexOf("  exact ⟨",a1at),a1args=token(ads[1].proof.slice(a1at+auditCallee.length,a1end));
 ck("full17 audit exact fifteen-plus-two application",a1at>=0&&a1end>a1at&&JSON.stringify(a1args)===JSON.stringify(expectedActual)&&ads[1].proof.endsWith("exact ⟨hActual.1.2 hSHOne hSKZero,hActual.2 hSHOne hSKZero⟩"));
 const donorParts=split(oldCore,"∧");ck("nested old projection is second donor conjunct",donorParts.length===2&&strip(donorParts[1]).startsWith(nm));
 ck("both exact axiom queries remain",S.includes("#print axioms "+I.endpoint)&&A.includes("#print axioms "+auditCallee));
 const ri=JSON.parse(get("raw_peer_index").body),rr=JSON.parse(get("raw_peer_review").body),ti=JSON.parse(get("template_peer_index").body),tr=JSON.parse(get("template_peer_review").body);
 ck("closed raw peer selects exact source",ri.selected.source.computed_git_blob===get("raw_source").record.computed_git_blob&&rr.selected.source.computed_git_blob===get("raw_source").record.computed_git_blob);
 ck("closed donor peer selects exact source",ti.selected.source.computed_git_blob===get("template_source").record.computed_git_blob&&tr.selected.source.computed_git_blob===get("template_source").record.computed_git_blob);
 ck("late raw peer correction history retained",rr.source_comparison.first_passed===128&&rr.source_comparison.first_metadata_failures===1&&rr.source_comparison.focused_count===8&&rr.source_comparison.effective_source_comparisons===129&&rr.source_comparison.full_comparison_replayed===false);
 const cv=JSON.parse(get("creation_inverse").body);
 ck("creation2/2/2",cv.pair_count===2&&cv.stage_count===2&&cv.position_count===2&&cv.pairs.length===2);
 for(let j=0;j<2;j++){const p=cv.pairs[j],z=cv.stages[j];ck("creation whole exact pair "+j,exact(p.before)&&exact(p.after)&&p.before.body===""&&z.before_text===""&&z.position_utf16===0&&z.after_text===p.after.body&&same(p.after.record,get(j===0?"source":"audit").record));}
 const inv=JSON.parse(get("donor_inverse").body);
 ck("donor2/14/21/16",inv.pair_count===2&&inv.stage_count===14&&inv.position_count===21&&inv.whole_body_count===16&&inv.stages.length===14&&Object.keys(inv.pool).length===16);
 for(const [g,w]of Object.entries(inv.pool))ck("whole donor intermediate "+g,g===w.record.computed_git_blob&&exact(w));
 let count=0;
 for(const z of inv.stages){const b=inv.pool[z.before_record.computed_git_blob],a=inv.pool[z.after_record.computed_git_blob];let f=b.body;
  for(const p of z.positions.slice().reverse())f=f.slice(0,p.utf16_offset)+z.new_text+f.slice(p.utf16_offset+z.old_text.length);
  ck("donor forward "+z.stage,f===a.body&&same(z.before_record,b.record)&&same(z.after_record,a.record)&&z.positions.every(p=>b.body.slice(p.utf16_offset,p.utf16_offset+z.old_text.length)===z.old_text&&p.utf8_byte_offset===U.utf8Encode(b.body.slice(0,p.utf16_offset),16777216).length));
  let r=a.body;const delta=z.new_text.length-z.old_text.length;
  for(let j=z.positions.length-1;j>=0;j--){const k=z.positions[j].utf16_offset+j*delta;ck("donor reverse span "+z.stage+":"+j,r.slice(k,k+z.new_text.length)===z.new_text);r=r.slice(0,k)+z.old_text+r.slice(k+z.new_text.length);}
  ck("donor whole reverse "+z.stage,r===b.body);count+=z.positions.length;
 }
 ck("all21 donor positions",count===21);
 for(const p of inv.pairs){let g=p.before_record.computed_git_blob;for(const n of p.stage_ids){const z=inv.stages[n-1];ck("donor linked stage "+n,z.role===p.role&&z.before_record.computed_git_blob===g);g=z.after_record.computed_git_blob;}ck("donor final selected "+p.role,g===get(p.role).record.computed_git_blob&&same(p.before_record,get(p.role==="source"?"template_source":"template_audit").record));}
 ck("all mathematical source qualifications explicit",I.native_result===null&&I.object===null&&I.observed_axioms===null&&I.authorship.self_independent_review===false);
 ck("no forbidden operation",Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-437-actual13-t17-upstream-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,failed,selected:I.selected,scope:{original_actual:13,main_audit:15,nested_audit:17,raw:63,new_helpers:0,copied_helpers:6,public_solver_calls:0},native_result:null,check_count:checks.length};
}