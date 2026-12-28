function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}function splitTop(s,sep){let d=0,a=[],last=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(sep,i)){a.push(s.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}a.push(s.slice(last).trim());return a;}function args(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}if(t[i]===")"){d--;if(d===0){const a=t.slice(start,i).match(/^\s*([^:]+):/);if(a)out.push(...a[1].trim().split(/\s+/));}}}return out;}
function existsTerm(s){s=strip(s);if(!s.startsWith("∃"))throw new Error("expected existential");let d=0;for(let i=1;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===","&&d===0)return {binder:s.slice(1,i).trim(),body:s.slice(i+1).trim()};}throw new Error("missing existential comma");}
function telescopeBinders(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}else if(t[i]===")"){d--;if(d===0){let s=t.slice(start,i),j=s.indexOf(":");out.push({names:s.slice(0,j).trim().split(/\s+/),type:s.slice(j+1).trim()});}}}return out;}
function compact(s){return strip(s).replace(/\s+/g,"");}
function returnShape(parent,child,leading,later){const pArrow=splitTop(strip(parent.type),"→"),cArrow=splitTop(strip(child.type),"→");const pp=splitTop(strip(pArrow.at(-1)),"∧"),cp=splitTop(strip(cArrow.at(-1)),"∧");const pl=splitTop(strip(pp[1]),"→"),cl=splitTop(strip(cp[1]),"→");const pj=existsTerm(pl.at(-1)),cj=existsTerm(cl.at(-1));const cw=splitTop(strip(cj.body),"∧"),pw=splitTop(strip(pj.body),"∧");const peGuard=splitTop(strip(pw[1]),"→"),ceGuard=splitTop(strip(cw[1]),"→");const pe=existsTerm(peGuard.at(-1)),ce=existsTerm(ceGuard.at(-1));const ca=splitTop(strip(ce.body),"∧");return {pArrow,cArrow,pp,cp,pl,cl,pj,cj,cw,pw,peGuard,ceGuard,pe,ce,ca};}
function findExit(p,leading,later){const first=splitTop(strip(p.type),"→");if(first.length!==leading+1)throw new Error("leading shape");const pair=splitTop(strip(first.at(-1)),"∧");if(pair.length!==2)throw new Error("pair");const late=splitTop(strip(pair[1]),"→");if(late.length!==later+1)throw new Error("later shape");const j=existsTerm(late.at(-1)),jw=splitTop(strip(j.body),"∧");if(jw.length!==2)throw new Error("j shape");const guard=splitTop(strip(jw[1]),"→");if(guard.length!==4)throw new Error("phase shape");const e=existsTerm(guard.at(-1));return {first,pair,late,j,jw,e,guard,data:e.body};}

function verifyFourCompleteReturnSource(F,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const J=f=>JSON.parse(F[f]);const eq=(a,b)=>compact(a)===compact(b);const sub=(t,m)=>t.replace(new RegExp("\\b("+Object.keys(m).join("|")+")\\b","g"),x=>m[x]);
 const scope=J("SOURCE_SCOPE.json"),root=J("reference/Root/ROOT_PROOF_DRAFTS.json"),bindings=J("DEPENDENCY_BINDINGS.json"),changes=J("SELECTED_EXIT_STRENGTHENING.json"),templates=J("PREDICATE_EXPANSIONS.json"),interfaces=J("PUBLIC_INTERFACES.json"),findings=J("SOURCE_ASSEMBLY_FINDINGS.json");
 for(const [f,p] of Object.entries(scope.source_files))ck("source-body:"+f,JSON.stringify(H.fingerprint(F[f]))===JSON.stringify(p));
 for(const [f,p] of Object.entries(bindings.reference_files))ck("whole-reference:"+f,JSON.stringify(H.fingerprint(F[f]))===JSON.stringify(p));
 const gf="draft/OneEightLow111FourReturn.lean",lf="draft/OneEightLow111FourReturnAudit.lean",af="draft/SeventeenOneU26OneLow111FourReturn.lean",al="draft/SeventeenOneU26OneLow111FourReturnAudit.lean";
 const g=decls(F[gf]),a=decls(F[af]),l=decls(F[lf]),la=decls(F[al]),pub=g.filter(d=>d.name.startsWith("same_")).concat(a),lit=l.concat(la);
 const names=["same_four_boundary_return","same_four_complete_return","same_complete_phase_b_one_eight_four_return","same_u26_one_phase_b_one_eight_four_return"];
 ck("exact-public-endpoints",JSON.stringify(pub.map(d=>d.name))===JSON.stringify(names));
 ck("two-new-predicates-only",g.length===5&&a.length===1&&g[0].name==="FourBoundaryReturn"&&g[1].name==="FourCompleteReturn"&&g.every(d=>!d.private));
 for(let i=0;i<4;i++){
  ck("source-arity:"+names[i],args(pub[i].telescope).length===[18,32,31,50][i]);
  ck("literal-arity:"+names[i],args(lit[i].telescope).length===[18,32,31,50][i]);
  ck("source-literal-ordered-arguments:"+names[i],JSON.stringify(args(pub[i].telescope))===JSON.stringify(args(lit[i].telescope)));
  ck("exact-Root-mathematical-proof:"+names[i],pub[i].proof.trim()===root.proofs[names[i]]);
  const m=i===3?"SeventeenOneU26OneLow111FourReturn":"OneEightLow111FourReturn";
  const term=lit[i].proof.split(/^#check|^end /m)[0].trim();
  ck("literal-complete-direct-application:"+names[i],eq(term,"P196.Research."+m+"."+names[i]+" "+args(pub[i].telescope).join(" ")));
  ck("literal-no-compressed-predicate:"+names[i],!/\b(FourBoundaryReturn|FourCompleteReturn|Matched|LowerMismatch|UpperMismatch|AncestorPhase|NineBoundary|FutureBoundary|OneEightLow111ExitPorts|OneLow111Rows|OneLow111AncestorRows|OneEightLow111CompleteState|OneEightLow111NineStep)\b/.test(lit[i].header));
  ck("metadata-current-source-interface:"+names[i],interfaces.source[i].name===names[i]&&JSON.stringify(H.fingerprint(pub[i].telescope))===JSON.stringify(interfaces.source[i].telescope_binding)&&JSON.stringify(H.fingerprint(pub[i].type))===JSON.stringify(interfaces.source[i].whole_type_binding));
  ck("metadata-current-literal-interface:"+names[i],interfaces.literal[i].name==="literal_"+names[i]&&JSON.stringify(H.fingerprint(lit[i].telescope))===JSON.stringify(interfaces.literal[i].telescope_binding)&&JSON.stringify(H.fingerprint(lit[i].type))===JSON.stringify(interfaces.literal[i].whole_type_binding));
 }
 const supplier=decls(F["reference/Generalized/ThreeTwelveCarryBalanceReturn.lean"]).at(-1),supplierLiteral=decls(F["reference/Generalized/ThreeTwelveCarryBalanceReturnAudit.lean"]).at(-1);
 ck("generalized-supplier-arity24",args(supplier.telescope).length===24&&args(supplierLiteral.telescope).length===24);
 ck("generalized-supplier-no-incoming-zero",!args(supplier.telescope).includes("hPl")&&!supplier.telescope.includes("carry P i=0"));
 ck("generalized-supplier-whole-literal-result",supplier.type===supplierLiteral.type&&supplier.telescope===supplierLiteral.telescope);
 const shifted=sub(supplier.type,{i:"(i+1)"}),bnd=splitTop(strip(g[0].proof),"∧"),cmp=splitTop(strip(g[1].proof),"∧");
 ck("boundary-return-exact-four-fields",bnd.length===4);
 ck("boundary-return-q9",eq(bnd[0],"nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9"));
 ck("boundary-return-whole24-result",eq(bnd[1],shifted)&&eq(templates.coreShift,shifted));
 ck("boundary-return-matched1",eq(bnd[2],"Matched P W (i+2) 1"));
 ck("boundary-return-NineBoundary",eq(bnd[3],"NineBoundary P U W L (i+2)"));
 ck("complete-return-exact-four-fields",cmp.length===4);
 ck("complete-return-whole-boundary",eq(cmp[0],"FourBoundaryReturn P U W L i"));
 ck("complete-return-SAME-ancestor",eq(cmp[1],"AncestorPhase A V (i+2)"));
 ck("complete-return-SAME-future",eq(cmp[2],"FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L (i+2)"));
 ck("complete-return-two-step-reflection",eq(cmp[3],"carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+3))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))"));
 ck("boundary-complete-literal-expansion",eq(l[0].type,templates.bndLiteral));
 ck("complete-complete-literal-expansion",eq(l[1].type,templates.completeLiteral));
 const defs={};for(const f of ["reference/Checked/NineMatchedAncestorPorts.lean","reference/Checked/ActualAncestorPhaseClosure.lean","reference/Checked/OneTenEightSeventeenNinePhase.lean","reference/Checked/OneTenEightSeventeenFullPhase.lean"])for(const d of decls(F[f]))if(["Matched","LowerMismatch","UpperMismatch","AncestorPhase","NineBoundary","FutureBoundary"].includes(d.name))defs[d.name]=d;
 for(const n of Object.keys(defs))ck("exact-definition-template:"+n,defs[n].header===templates.defs[n].header&&defs[n].proof===templates.defs[n].proof);
 let phase=defs.AncestorPhase.proof.trim();for(const n of ["Matched","LowerMismatch","UpperMismatch"])phase=phase.replace(n+" A V i"+(n==="Matched"?" base":""),"("+defs[n].proof.trim()+")");
 ck("complete-ancestor-literal-template",phase===templates.phaseLiteral);
 const q="nextColumns (nextColumns (nextColumns U L) L) L";
 const bndLiteral=q+" (i+1)=9 ∧ ("+shifted+") ∧ ("+sub(defs.Matched.proof.trim(),{A:"P",V:"W",i:"(i+2)",base:"1"})+") ∧ ("+sub(defs.NineBoundary.proof.trim(),{i:"(i+2)"})+")";
 const completeLiteral="("+bndLiteral+") ∧ ("+sub(phase,{i:"(i+2)"})+") ∧ ("+sub(defs.FutureBoundary.proof.trim(),{q:"("+q+")",i:"(i+2)"})+") ∧ carry ("+q+") (L-(i+3))=carry ("+q+") (L-(i+1))";
 ck("independently-expanded-boundary",eq(l[0].type,bndLiteral));
 ck("independently-expanded-complete",eq(l[1].type,completeLiteral));
 const parents=[decls(F["reference/Parent/OneEightLow111Corridor.lean"]).at(-1),decls(F["reference/Parent/SeventeenOneU26OneLow111Corridor.lean"]).at(-1),decls(F["reference/Parent/OneEightLow111CorridorAudit.lean"]).at(-1),decls(F["reference/Parent/SeventeenOneU26OneLow111CorridorAudit.lean"]).at(-1)];
 const children=[pub[2],pub[3],lit[2],lit[3]];
 for(let i=0;i<4;i++){
  const p=parents[i],c=children[i],op=changes.operations[i],leading=i%2?12:0,later=i%2?5:0,ps=findExit(p,leading,later),cs=findExit(c,leading,later),body=splitTop(strip(cs.data),"∧");
  ck("whole-telescope-retained:"+c.name,p.telescope===c.telescope);
  ck("all-leading-guards-retained:"+c.name,JSON.stringify(ps.first.slice(0,-1))===JSON.stringify(cs.first.slice(0,-1)));
  ck("whole-old-first-field:"+c.name,ps.pair[0]===cs.pair[0]);
  ck("all-five-later-guards:"+c.name,JSON.stringify(ps.late.slice(0,-1))===JSON.stringify(cs.late.slice(0,-1)));
  ck("same-selected-j:"+c.name,ps.j.binder==="j"&&cs.j.binder==="j"&&ps.jw[0]===cs.jw[0]);
  ck("all-selected-phase-guards:"+c.name,JSON.stringify(ps.guard.slice(0,-1))===JSON.stringify(cs.guard.slice(0,-1)));
  ck("same-selected-exit:"+c.name,ps.e.binder==="exit"&&cs.e.binder==="exit");
  ck("whole-selected-oldData:"+c.name,body.length===2&&eq(body[0],ps.data));
  ck("new-U4-guard-only:"+c.name,eq(splitTop(strip(body[1]),"→")[0],"U (exit+1)=4"));
  ck("last-body-single-change:"+c.name,op.occurrences===1&&ps.data===op.before&&c.type===p.type.slice(0,op.offset_characters)+op.after+p.type.slice(op.offset_characters+op.before.length));
  ck("whole-type-exact-inverse:"+c.name,c.type.slice(0,op.offset_characters)+op.before+c.type.slice(op.offset_characters+op.after.length)===p.type);
  ck("old-conclusion-not-duplicated:"+c.name,!c.type.includes(p.type)&&c.type.length<p.type.length*2);
  const added=splitTop(strip(body[1]),"→")[1],expected=i<2?"FourCompleteReturn A P U V W L exit":sub(completeLiteral,{i:"exit"});
  ck("complete-appended-result:"+c.name,eq(added,expected));
 }
 const pg=parents[0],pgl=parents[2],pglData=findExit(pgl,0,0).data,portsLit=splitTop(strip(pglData),"∧")[4].replace(/\bexit\b/g,"i");
 for(let i=0;i<2;i++){const sb=telescopeBinders(pub[i].telescope),lb=telescopeBinders(lit[i].telescope);ck("new-interface-expanded-hExit:"+i,eq(lb.find(x=>x.names.includes("hExit")).type,portsLit));ck("new-interface-source-hExit:"+i,eq(sb.find(x=>x.names.includes("hExit")).type,"OneEightLow111ExitPorts P U W L i"));ck("new-interface-only-U4-local-premise:"+i,eq(sb.at(-1).type,"U (i+1)=4")&&eq(lb.at(-1).type,"U (i+1)=4"));}
 ck("boundary-common24-telescope",pub[0].telescope.split("\n    (hExit :")[0]===supplier.telescope.split("\n    (hi :")[0]);
 ck("complete-common31-telescope",pub[1].telescope.split("\n    (hPhase :")[0]===pg.telescope.split("\n    (hPhase :")[0]);
 ck("complete-expanded-next-phase",eq(telescopeBinders(lit[1].telescope).find(x=>x.names.includes("hPhase")).type,sub(phase,{i:"(i+1)"})));
 ck("complete-expanded-current-future",eq(telescopeBinders(lit[1].telescope).find(x=>x.names.includes("hFuture")).type,telescopeBinders(pgl.telescope).find(x=>x.names.includes("hFuture")).type));
 const future=decls(F["reference/Checked/NineZeroLowFutureTransition.lean"]).find(d=>d.name==="future_nine_zero_next_low_support"),ancestor=decls(F["reference/Checked/ActualAncestorPhaseClosure.lean"]).find(d=>d.name==="same_ancestor_phase_successor");
 ck("future-step-actual-arity14",args(future.telescope).length===14);
 ck("ancestor-step-actual-arity9",args(ancestor.telescope).length===9);
 ck("two-current-future-step-calls",(pub[1].proof.match(/NineZeroLowFutureTransition\.future_nine_zero_next_low_support/g)||[]).length===2);
 ck("one-current-ancestor-step-call",(pub[1].proof.match(/ActualAncestorPhaseClosure\.same_ancestor_phase_successor/g)||[]).length===1);
 const nextRows=splitTop(strip(future.type),"∧");
 ck("future-conditional-projection-is-sixth",nextRows.length===6&&strip(nextRows[5]).startsWith("q (i+1)=9 →"));
 const conditional=splitTop(strip(nextRows[5]),"→").at(-1),ncs=splitTop(strip(conditional),"∧");
 ck("future-carry-projection-shape",ncs.length===5&&eq(ncs[1],"carry q (L-(i+2))=carry q (L-(i+1))")&&eq(ncs[2],"carry (nextColumns q L) (i+2)=0")&&eq(ncs[3],"carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0"));
 ck("complete-reflection-transitivity-order",pub[1].proof.includes("exact secondNine.2.1.trans firstNine.2.1"));
 const states=decls(F["reference/Parent/OneEightLow111Corridor.lean"]).find(d=>d.name==="OneEightLow111CompleteState");
 ck("final-state-future-projection",eq(splitTop(strip(states.proof),"∧")[2],"FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i"));
 for(const d of [pub[2],pub[3]]){ck("same-one-selected-exit:"+d.name,(d.proof.match(/obtain ⟨exit,data⟩/g)||[]).length===1);ck("same-run-last-state:"+d.name,d.proof.includes("(states exit data.1 (Nat.le_refl exit)).1")&&d.proof.includes("data.2.2.2.2.2.1 finalState.2.2 data.2.2.2.2.1 hFour"));ck("parent-projection-not-duplicate:"+d.name,d.proof.includes("refine ⟨previous.1,?_⟩"));}
 const dataConj=splitTop(strip(findExit(pg,0,0).data),"∧");
 ck("selected-next-ancestor-projection",eq(dataConj[5],"AncestorPhase A V (exit+1)"));
 ck("selected-run-projection",dataConj[6].includes("∀ k, j+3≤k → k≤exit")&&dataConj[6].includes("OneEightLow111CompleteState A P U V W L k"));
 const futureScope=J("reference/Checked/FUTURE_RESULT_SCOPE.json");
 ck("checked-future-source-pin",JSON.stringify(H.fingerprint(F["reference/Checked/NineZeroLowFutureTransition.lean"]))===JSON.stringify(futureScope.source_and_audit_files.generic_source.binding));
 const native=J("reference/Checked/ANCESTOR_NATIVE.json");
 ck("checked-ancestor-source-pin",JSON.stringify(H.fingerprint(F["reference/Checked/ActualAncestorPhaseClosure.lean"]))===JSON.stringify(native.source));
 const supplierPeer=J("reference/Generalized/INDEPENDENT_SOURCE_REVIEW.json");
 ck("generalized-genuine-source-peer",supplierPeer.candidate.commit===scope.new_supplier.commit&&supplierPeer.status==="PASS_INDEPENDENT_SOURCE_ONLY_CURRENT_NATIVE_PENDING"&&supplierPeer.native_runs===0);
 ck("generalization-still-source-only",J("reference/Generalized/SOURCE_SCOPE.json").native_runs===0&&scope.new_supplier.checked_object===null&&scope.new_supplier.status==="SOURCE_ONLY");
 const pp=J("reference/Parent/ROOT_SOURCE_REVIEW.json");
 ck("parent-genuine-review-bound",pp.source.commit===scope.parent.commit&&pp.checks.every(x=>x.pass)&&pp.native_runs===0);
 ck("mathematical-authorship-preserved",root.author===468&&scope.mathematical_draft_author==="Root468"&&scope.source_assembler==="/root/cap_continuation"&&scope.draft_proof_corrections===0);
 ck("source-only-status",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null&&scope.component_admission===false&&scope.control_approval===false&&scope.source_peer_pending===true);
 ck("no-new-actual-premise",scope.new_caller_premises===0&&scope.guards.leading===12&&scope.guards.later===5);
 for(const f of [gf,lf,af,al])ck("no-proof-placeholder:"+f,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(F[f]));
 const srcQueries=[gf,af].flatMap(f=>F[f].split("\n").filter(x=>x.startsWith("#print axioms "))),litQueries=[lf,al].flatMap(f=>F[f].split("\n").filter(x=>x.startsWith("#print axioms ")));
 ck("four-source-axiom-queries",srcQueries.length===4);
 ck("eight-full-source-and-literal-queries",litQueries.length===8);
 return {schema:"p196-four-return-current-author-data-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_runs:0,parent_suite_runs:0,supplier_suite_runs:0};
}
